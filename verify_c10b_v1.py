#!/usr/bin/env python3
"""
Independent Zero-Float Verifier #1 (V1) for Constant C_10b
(Complex Grothendieck Constant K_G^C Upper Bound).

Algorithmic Stack A:
  - Binary dyadic fixed-point interval arithmetic at scale 2^112 (ZERO floats,
    ZERO ast.Div '/', ZERO ast.Assert, runnable under `python -B -O -I -S`).
  - Pi enclosed via Machin's 2-term formula: pi/4 = 4*atan(1/5) - atan(1/239).
  - RealRho Cauchy circle cover via adaptive midpoint + Lipschitz derivative bound
    on Re(R e^{i theta} P(R e^{i theta})^2) = sum a_m cos(m theta) <= B < 1.
  - SmoothZeroQuad unconditional disk proof |F(t)|^2 <= 1, |G(t)|^2 <= 1 on [0, inf)
    via analytic monotone tail on [T_cut, inf) + adaptive 1st-order midpoint-slope
    bisection on [0, T_cut], plus exact geometric-binomial infinite series tail.
"""
import argparse
import hashlib
import json
import math
import pathlib
import sys
import time
from fractions import Fraction as F

PREC = 112
ONE = 1 << PREC
LIVE_WR_NUM = 7024483
LIVE_WR_DEN = 5000000


class VerificationError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise VerificationError(msg)


def _reject_float(s):
    raise VerificationError(f"JSON float literal forbidden: {s!r}")


def _reject_const(s):
    raise VerificationError(f"JSON non-finite constant forbidden: {s!r}")


def load_zero_float_json(path):
    raw = pathlib.Path(path).read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(
        raw.decode("utf-8"),
        parse_float=_reject_float,
        parse_constant=_reject_const,
    )
    return data, sha


def parse_int(obj, label):
    check(isinstance(obj, int) and not isinstance(obj, bool), f"{label}: expected int")
    return obj


def parse_rat(obj, label):
    if isinstance(obj, int) and not isinstance(obj, bool):
        return F(obj, 1)
    check(isinstance(obj, str), f"{label}: expected exact rational string or int")
    s = obj.strip()
    check(bool(s), f"{label}: empty string")
    check("." not in s and "e" not in s and "E" not in s, f"{label}: float syntax forbidden: {s}")
    if "/" in s:
        parts = s.split("/")
        check(len(parts) == 2, f"{label}: malformed fraction {s}")
        num = int(parts[0])
        den = int(parts[1])
        check(den > 0, f"{label}: nonpositive denominator {s}")
        return F(num, den)
    return F(int(s), 1)


# ---- Outward-rounded dyadic 2^PREC interval arithmetic ----
# Interval (lo, hi) represents [lo / ONE, hi / ONE] with exact integers lo <= hi.

def floor_div(a, b):
    check(b > 0, "floor_div: nonpositive denominator")
    return a // b


def ceil_div(a, b):
    check(b > 0, "ceil_div: nonpositive denominator")
    return -((-a) // b)


def iv_from_int(n):
    v = n << PREC
    return (v, v)


def iv_from_rat(q):
    num = q.numerator << PREC
    den = q.denominator
    return (floor_div(num, den), ceil_div(num, den))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    lo = min(p1, p2, p3, p4) >> PREC
    hi = -((-max(p1, p2, p3, p4)) >> PREC)
    return (lo, hi)


def iv_scale_rat(a, q):
    n = q.numerator
    d = q.denominator
    if n >= 0:
        return (floor_div(a[0] * n, d), ceil_div(a[1] * n, d))
    return (floor_div(a[1] * n, d), ceil_div(a[0] * n, d))


def iv_div_pos(a, b):
    check(b[0] > 0, "iv_div_pos: divisor not strictly positive")
    # [a0, a1] / [b0, b1]
    q1 = floor_div(a[0] << PREC, b[0])
    q2 = floor_div(a[0] << PREC, b[1])
    q3 = ceil_div(a[1] << PREC, b[0])
    q4 = ceil_div(a[1] << PREC, b[1])
    return (min(q1, q2), max(q3, q4))


def iv_sqrt_nonneg(a):
    check(a[0] >= 0, "iv_sqrt_nonneg: negative lower bound")
    lo = math.isqrt(a[0] << PREC)
    t_hi = a[1] << PREC
    r_hi = math.isqrt(t_hi)
    hi = r_hi if r_hi * r_hi == t_hi else r_hi + 1
    return (lo, hi)


def iv_abs_hi(a):
    return max(-a[0], a[1])


def iv_pow_nonneg(a, k):
    check(a[0] >= 0, "iv_pow_nonneg: negative base")
    if k == 0:
        return (ONE, ONE)
    res = (ONE, ONE)
    base = a
    e = k
    while e > 0:
        if e & 1:
            res = iv_mul(res, base)
        e >>= 1
        if e > 0:
            base = iv_mul(base, base)
    return res


def format_dyadic(x_int, digits=15):
    sign = "-" if x_int < 0 else ""
    ax = -x_int if x_int < 0 else x_int
    scale = 10 ** digits
    scaled = (ax * scale) >> PREC
    ip = scaled // scale
    fp = scaled % scale
    return f"{sign}{ip}.{fp:0{digits}d}"


# ---- Elementary transcendental enclosures (Machin pi, exp(-x), cos(x)) ----

def compute_atan_inv_int(m, extra_bits=24):
    """Exact enclosure of atan(1/m) at scale 2^(PREC + extra_bits) for integer m >= 2."""
    sh = PREC + extra_bits
    scale = 1 << sh
    m2 = m * m
    # Alternating series: sum_{k=0}^K (-1)^k / ((2k+1) * m^{2k+1})
    # Keep track of exact term bounds
    lo = 0
    hi = 0
    pow_m = m
    k = 0
    while True:
        denom = (2 * k + 1) * pow_m
        t_lo = scale // denom
        t_hi = ceil_div(scale, denom)
        if k & 1:
            # Subtract term: [lo - t_hi, hi - t_lo]
            lo -= t_hi
            hi -= t_lo
            if t_hi <= 1:
                # Next term is positive and <= t_hi <= 1, so true value in [lo, hi + t_hi]
                hi += t_hi
                break
        else:
            lo += t_lo
            hi += t_hi
            if t_hi <= 1:
                # Next term is negative and >= -t_hi, so true value in [lo - t_hi, hi]
                lo -= t_hi
                break
        pow_m *= m2
        k += 1
    return (lo, hi)


def compute_pi_iv():
    """Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    extra = 24
    a5 = compute_atan_inv_int(5, extra)
    a239 = compute_atan_inv_int(239, extra)
    # 16*a5 - 4*a239 at scale 2^(PREC+extra)
    p_lo = 16 * a5[0] - 4 * a239[1]
    p_hi = 16 * a5[1] - 4 * a239[0]
    return (p_lo >> extra, -((-p_hi) >> extra))


def exp_pos_iv_from_rat(x_rat):
    """Rigorous enclosure of exp(x) for exact rational x >= 0 at scale 2^PREC.
    Uses range reduction exp(x) = exp(x / 2^s)^{2^s} so y = x / 2^s <= 1/4."""
    check(x_rat >= 0, "exp_pos_iv_from_rat: negative x")
    if x_rat == 0:
        return (ONE, ONE)
    s = 0
    y = x_rat
    quarter = F(1, 4)
    while y > quarter:
        y = y * F(1, 2)
        s += 1
    # Work at high precision PREC + s + 24 so squaring s times loses zero accuracy
    extra = s + 24
    sh = PREC + extra
    scale = 1 << sh
    # exp(y) = sum_{k=0}^K y^k / k! + R_K, with 0 <= R_K <= 2 * y^{K+1}/(K+1)! (since y <= 1/4)
    sum_lo = scale
    sum_hi = scale
    term_q = F(1, 1)
    k = 1
    while True:
        term_q = term_q * y * F(1, k)
        num = term_q.numerator << sh
        den = term_q.denominator
        t_lo = num // den
        t_hi = ceil_div(num, den)
        sum_lo += t_lo
        sum_hi += t_hi
        if t_hi <= 1:
            # Remainder <= sum_{j>=1} y^j/(k+1)^j * term <= (y / (1 - y)) * term <= term (since y <= 1/4)
            sum_hi += t_hi + 1
            break
        k += 1
    # Square s times at scale 2^sh
    lo = sum_lo
    hi = sum_hi
    for _ in range(s):
        lo = (lo * lo) >> sh
        hi = -((-(hi * hi)) >> sh)
    return (lo >> extra, -((-hi) >> extra))


def exp_neg_rat_iv(x_rat):
    """Rigorous enclosure of exp(-x) for exact rational x >= 0."""
    check(x_rat >= 0, "exp_neg_rat_iv: x must be >= 0")
    if x_rat == 0:
        return (ONE, ONE)
    ep = exp_pos_iv_from_rat(x_rat)
    return iv_div_pos((ONE, ONE), ep)


def cos_iv_from_dyadic(x_iv, pi_iv):
    """Rigorous enclosure of cos(x) for x in [x_lo, x_hi] (dyadic 2^PREC).
    Reduces x mod 2*pi into [-pi, pi], then computes alternating Taylor series at midpoint
    plus exact 1st-derivative radius bound |cos'(t)| <= 1."""
    two_pi_lo = 2 * pi_iv[0]
    two_pi_hi = 2 * pi_iv[1]
    # Midpoint and radius of input interval
    x_mid = (x_iv[0] + x_iv[1]) >> 1
    rad = x_iv[1] - x_mid  # >= half-width
    # Reduce x_mid by k * 2*pi using nearest integer k
    two_pi_mid = (two_pi_lo + two_pi_hi) >> 1
    k = (x_mid + (two_pi_mid >> 1)) // two_pi_mid
    if k >= 0:
        r_lo = x_mid - k * two_pi_hi
        r_hi = x_mid - k * two_pi_lo
    else:
        r_lo = x_mid - k * two_pi_lo
        r_hi = x_mid - k * two_pi_hi
    # Include input radius
    r_lo -= rad
    r_hi += rad
    # Midpoint of reduced interval and total radius
    u_mid = (r_lo + r_hi) >> 1
    u_rad = r_hi - u_mid
    # Symmetry cos(-u) = cos(u)
    au = -u_mid if u_mid < 0 else u_mid
    # Further reduce au <= pi via cos(2*pi - u) = cos(u) if needed
    if au > pi_iv[1]:
        # au in [pi, 2*pi] -> use 2*pi - au
        c_lo = two_pi_lo - au
        c_hi = two_pi_hi - au
        u_mid = (c_lo + c_hi) >> 1
        u_rad += c_hi - u_mid
        au = -u_mid if u_mid < 0 else u_mid
    # Now evaluate cos(au) via alternating Taylor series at scale 2^(PREC+16)
    # Since |au| <= pi + eps < 3.2, series converges rapidly (k <= 32)
    extra = 16
    sh = PREC + extra
    scale = 1 << sh
    u_sc = au << extra
    u2_sc_lo = (u_sc * u_sc) >> sh
    u2_sc_hi = -((-(u_sc * u_sc)) >> sh)
    # Term_k = u^{2k} / (2k)!
    t_lo = scale
    t_hi = scale
    s_lo = scale
    s_hi = scale
    n = 1
    while True:
        denom = (2 * n - 1) * (2 * n)
        t_lo_new = floor_div((t_lo * u2_sc_lo) >> sh, denom)
        t_hi_new = ceil_div(-((-(t_hi * u2_sc_hi)) >> sh), denom)
        t_lo, t_hi = t_lo_new, t_hi_new
        if n & 1:
            s_lo -= t_hi
            s_hi -= t_lo
            if t_hi <= 2 and (2 * n) > 8:
                s_hi += t_hi
                break
        else:
            s_lo += t_lo
            s_hi += t_hi
            if t_hi <= 2 and (2 * n) > 8:
                s_lo -= t_hi
                break
        n += 1
        check(n < 100, "cos_iv_from_dyadic: series did not converge")
    cos_lo = (s_lo >> extra) - u_rad - 1
    cos_hi = (-((-s_hi) >> extra)) + u_rad + 1
    # Clamp to [-1, 1]
    if cos_lo < -ONE:
        cos_lo = -ONE
    if cos_hi > ONE:
        cos_hi = ONE
    return (cos_lo, cos_hi)


# ---- Haagerup coefficients alpha_m = pi * alpha_rat[m] ----

def build_haagerup_alpha_rat(n_max):
    """Exact Fraction alpha_rat[m] where alpha_m = pi * alpha_rat[m]."""
    out = [F(1, 4)]
    for m in range(n_max - 1):
        num = (2 * m + 1) * (2 * m + 1)
        den = 4 * (m + 1) * (m + 2)
        out.append(out[-1] * F(num, den))
    return out


# ---- Branch Type 1A: DMono P(s) = c0 ----

def verify_dmono(br, R_cut, alpha_rat, pi_iv):
    c0 = parse_rat(br["c0"], f"{br['id']}.c0")
    ac0 = -c0 if c0 < 0 else c0
    check(ac0 < F(1, 1), f"{br['id']}: |c0| >= 1")
    c0_iv = iv_from_rat(c0)
    c0_sq_iv = iv_mul(c0_iv, c0_iv)
    # Head q_n = pi * alpha_rat[n] * c0^{2n+1}
    q_iv = []
    cur_pow = c0_iv
    for n in range(R_cut):
        term_no_pi = iv_scale_rat(cur_pow, alpha_rat[n])
        q_iv.append(iv_mul(pi_iv, term_no_pi))
        if n + 1 < R_cut:
            cur_pow = iv_mul(cur_pow, c0_sq_iv)
    # Exact geometric infinite tail: sum_{n>=R} |q_n| <= pi * alpha_rat[R] * |c0|^{2R+1} / (1 - c0^2)
    # Compute exact alpha_rat[R]
    alpha_R_rat = alpha_rat[R_cut - 1] * F((2 * (R_cut - 1) + 1) ** 2, 4 * R_cut * (R_cut + 1))
    ac0_iv = iv_from_rat(ac0)
    ac0_pow = iv_pow_nonneg(ac0_iv, 2 * R_cut + 1)
    denom_rat = F(1, 1) - c0 * c0
    tail_no_pi = iv_scale_rat(ac0_pow, alpha_R_rat * F(denom_rat.denominator, denom_rat.numerator))
    tail_iv = iv_mul(pi_iv, tail_no_pi)
    return q_iv, tail_iv[1]


# ---- Branch Type 1B: RealRho P(s) = sum c_k s^k ----

def verify_realrho_cauchy_cover(terms, R_rad, B_bound, pi_iv, label):
    """Certify Re(R e^{i theta} P(R e^{i theta})^2) <= B_bound for ALL theta in [0, pi].
    Method (Stack A): exact cosine polynomial sum a_m cos(m theta) + adaptive bisection
    with midpoint Taylor cos(m theta_mid) and Lipschitz slope h * sum m |a_m|."""
    check(R_rad > F(1, 1), f"{label}: R_rad must be > 1")
    check(F(0, 1) <= B_bound < F(1, 1), f"{label}: B_bound must be in [0, 1)")
    # Build exact cosine coefficients a_m for m = j + k + 1
    cos_map = {}
    for j, cj in terms:
        for k, ck in terms:
            m = j + k + 1
            cos_map[m] = cos_map.get(m, F(0, 1)) + cj * ck * (R_rad ** m)
    cos_terms = [(m, am) for m, am in sorted(cos_map.items()) if am != 0]
    cos_iv_coeffs = [(m, iv_from_rat(am)) for m, am in cos_terms]
    # Total Lipschitz constant L = sum m * |a_m| (exact Fraction -> dyadic upper bound)
    L_rat = sum(F(m, 1) * (-am if am < 0 else am) for m, am in cos_terms)
    L_hi = iv_from_rat(L_rat)[1]
    B_lo = iv_from_rat(B_bound)[0]

    # Adaptive bisection covering [0, pi_hi]
    stack = [(0, pi_iv[1])]
    n_boxes = 0
    max_boxes = 20000
    while stack:
        th_l, th_r = stack.pop()
        th_m = (th_l + th_r) >> 1
        half_w = th_r - th_m  # >= exact half-width
        # Evaluate g(th_m) upper bound
        g_hi = 0
        for m, a_iv in cos_iv_coeffs:
            c_iv = cos_iv_from_dyadic((m * th_m, m * th_m), pi_iv)
            g_hi += iv_mul(a_iv, c_iv)[1]
        # Add Lipschitz margin: ceil(half_w * L_hi / ONE)
        lip_hi = -((-(half_w * L_hi)) >> PREC)
        if g_hi + lip_hi <= B_lo:
            n_boxes += 1
            continue
        check(n_boxes + len(stack) < max_boxes, f"{label}: Cauchy circle cover exceeded {max_boxes} boxes")
        check(th_r - th_l > 4, f"{label}: Cauchy circle cover failed to certify Re(s P(s)^2) <= B")
        stack.append((th_m, th_r))
        stack.append((th_l, th_m))
    return n_boxes


def verify_realrho(br, R_cut, alpha_rat, pi_iv):
    label = br["id"]
    raw_terms = br["terms"]
    check(isinstance(raw_terms, list) and len(raw_terms) >= 1, f"{label}: empty terms")
    terms = []
    seen_k = set()
    l1_norm = F(0, 1)
    max_k = 0
    for pair in raw_terms:
        check(isinstance(pair, list) and len(pair) == 2, f"{label}: bad term")
        k = parse_int(pair[0], f"{label}.k")
        check(k >= 0 and k not in seen_k, f"{label}: invalid/duplicate exponent {k}")
        seen_k.add(k)
        c = parse_rat(pair[1], f"{label}.c_{k}")
        terms.append((k, c))
        l1_norm += (-c if c < 0 else c)
        if k > max_k:
            max_k = k
    check(l1_norm <= F(1, 1), f"{label}: L1 norm {l1_norm} > 1")

    R_rad = parse_rat(br["R_rad"], f"{label}.R_rad")
    B_bound = parse_rat(br["B_bound"], f"{label}.B_bound")
    n_boxes = verify_realrho_cauchy_cover(terms, R_rad, B_bound, pi_iv, label)

    # Compute outward-rounded head series q_n = pi * sum_{m=0}^n alpha_rat[m] * [s^{n-m}] P(s)^{2m+1}
    # Represent polynomials as lists of dyadic intervals up to length R_cut
    P_lo = [0] * (max_k + 1)
    P_hi = [0] * (max_k + 1)
    for k, c in terms:
        iv = iv_from_rat(c)
        P_lo[k] = iv[0]
        P_hi[k] = iv[1]
    # Sparse P^2 exact Fraction -> dyadic intervals!
    P2_map = {}
    for j, cj in terms:
        for k, ck in terms:
            P2_map[j + k] = P2_map.get(j + k, F(0, 1)) + cj * ck
    P2_sparse = [(k, iv_from_rat(v)) for k, v in sorted(P2_map.items()) if v != 0 and k < R_cut]

    # Exact dyadic intervals for alpha_rat[m]
    alpha_rat_iv = [iv_from_rat(a) for a in alpha_rat]

    out_lo = [0] * R_cut
    out_hi = [0] * R_cut
    # cur = P(s)^{2m+1}, truncated to length R_cut - m
    cur_lo = P_lo[:R_cut]
    cur_hi = P_hi[:R_cut]
    for m in range(R_cut):
        a_iv = alpha_rat_iv[m]
        lim = min(len(cur_lo), R_cut - m)
        for j in range(lim):
            prod = iv_mul(a_iv, (cur_lo[j], cur_hi[j]))
            out_lo[m + j] += prod[0]
            out_hi[m + j] += prod[1]
        if m + 1 < R_cut:
            next_lim = R_cut - m - 1
            # Multiply cur by P2_sparse, truncated to next_lim
            new_len = min(next_lim, len(cur_lo) + (P2_sparse[-1][0] if P2_sparse else 0))
            nxt_lo = [0] * new_len
            nxt_hi = [0] * new_len
            for k2, p2_iv in P2_sparse:
                if k2 >= next_lim:
                    break
                p2l, p2h = p2_iv
                j_max = min(len(cur_lo), new_len - k2)
                for j in range(j_max):
                    cl = cur_lo[j]
                    ch = cur_hi[j]
                    if cl == 0 and ch == 0:
                        continue
                    q1 = cl * p2l
                    q2 = cl * p2h
                    q3 = ch * p2l
                    q4 = ch * p2h
                    nxt_lo[j + k2] += min(q1, q2, q3, q4) >> PREC
                    nxt_hi[j + k2] += -((-max(q1, q2, q3, q4)) >> PREC)
            cur_lo, cur_hi = nxt_lo, nxt_hi

    q_iv = [iv_mul(pi_iv, (out_lo[n], out_hi[n])) for n in range(R_cut)]

    # Cauchy infinite tail bound: (pi_hi / 4) * M_P(R_rad) / (sqrt(1 - B) * R_rad^{R-1} * (R_rad - 1))
    M_P_rat = sum((-c if c < 0 else c) * (R_rad ** k) for k, c in terms)
    denom_rat = (R_rad ** (R_cut - 1)) * (R_rad - F(1, 1))
    num_rat = M_P_rat * F(1, 4) * F(denom_rat.denominator, denom_rat.numerator)
    num_iv = iv_mul(pi_iv, iv_from_rat(num_rat))
    sqrt_1mB = iv_sqrt_nonneg(iv_from_rat(F(1, 1) - B_bound))
    tail_iv = iv_div_pos(num_iv, sqrt_1mB)
    return q_iv, tail_iv[1], n_boxes


# ---- Branch Type 2: SmoothZeroQuad ----

def verify_zq_disk_one_side(c_re_rat, c_im_rat, p_list, lam_list, t_cut, label):
    """Prove |F(t)|^2 <= 1 for ALL t in [0, inf) via:
      1. Analytic monotone tail on [t_cut, inf)
      2. Adaptive 1st-order midpoint-slope bisection on [0, t_cut].
    """
    p_max = max(p_list)
    lam_min = min(lam_list)
    # Verify strict monotonicity condition 2 * lam_min * t_cut^2 > 2 * p_max + 1
    check(
        F(2, 1) * lam_min * F(t_cut * t_cut, 1) > F(2 * p_max + 1, 1),
        f"{label}: t_cut={t_cut} too small for strict decay",
    )
    # Build flat list of (p, lam, cr_iv, ci_iv, abs_c_hi) for j = 1..NB-1
    nb = 1 + len(p_list) * len(lam_list)
    check(len(c_re_rat) == nb and len(c_im_rat) == nb, f"{label}: coeff length mismatch")
    c0_re_iv = iv_from_rat(c_re_rat[0])
    c0_im_iv = iv_from_rat(c_im_rat[0])
    c0_abs_sq_hi = iv_add(iv_mul(c0_re_iv, c0_re_iv), iv_mul(c0_im_iv, c0_im_iv))[1]
    c0_abs_hi = iv_sqrt_nonneg((0, c0_abs_sq_hi))[1]
    check(c0_abs_sq_hi <= ONE, f"{label}: |c_0|^2 > 1")

    basis = []
    idx = 1
    for p in p_list:
        for lam in lam_list:
            cr = iv_from_rat(c_re_rat[idx])
            ci = iv_from_rat(c_im_rat[idx])
            csq_hi = iv_add(iv_mul(cr, cr), iv_mul(ci, ci))[1]
            cabs_hi = iv_sqrt_nonneg((0, csq_hi))[1]
            basis.append((p, lam, cr, ci, cabs_hi))
            idx += 1

    # 1. Analytic tail on [t_cut, inf): |F(t)| <= |c_0| + sum |c_j| t_cut^{2p+1} exp(-lam t_cut^2) <= 1
    t_cut_q = F(t_cut, 1)
    t_cut_sq_q = F(t_cut * t_cut, 1)
    tail_sum_hi = c0_abs_hi
    for p, lam, _, _, cabs_hi in basis:
        exp_iv = exp_neg_rat_iv(lam * t_cut_sq_q)
        pow_q = t_cut_q ** (2 * p + 1)
        b_hi = iv_scale_rat(exp_iv, pow_q)[1]
        tail_sum_hi += -((-(cabs_hi * b_hi)) >> PREC)
    check(tail_sum_hi <= ONE, f"{label}: analytic tail on [{t_cut}, inf) failed: {format_dyadic(tail_sum_hi)}")

    # 2. Adaptive 2nd-order midpoint Taylor bisection on [0, t_cut]
    # F(tm + delta) = F(tm) + delta*F'(tm) + R_2, |R_2| <= (hw^2 / 2) * M2
    # Since |F(tm) + delta*F'(tm)|^2 is convex in delta in [-hw, hw], its max is at delta = +-hw!
    exp_cache = {}

    def get_exp(lam, t2_q):
        key = (lam, t2_q)
        v = exp_cache.get(key)
        if v is None:
            v = exp_neg_rat_iv(lam * t2_q)
            exp_cache[key] = v
        return v

    stack = [(F(0, 1), F(t_cut, 1))]
    n_boxes = 0
    max_boxes = 15000
    while stack:
        tl, tr = stack.pop()
        tm = (tl + tr) * F(1, 2)
        hw = (tr - tl) * F(1, 2)
        tm2 = tm * tm
        tl2 = tl * tl
        tr2 = tr * tr
        # Evaluate F(tm) and F'(tm) WITH full cancellation, plus M2 bound on [tl, tr]
        fre = c0_re_iv
        fim = c0_im_iv
        fpre = (0, 0)
        fpim = (0, 0)
        m2_hi = 0
        for p, lam, cr, ci, cabs_hi in basis:
            q = 2 * p + 1
            em = get_exp(lam, tm2)
            # Value b(tm) = tm^q * exp(-lam tm^2)
            bm = iv_scale_rat(em, tm ** q)
            fre = iv_add(fre, iv_mul(cr, bm))
            fim = iv_add(fim, iv_mul(ci, bm))
            # 1st derivative b'(tm) = (q * tm^{q-1} - 2*lam * tm^{q+1}) * exp(-lam tm^2)
            d1_poly = F(q, 1) * (tm ** (q - 1)) - F(2, 1) * lam * (tm ** (q + 1))
            bpm = iv_scale_rat(em, d1_poly)
            fpre = iv_add(fpre, iv_mul(cr, bpm))
            fpim = iv_add(fpim, iv_mul(ci, bpm))
            # 2nd derivative on [tl, tr]:
            # b''(t) = (q*(q-1)*t^{q-2} - 2*lam*(2*q+1)*t^q + 4*lam^2*t^{q+2}) * exp(-lam t^2)
            el = get_exp(lam, tl2)
            er = get_exp(lam, tr2)
            if q >= 3:
                pos1_lo = iv_scale_rat(er, F(q * (q - 1), 1) * (tl ** (q - 2)))[0]
                pos1_hi = iv_scale_rat(el, F(q * (q - 1), 1) * (tr ** (q - 2)))[1]
            else:
                pos1_lo, pos1_hi = 0, 0
            neg2_lo = iv_scale_rat(er, F(2 * (2 * q + 1), 1) * lam * (tl ** q))[0]
            neg2_hi = iv_scale_rat(el, F(2 * (2 * q + 1), 1) * lam * (tr ** q))[1]
            pos3_lo = iv_scale_rat(er, F(4, 1) * lam * lam * (tl ** (q + 2)))[0]
            pos3_hi = iv_scale_rat(el, F(4, 1) * lam * lam * (tr ** (q + 2)))[1]
            b2_lo = pos1_lo + pos3_lo - neg2_hi
            b2_hi = pos1_hi + pos3_hi - neg2_lo
            b2_abs_hi = max(-b2_lo, b2_hi)
            m2_hi += -((-(cabs_hi * b2_abs_hi)) >> PREC)
        # Endpoint linearizations L(+hw) and L(-hw)
        h_fpre = iv_scale_rat(fpre, hw)
        h_fpim = iv_scale_rat(fpim, hw)
        re_p = iv_add(fre, h_fpre)
        im_p = iv_add(fim, h_fpim)
        re_m = iv_sub(fre, h_fpre)
        im_m = iv_sub(fim, h_fpim)
        n2_p_hi = iv_add(iv_mul(re_p, re_p), iv_mul(im_p, im_p))[1]
        n2_m_hi = iv_add(iv_mul(re_m, re_m), iv_mul(im_m, im_m))[1]
        lin_abs_hi = iv_sqrt_nonneg((0, max(n2_p_hi, n2_m_hi)))[1]
        rem_hi = iv_scale_rat((0, m2_hi), hw * hw * F(1, 2))[1]
        if lin_abs_hi + rem_hi <= ONE:
            n_boxes += 1
            continue
        check(n_boxes + len(stack) < max_boxes, f"{label}: disk cover exceeded {max_boxes} boxes")
        check(hw > F(1, 1 << 36), f"{label}: disk cover failed near t={tm}")
        stack.append((tm, tr))
        stack.append((tl, tm))
    return n_boxes


def verify_smooth_zeroquad(br, R_cut, pi_iv):
    label = br["id"]
    p_list = [parse_int(p, f"{label}.p") for p in br["p_list"]]
    lam_ks = [parse_int(k, f"{label}.lam_k") for k in br["lam_num_pow2_k"]]
    lam_den = parse_int(br["lam_den"], f"{label}.lam_den")
    check(lam_den > 0, f"{label}: bad lam_den")
    lam_list = [F(1 << k, lam_den) for k in lam_ks]
    c_den = parse_int(br["coeff_den"], f"{label}.coeff_den")
    check(c_den > 0, f"{label}: bad coeff_den")
    t_cut = parse_int(br["t_cut"], f"{label}.t_cut")

    nb = 1 + len(p_list) * len(lam_list)
    cf_re_num = [parse_int(x, f"{label}.cf_re") for x in br["cf_re_num"]]
    cf_im_num = [parse_int(x, f"{label}.cf_im") for x in br["cf_im_num"]]
    cg_re_num = [parse_int(x, f"{label}.cg_re") for x in br["cg_re_num"]]
    cg_im_num = [parse_int(x, f"{label}.cg_im") for x in br["cg_im_num"]]
    check(
        len(cf_re_num) == nb and len(cf_im_num) == nb and len(cg_re_num) == nb and len(cg_im_num) == nb,
        f"{label}: coeff vector length mismatch",
    )

    # 1. EXACT orthogonality at infinity: Re(cf[0] * conj(cg[0])) == 0
    ortho_num = cf_re_num[0] * cg_re_num[0] + cf_im_num[0] * cg_im_num[0]
    check(ortho_num == 0, f"{label}: orthogonality at infinity violated: {ortho_num} != 0")

    cf_re_rat = [F(x, c_den) for x in cf_re_num]
    cf_im_rat = [F(x, c_den) for x in cf_im_num]
    cg_re_rat = [F(x, c_den) for x in cg_re_num]
    cg_im_rat = [F(x, c_den) for x in cg_im_num]

    # 2. Unconditional disk bounds |F(t)|^2 <= 1 and |G(t)|^2 <= 1 on [0, inf)
    boxes_f = verify_zq_disk_one_side(cf_re_rat, cf_im_rat, p_list, lam_list, t_cut, f"{label}.F")
    boxes_g = verify_zq_disk_one_side(cg_re_rat, cg_im_rat, p_list, lam_list, t_cut, f"{label}.G")

    # 3. Compute exact outward-rounded series coefficients q_n = (n+1) * Re(alpha_n(F) * conj(alpha_n(G)))
    sqrt_pi_iv = iv_sqrt_nonneg(pi_iv)
    # psi_const(n) = sqrt(pi) * psi_const_rat(n)
    psi_c_iv = []
    cur_rat = F(1, 2)
    for n in range(R_cut + 1):
        psi_c_iv.append(iv_scale_rat(sqrt_pi_iv, cur_rat))
        cur_rat = cur_rat * F(2 * n + 1, 2 * (n + 2))

    # Build basis psi_p(lam, n) for n = 0..R_cut-1 in dyadic intervals using exact recurrence
    # (n+1) psi_p(lam, n) = (p+1)! / (1+lam)^{p+2} * sum_{j=0}^p (-1)^j C(p, j) C(n-j+p+1, p+1) u^{n-j}
    cf_re_iv = [iv_from_rat(q) for q in cf_re_rat]
    cf_im_iv = [iv_from_rat(q) for q in cf_im_rat]
    cg_re_iv = [iv_from_rat(q) for q in cg_re_rat]
    cg_im_iv = [iv_from_rat(q) for q in cg_im_rat]

    af_re = [iv_mul(cf_re_iv[0], psi_c_iv[n]) for n in range(R_cut)]
    af_im = [iv_mul(cf_im_iv[0], psi_c_iv[n]) for n in range(R_cut)]
    ag_re = [iv_mul(cg_re_iv[0], psi_c_iv[n]) for n in range(R_cut)]
    ag_im = [iv_mul(cg_im_iv[0], psi_c_iv[n]) for n in range(R_cut)]

    # Precompute u^k intervals for each lam
    u_pows = {}
    for lam in lam_list:
        u_rat = lam * F((F(1, 1) + lam).denominator, (F(1, 1) + lam).numerator)
        u_iv = iv_from_rat(u_rat)
        pows = [(ONE, ONE)]
        for _ in range(R_cut):
            pows.append(iv_mul(pows[-1], u_iv))
        u_pows[lam] = (u_rat, pows)

    idx = 1
    for p in p_list:
        fac_p1 = math.factorial(p + 1)
        binom_p = [((-1) ** j) * math.comb(p, j) for j in range(p + 1)]
        for lam in lam_list:
            _, pows = u_pows[lam]
            scale_rat = F(fac_p1, 1) * (F((F(1, 1) + lam).denominator, (F(1, 1) + lam).numerator) ** (p + 2))
            cfr = cf_re_iv[idx]
            cfi = cf_im_iv[idx]
            cgr = cg_re_iv[idx]
            cgi = cg_im_iv[idx]
            for n in range(R_cut):
                s_lo = 0
                s_hi = 0
                for j in range(p + 1):
                    if n >= j:
                        coef_int = binom_p[j] * math.comb(n - j + p + 1, p + 1)
                        term = iv_scale_rat(pows[n - j], F(coef_int, 1))
                        s_lo += term[0]
                        s_hi += term[1]
                psi_iv = iv_scale_rat((s_lo, s_hi), scale_rat * F(1, n + 1))
                af_re[n] = iv_add(af_re[n], iv_mul(cfr, psi_iv))
                af_im[n] = iv_add(af_im[n], iv_mul(cfi, psi_iv))
                ag_re[n] = iv_add(ag_re[n], iv_mul(cgr, psi_iv))
                ag_im[n] = iv_add(ag_im[n], iv_mul(cgi, psi_iv))
            idx += 1

    q_iv = []
    for n in range(R_cut):
        re_prod = iv_add(iv_mul(af_re[n], ag_re[n]), iv_mul(af_im[n], ag_im[n]))
        q_iv.append(iv_scale_rat(re_prod, F(n + 1, 1)))

    # 4. Exact closed-form infinite geometric tail sum_{n>=R_cut} |q_n|!
    # Since Re(cf[0]*conj(cg[0])) == 0:
    #   |q_n| <= |cf[0]| * psi_const(n) * |(n+1) tilde_ag_n|
    #          + |cg[0]| * psi_const(n) * |(n+1) tilde_af_n|
    #          + (1/(n+1)) * |(n+1) tilde_af_n| * |(n+1) tilde_ag_n|.
    # For each term j=(p, lam):
    #   |(n+1) psi_p(lam, n)| <= A_{p, lam} * C(n + p + 1, p + 1) * u^n
    # where A_{p, lam} = 2^p * (p+1)! / ((1+lam)^{p+2} * u^p) (since u^{n-j} <= u^{n-p} and C(n-j+p+1, p+1) <= C(n+p+1, p+1)).
    # Also note C(n+a, a) * C(n+b, b) <= C(a+b, a) * C(n+a+b, a+b) (since (n+1)...(n+a) * (n+1)...(n+b) <= (n+1)...(n+a+b)!!
    # Let's verify that elementary inequality: for n >= 0, a, b >= 1:
    #   C(n+a, a) * C(n+b, b) = [(n+a)...(n+1)/a!] * [(n+b)...(n+1)/b!]
    #   and C(n+a+b, a+b) * C(a+b, a) = [(n+a+b)...(n+1)] / (a! b!)
    #   Comparing numerator factors pairwise: (n+a+1)...(n+a+b) >= (n+1)...(n+b)! YES, EXACTLY TRUE for all n >= 0!!
    # And sum_{n>=R} C(n+d, d) * r^n <= C(R+d, d) * r^R / (1 - rho), where rho = ((R+d+1)/(R+1)) * r < 1!
    psi_c_R_hi = psi_c_iv[R_cut][1]
    cf0_abs_hi = iv_sqrt_nonneg((0, iv_add(iv_mul(cf_re_iv[0], cf_re_iv[0]), iv_mul(cf_im_iv[0], cf_im_iv[0]))[1]))[1]
    cg0_abs_hi = iv_sqrt_nonneg((0, iv_add(iv_mul(cg_re_iv[0], cg_re_iv[0]), iv_mul(cg_im_iv[0], cg_im_iv[0]))[1]))[1]

    # Collect per-term (d = p+1, u_rat, Mf_hi, Mg_hi) where |(n+1) c_j psi_j(n)| <= M_j * C(n+d, d) * u^n
    term_maj = []
    idx = 1
    for p in p_list:
        d = p + 1
        fac_p1 = math.factorial(p + 1)
        pow2_p = 1 << p
        for lam in lam_list:
            u_rat, _ = u_pows[lam]
            inv_1plam = F((F(1, 1) + lam).denominator, (F(1, 1) + lam).numerator)
            inv_u = F(u_rat.denominator, u_rat.numerator)
            A_rat = F(pow2_p * fac_p1, 1) * (inv_1plam ** (p + 2)) * (inv_u ** p)
            cf_abs_hi = iv_sqrt_nonneg((0, iv_add(iv_mul(cf_re_iv[idx], cf_re_iv[idx]), iv_mul(cf_im_iv[idx], cf_im_iv[idx]))[1]))[1]
            cg_abs_hi = iv_sqrt_nonneg((0, iv_add(iv_mul(cg_re_iv[idx], cg_re_iv[idx]), iv_mul(cg_im_iv[idx], cg_im_iv[idx]))[1]))[1]
            Mf_hi = iv_scale_rat((0, cf_abs_hi), A_rat)[1]
            Mg_hi = iv_scale_rat((0, cg_abs_hi), A_rat)[1]
            term_maj.append((d, u_rat, Mf_hi, Mg_hi))
            idx += 1

    def geom_binom_tail_hi(d, r_rat):
        """Rigorous upper bound on sum_{n>=R_cut} C(n+d, d) * r^n."""
        rho = F(R_cut + d + 1, R_cut + 1) * r_rat
        check(rho < F(1, 1), f"{label}: geometric tail ratio rho={rho} >= 1 for d={d}, r={r_rat}")
        one_m_rho = F(1, 1) - rho
        inv_omr = F(one_m_rho.denominator, one_m_rho.numerator)
        r_iv = iv_from_rat(r_rat)
        r_pow = iv_pow_nonneg(r_iv, R_cut)
        fac = F(math.comb(R_cut + d, d), 1) * inv_omr
        return iv_scale_rat(r_pow, fac)[1]

    # Sum linear cross terms with unitSign:
    tail_hi = 0
    for d, u_rat, Mf_hi, Mg_hi in term_maj:
        s_hi = geom_binom_tail_hi(d, u_rat)
        # |cf[0]| * psi_const(R) * Mg * s + |cg[0]| * psi_const(R) * Mf * s
        t1 = iv_mul((0, cf0_abs_hi), (0, psi_c_R_hi))[1]
        t1 = iv_mul((0, t1), (0, Mg_hi))[1]
        t1 = iv_mul((0, t1), (0, s_hi))[1]
        t2 = iv_mul((0, cg0_abs_hi), (0, psi_c_R_hi))[1]
        t2 = iv_mul((0, t2), (0, Mf_hi))[1]
        t2 = iv_mul((0, t2), (0, s_hi))[1]
        tail_hi += t1 + t2

    # Sum quadratic terms (1/(R+1)) * sum_{j,k} Mf_j * Mg_k * C(dj+dk, dj) * sum_{n>=R} C(n+dj+dk, dj+dk) (u_j u_k)^n
    # Cache geom_binom_tail_hi by (d_sum, u_prod)
    gb_cache = {}
    inv_R1 = F(1, R_cut + 1)
    for d1, u1, Mf1, _ in term_maj:
        if Mf1 == 0:
            continue
        for d2, u2, _, Mg2 in term_maj:
            if Mg2 == 0:
                continue
            ds = d1 + d2
            up = u1 * u2
            key = (ds, up)
            if key not in gb_cache:
                gb_cache[key] = geom_binom_tail_hi(ds, up)
            s_hi = gb_cache[key]
            c_comb = F(math.comb(ds, d1), 1) * inv_R1
            prod = iv_mul((0, Mf1), (0, Mg2))[1]
            prod = iv_mul((0, prod), (0, s_hi))[1]
            tail_hi += iv_scale_rat((0, prod), c_comb)[1]

    return q_iv, tail_hi, boxes_f, boxes_g


def verify_certificate(cert_path, quiet=False):
    t_start = time.monotonic()
    data, sha = load_zero_float_json(cert_path)
    check(data.get("constant") == "C_10b", "constant must be C_10b")
    R_cut = parse_int(data["series_cutoff_R"], "series_cutoff_R")
    check(R_cut >= 20, "series_cutoff_R too small")
    weight_den = parse_int(data["weight_den"], "weight_den")
    check(weight_den > 0, "weight_den must be positive")
    claim = parse_rat(data["claimed_upper_bound"], "claimed_upper_bound")
    check(claim > F(0, 1), "claimed_upper_bound must be positive")
    check(
        claim.numerator * LIVE_WR_DEN < claim.denominator * LIVE_WR_NUM,
        f"claimed bound {claim} does not strictly beat live record {LIVE_WR_NUM}/{LIVE_WR_DEN}",
    )

    branches = data["branches"]
    check(isinstance(branches, list) and len(branches) >= 1, "empty branches")

    # Verify weight simplex
    w_sum = 0
    for br in branches:
        wn = parse_int(br["weight_num"], f"{br.get('id', '?')}.weight_num")
        check(wn > 0, f"{br.get('id', '?')}: weight_num must be strictly positive")
        w_sum += wn
    check(w_sum <= weight_den, f"weight sum {w_sum} > weight_den {weight_den}")

    # Compute pi and Haagerup alpha_rat
    pi_iv = compute_pi_iv()
    alpha_rat = build_haagerup_alpha_rat(R_cut)

    Q_lo = [0] * R_cut
    Q_hi = [0] * R_cut
    total_tail_hi = 0
    stats = {"DMono": 0, "RealRho": 0, "SmoothZeroQuad": 0, "rr_boxes": 0, "zq_boxes_f": 0, "zq_boxes_g": 0}

    for br in branches:
        btype = br["type"]
        wn = br["weight_num"]
        w_rat = F(wn, weight_den)
        if btype == "DMono":
            q_iv, t_hi = verify_dmono(br, R_cut, alpha_rat, pi_iv)
            stats["DMono"] += 1
        elif btype == "RealRho":
            q_iv, t_hi, nb = verify_realrho(br, R_cut, alpha_rat, pi_iv)
            stats["RealRho"] += 1
            stats["rr_boxes"] += nb
        elif btype == "SmoothZeroQuad":
            q_iv, t_hi, bf, bg = verify_smooth_zeroquad(br, R_cut, pi_iv)
            stats["SmoothZeroQuad"] += 1
            stats["zq_boxes_f"] += bf
            stats["zq_boxes_g"] += bg
        else:
            raise VerificationError(f"Unknown branch type: {btype}")

        for n in range(R_cut):
            wq = iv_scale_rat(q_iv[n], w_rat)
            Q_lo[n] += wq[0]
            Q_hi[n] += wq[1]
        total_tail_hi += iv_scale_rat((0, t_hi), w_rat)[1]

    # Assemble master margin M_lo = Q_0^lo - sum_{n=1}^{R-1} |Q_n|^hi - total_tail_hi
    res_sum_hi = 0
    for n in range(1, R_cut):
        res_sum_hi += iv_abs_hi((Q_lo[n], Q_hi[n]))
    M_lo = Q_lo[0] - res_sum_hi - total_tail_hi
    check(M_lo > 0, f"Certified margin nonpositive: {M_lo}")

    # Certify claim * M_lo > ONE (strict upper bound C_10b <= 1/M_lo < claim)
    lhs = claim.numerator * M_lo
    rhs = claim.denominator * ONE
    check(lhs > rhs, f"Claimed bound {claim} NOT certified: 1/M_lo >= {claim}")

    # Also compute exact outward-rounded UB = ceil(ONE^2 / M_lo)
    ub_hi = ceil_div(ONE * ONE, M_lo)
    elapsed_ms = int((time.monotonic() - t_start) * 1000)

    result = {
        "verifier": "V1_dyadic_2pow112_machin_lipschitz",
        "status": "PASS",
        "cert_sha256": sha,
        "R_cut": R_cut,
        "branches_total": len(branches),
        "stats": stats,
        "Q0_lo": format_dyadic(Q_lo[0], 15),
        "res_1_Rm1_hi": format_dyadic(res_sum_hi, 15),
        "tail_hi": format_dyadic(total_tail_hi, 15),
        "M_lo": format_dyadic(M_lo, 15),
        "certified_ub_hi": format_dyadic(ub_hi, 15),
        "claimed_upper_bound": f"{claim.numerator}/{claim.denominator}",
        "elapsed_ms": elapsed_ms,
    }
    if not quiet:
        print(f"[V1 PASS] C_10b <= {result['certified_ub_hi']} < {result['claimed_upper_bound']} (beats {LIVE_WR_NUM}/{LIVE_WR_DEN})")
        print(f"  Q0_lo       = {result['Q0_lo']}")
        print(f"  res_1..R_hi = {result['res_1_Rm1_hi']}")
        print(f"  tail_hi     = {result['tail_hi']}")
        print(f"  M_lo        = {result['M_lo']}")
        print(f"  Branches    = {stats} | cert SHA-256={sha[:16]}... | time={elapsed_ms}ms")
    return result


def main():
    ap = argparse.ArgumentParser(description="Independent Zero-Float Verifier #1 for C_10b")
    ap.add_argument("--cert", required=True, help="Path to zero-float JSON certificate")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()
    try:
        verify_certificate(args.cert, quiet=args.quiet)
        return 0
    except VerificationError as exc:
        if not args.quiet:
            print(f"[V1 REJECT] {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
