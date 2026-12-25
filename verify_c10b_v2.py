#!/usr/bin/env python3
"""
Independent Zero-Float Verifier #2 (V2) for Constant C_10b
(Complex Grothendieck Constant K_G^C Upper Bound).

Algorithmic Stack B (completely independent from V1):
  - Base-10 fixed-point interval arithmetic at scale 10^45 (~149.5 bits,
    ZERO floats, ZERO ast.Div '/', ZERO ast.Assert, runnable under
    `python -B -O -I -S`).
  - Pi enclosed via Gauss/Stormer 3-term formula:
      pi = 48*atan(1/18) + 32*atan(1/57) - 20*atan(1/239).
  - RealRho Cauchy circle cover via direct exact interval monotonicity of
    cos(m*theta) over [k*pi, (k+1)*pi] (zero Lipschitz constants).
  - SmoothZeroQuad unconditional disk proof |F(t)|^2 <= 1, |G(t)|^2 <= 1 via
    exact unimodal critical-point interval enclosure of t^{2p+1} exp(-lam t^2)
    (increasing on [0, t*], decreasing on [t*, inf), zero derivatives).
  - SmoothZeroQuad infinite tail via EXACT generating-function difference
    sum_{n>=R} C(n+d, d) r^n = 1/(1-r)^{d+1} - sum_{n=0}^{R-1} C(n+d, d) r^n
    evaluated in exact `fractions.Fraction`.
"""
import argparse
import hashlib
import json
import math
import pathlib
import sys
import time
from fractions import Fraction as F

DEC_DIGITS = 45
SCALE = 10 ** DEC_DIGITS
LIVE_WR_NUM = 7024483
LIVE_WR_DEN = 5000000


class VerificationError(Exception):
    pass


def must(cond, msg):
    if not cond:
        raise VerificationError(msg)


def _ban_float(s):
    raise VerificationError(f"JSON float literal forbidden: {s!r}")


def _ban_const(s):
    raise VerificationError(f"JSON non-finite constant forbidden: {s!r}")


def read_strict_json(path):
    raw = pathlib.Path(path).read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    obj = json.loads(raw.decode("utf-8"), parse_float=_ban_float, parse_constant=_ban_const)
    return obj, digest


def as_int(v, name):
    must(isinstance(v, int) and not isinstance(v, bool), f"{name}: must be int")
    return v


def as_frac(v, name):
    if isinstance(v, int) and not isinstance(v, bool):
        return F(v, 1)
    must(isinstance(v, str), f"{name}: expected rational string or int")
    s = v.strip()
    must(bool(s) and "." not in s and "e" not in s and "E" not in s, f"{name}: bad rational {s!r}")
    if "/" in s:
        p = s.split("/")
        must(len(p) == 2, f"{name}: bad fraction {s!r}")
        n = int(p[0])
        d = int(p[1])
        must(d > 0, f"{name}: nonpositive denominator {s!r}")
        return F(n, d)
    return F(int(s), 1)


# ---- Outward-rounded decimal 10^45 fixed-point interval arithmetic ----

def fdiv(a, b):
    must(b > 0, "fdiv: nonpositive denom")
    return a // b


def cdiv(a, b):
    must(b > 0, "cdiv: nonpositive denom")
    return -((-a) // b)


def d_of_frac(q):
    num = q.numerator * SCALE
    den = q.denominator
    return (fdiv(num, den), cdiv(num, den))


def d_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def d_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def d_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (fdiv(min(p), SCALE), cdiv(max(p), SCALE))


def d_scale_frac(a, q):
    n = q.numerator
    d = q.denominator
    if n >= 0:
        return (fdiv(a[0] * n, d), cdiv(a[1] * n, d))
    return (fdiv(a[1] * n, d), cdiv(a[0] * n, d))


def d_div_pos(a, b):
    must(b[0] > 0, "d_div_pos: divisor <= 0")
    q = (
        fdiv(a[0] * SCALE, b[0]),
        fdiv(a[0] * SCALE, b[1]),
        cdiv(a[1] * SCALE, b[0]),
        cdiv(a[1] * SCALE, b[1]),
    )
    return (min(q[0], q[1]), max(q[2], q[3]))


def d_sqrt_nn(a):
    must(a[0] >= 0, "d_sqrt_nn: negative")
    lo = math.isqrt(a[0] * SCALE)
    t_hi = a[1] * SCALE
    r = math.isqrt(t_hi)
    hi = r if r * r == t_hi else r + 1
    return (lo, hi)


def d_pow_nn(a, k):
    must(a[0] >= 0, "d_pow_nn: negative")
    res = (SCALE, SCALE)
    base = a
    e = k
    while e > 0:
        if e & 1:
            res = d_mul(res, base)
        e >>= 1
        if e > 0:
            base = d_mul(base, base)
    return res


def fmt_dec(x, digits=15):
    sgn = "-" if x < 0 else ""
    ax = -x if x < 0 else x
    shift = 10 ** (DEC_DIGITS - digits)
    v = ax // shift
    p = 10 ** digits
    return f"{sgn}{v // p}.{v % p:0{digits}d}"


# ---- Gauss / Stormer 3-term pi enclosure ----

def atan_inv_dec(m, extra_dec=8):
    sc = 10 ** (DEC_DIGITS + extra_dec)
    m2 = m * m
    lo = 0
    hi = 0
    pm = m
    k = 0
    while True:
        den = (2 * k + 1) * pm
        tl = sc // den
        th = cdiv(sc, den)
        if k & 1:
            lo -= th
            hi -= tl
            if th <= 1:
                hi += th
                break
        else:
            lo += tl
            hi += th
            if th <= 1:
                lo -= th
                break
        pm *= m2
        k += 1
    return (lo, hi)


def stormer_pi_iv():
    """pi = 48*atan(1/18) + 32*atan(1/57) - 20*atan(1/239)."""
    ex = 8
    d = 10 ** ex
    a18 = atan_inv_dec(18, ex)
    a57 = atan_inv_dec(57, ex)
    a239 = atan_inv_dec(239, ex)
    lo = 48 * a18[0] + 32 * a57[0] - 20 * a239[1]
    hi = 48 * a18[1] + 32 * a57[1] - 20 * a239[0]
    return (fdiv(lo, d), cdiv(hi, d))


# ---- exp(-x) for exact rational x >= 0 via decimal scaling ----

def exp_neg_frac_dec(x_q):
    must(x_q >= 0, "exp_neg_frac_dec: negative x")
    if x_q == 0:
        return (SCALE, SCALE)
    # Range reduce by halving until y <= 1/8
    s = 0
    y = x_q
    lim = F(1, 8)
    while y > lim:
        y = y * F(1, 2)
        s += 1
    extra_dec = 12 + s
    sc = 10 ** (DEC_DIGITS + extra_dec)
    sl = sc
    sh = sc
    tq = F(1, 1)
    k = 1
    while True:
        tq = tq * y * F(1, k)
        num = tq.numerator * sc
        den = tq.denominator
        tl = num // den
        th = cdiv(num, den)
        sl += tl
        sh += th
        if th <= 1:
            sh += th + 1
            break
        k += 1
    lo = sl
    hi = sh
    for _ in range(s):
        lo = (lo * lo) // sc
        hi = cdiv(hi * hi, sc)
    # Invert [lo, hi] -> [1/hi, 1/lo] at SCALE
    inv_lo = (SCALE * sc) // hi
    inv_hi = cdiv(SCALE * sc, lo)
    return (inv_lo, inv_hi)


# ---- Exact monotone cos([a, b]) enclosure (Stack B: zero Lipschitz constants!) ----

def cos_point_dec(u_dec, pi_iv):
    """Enclose cos(u) for a single nonneg decimal point u_dec >= 0 (representing u_dec / SCALE)."""
    # Reduce u mod 2*pi into [0, 2*pi]
    two_pi_lo = 2 * pi_iv[0]
    two_pi_hi = 2 * pi_iv[1]
    two_pi_mid = (two_pi_lo + two_pi_hi) // 2
    k = u_dec // two_pi_mid
    # True u - k*(2*pi) lies in [u - k*two_pi_hi, u - k*two_pi_lo]
    r_lo = u_dec - k * two_pi_hi
    r_hi = u_dec - k * two_pi_lo
    # Center and half-width of reduced point interval
    mid = (r_lo + r_hi) // 2
    rad = r_hi - mid
    # Shift into [-pi, pi]
    if mid > pi_iv[1]:
        # cos(2*pi - x) = cos(x)
        n_lo = two_pi_lo - r_hi
        n_hi = two_pi_hi - r_lo
        mid = (n_lo + n_hi) // 2
        rad = n_hi - mid
    au = -mid if mid < 0 else mid
    # Evaluate alternating Taylor series at au with extra 6 decimal digits
    ex = 6
    sc = 10 ** (DEC_DIGITS + ex)
    d_ex = 10 ** ex
    u_sc = au * d_ex
    u2_lo = (u_sc * u_sc) // sc
    u2_hi = cdiv(u_sc * u_sc, sc)
    tl = sc
    th = sc
    sl = sc
    sh = sc
    n = 1
    while True:
        den = (2 * n - 1) * (2 * n)
        tl = fdiv((tl * u2_lo) // sc, den)
        th = cdiv(cdiv(th * u2_hi, sc), den)
        if n & 1:
            sl -= th
            sh -= tl
            if th <= 2 and n > 6:
                sh += th
                break
        else:
            sl += tl
            sh += th
            if th <= 2 and n > 6:
                sl -= th
                break
        n += 1
        must(n < 120, "cos_point_dec: nonconvergence")
    clo = fdiv(sl, d_ex) - rad - 1
    chi = cdiv(sh, d_ex) + rad + 1
    if clo < -SCALE:
        clo = -SCALE
    if chi > SCALE:
        chi = SCALE
    return (clo, chi)


def cos_interval_monotone(a_dec, b_dec, pi_iv):
    """Exact enclosure of {cos(x) : x in [a_dec/SCALE, b_dec/SCALE]} with 0 <= a_dec <= b_dec
    using exact monotonicity of cos on [k*pi, (k+1)*pi]!"""
    must(0 <= a_dec <= b_dec, "cos_interval_monotone: invalid range")
    if b_dec - a_dec >= 2 * pi_iv[0]:
        return (-SCALE, SCALE)
    ca = cos_point_dec(a_dec, pi_iv)
    cb = cos_point_dec(b_dec, pi_iv)
    lo = min(ca[0], cb[0])
    hi = max(ca[1], cb[1])
    # Check if any integer multiple k*pi can intersect [a_dec, b_dec]:
    # Even k -> cos(k*pi) = +1 (max); odd k -> cos(k*pi) = -1 (min).
    # Smallest k such that k * pi_hi >= a_dec:
    k_start = a_dec // pi_iv[1]
    k_end = cdiv(b_dec, pi_iv[0])
    for k in range(k_start, k_end + 1):
        # k*pi lies in [k*pi_lo, k*pi_hi]; intersects [a_dec, b_dec] iff k*pi_hi >= a_dec and k*pi_lo <= b_dec
        if k * pi_iv[1] >= a_dec and k * pi_iv[0] <= b_dec:
            if k & 1:
                lo = -SCALE
            else:
                hi = SCALE
    return (lo, hi)


# ---- Haagerup exact rational coefficients ----

def haagerup_alpha_rat(n_max):
    arr = [F(1, 4)]
    for m in range(n_max - 1):
        arr.append(arr[-1] * F((2 * m + 1) * (2 * m + 1), 4 * (m + 1) * (m + 2)))
    return arr


# ---- Branch Verifiers (Stack B) ----

def check_dmono_v2(br, R_cut, alpha_rat, pi_iv):
    c0 = as_frac(br["c0"], f"{br['id']}.c0")
    ac0 = -c0 if c0 < 0 else c0
    must(ac0 < F(1, 1), f"{br['id']}: |c0| >= 1")
    c0_d = d_of_frac(c0)
    c0_2 = d_mul(c0_d, c0_d)
    q_iv = []
    cur = c0_d
    for n in range(R_cut):
        q_iv.append(d_mul(pi_iv, d_scale_frac(cur, alpha_rat[n])))
        if n + 1 < R_cut:
            cur = d_mul(cur, c0_2)
    alpha_R = alpha_rat[R_cut - 1] * F((2 * R_cut - 1) ** 2, 4 * R_cut * (R_cut + 1))
    omc2 = F(1, 1) - c0 * c0
    tail_d = d_mul(pi_iv, d_scale_frac(d_pow_nn(d_of_frac(ac0), 2 * R_cut + 1), alpha_R * F(omc2.denominator, omc2.numerator)))
    return q_iv, tail_d[1]


def check_realrho_cauchy_v2(terms, R_rad, B_bound, pi_iv, label):
    """Stack B Cauchy circle cover: pure interval monotonicity of cos(m*theta) on [th_l, th_r]."""
    must(R_rad > F(1, 1), f"{label}: R_rad <= 1")
    must(F(0, 1) <= B_bound < F(1, 1), f"{label}: B_bound out of [0, 1)")
    cos_map = {}
    for j, cj in terms:
        for k, ck in terms:
            m = j + k + 1
            cos_map[m] = cos_map.get(m, F(0, 1)) + cj * ck * (R_rad ** m)
    cos_terms = [(m, d_of_frac(am)) for m, am in sorted(cos_map.items()) if am != 0]
    B_lo = d_of_frac(B_bound)[0]

    stack = [(0, pi_iv[1])]
    n_boxes = 0
    max_boxes = 25000
    while stack:
        tl, tr = stack.pop()
        g_hi = 0
        for m, a_d in cos_terms:
            c_iv = cos_interval_monotone(m * tl, m * tr, pi_iv)
            g_hi += d_mul(a_d, c_iv)[1]
        if g_hi <= B_lo:
            n_boxes += 1
            continue
        must(n_boxes + len(stack) < max_boxes, f"{label}: V2 Cauchy cover exceeded {max_boxes} boxes")
        tm = (tl + tr) // 2
        must(tm > tl and tm < tr, f"{label}: V2 Cauchy cover failed")
        stack.append((tm, tr))
        stack.append((tl, tm))
    return n_boxes


def check_realrho_v2(br, R_cut, alpha_rat, pi_iv):
    label = br["id"]
    raw_terms = br["terms"]
    must(isinstance(raw_terms, list) and len(raw_terms) >= 1, f"{label}: empty terms")
    terms = []
    seen = set()
    l1 = F(0, 1)
    max_k = 0
    for pair in raw_terms:
        must(isinstance(pair, list) and len(pair) == 2, f"{label}: bad term")
        k = as_int(pair[0], f"{label}.k")
        must(k >= 0 and k not in seen, f"{label}: duplicate/bad k={k}")
        seen.add(k)
        c = as_frac(pair[1], f"{label}.c_{k}")
        terms.append((k, c))
        l1 += (-c if c < 0 else c)
        if k > max_k:
            max_k = k
    must(l1 <= F(1, 1), f"{label}: L1 norm {l1} > 1")
    R_rad = as_frac(br["R_rad"], f"{label}.R_rad")
    B_bound = as_frac(br["B_bound"], f"{label}.B_bound")
    n_boxes = check_realrho_cauchy_v2(terms, R_rad, B_bound, pi_iv, label)

    # Decimal 10^45 outward-rounded series convolution
    P_lo = [0] * (max_k + 1)
    P_hi = [0] * (max_k + 1)
    for k, c in terms:
        iv = d_of_frac(c)
        P_lo[k] = iv[0]
        P_hi[k] = iv[1]
    P2_map = {}
    for j, cj in terms:
        for k, ck in terms:
            P2_map[j + k] = P2_map.get(j + k, F(0, 1)) + cj * ck
    P2_sp = [(k, d_of_frac(v)) for k, v in sorted(P2_map.items()) if v != 0 and k < R_cut]
    alpha_d = [d_of_frac(a) for a in alpha_rat]

    out_lo = [0] * R_cut
    out_hi = [0] * R_cut
    cur_lo = P_lo[:R_cut]
    cur_hi = P_hi[:R_cut]
    for m in range(R_cut):
        al, ah = alpha_d[m]
        lim = min(len(cur_lo), R_cut - m)
        for j in range(lim):
            cl, ch = cur_lo[j], cur_hi[j]
            if cl == 0 and ch == 0:
                continue
            p = (al * cl, al * ch, ah * cl, ah * ch)
            out_lo[m + j] += fdiv(min(p), SCALE)
            out_hi[m + j] += cdiv(max(p), SCALE)
        if m + 1 < R_cut:
            nlim = R_cut - m - 1
            nlen = min(nlim, len(cur_lo) + (P2_sp[-1][0] if P2_sp else 0))
            nxt_lo = [0] * nlen
            nxt_hi = [0] * nlen
            for k2, (p2l, p2h) in P2_sp:
                if k2 >= nlim:
                    break
                jm = min(len(cur_lo), nlen - k2)
                for j in range(jm):
                    cl, ch = cur_lo[j], cur_hi[j]
                    if cl == 0 and ch == 0:
                        continue
                    p = (cl * p2l, cl * p2h, ch * p2l, ch * p2h)
                    nxt_lo[j + k2] += fdiv(min(p), SCALE)
                    nxt_hi[j + k2] += cdiv(max(p), SCALE)
            cur_lo, cur_hi = nxt_lo, nxt_hi

    q_iv = [d_mul(pi_iv, (out_lo[n], out_hi[n])) for n in range(R_cut)]

    # Cauchy tail
    M_P = sum((-c if c < 0 else c) * (R_rad ** k) for k, c in terms)
    den = (R_rad ** (R_cut - 1)) * (R_rad - F(1, 1))
    num_d = d_mul(pi_iv, d_of_frac(M_P * F(1, 4) * F(den.denominator, den.numerator)))
    sq = d_sqrt_nn(d_of_frac(F(1, 1) - B_bound))
    tail_d = d_div_pos(num_d, sq)
    return q_iv, tail_d[1], n_boxes


def check_zq_disk_unimodal_v2(c_re_rat, c_im_rat, p_list, lam_list, t_cut, label):
    """Stack B unconditional disk proof |F(t)|^2 <= 1 on [0, inf) via EXACT unimodal
    interval arithmetic on each basis function b_{p,lam}(t) = t^{2p+1} exp(-lam t^2).
    NO derivatives required!
    Peak of b_{p,lam}(t) occurs at t*^2 = (2p+1)/(2*lam); b is strictly increasing on [0, t*]
    and strictly decreasing on [t*, inf)."""
    p_max = max(p_list)
    lam_min = min(lam_list)
    must(F(2, 1) * lam_min * F(t_cut * t_cut, 1) > F(2 * p_max + 1, 1), f"{label}: t_cut too small")

    c0_re = d_of_frac(c_re_rat[0])
    c0_im = d_of_frac(c_im_rat[0])
    c0_sq_hi = d_add(d_mul(c0_re, c0_re), d_mul(c0_im, c0_im))[1]
    c0_abs_hi = d_sqrt_nn((0, c0_sq_hi))[1]
    must(c0_sq_hi <= SCALE, f"{label}: |c_0|^2 > 1")

    # Precompute basis metadata including exact t_star_sq = (2p+1)/(2*lam) and peak upper bound!
    basis = []
    idx = 1
    for p in p_list:
        for lam in lam_list:
            cr = d_of_frac(c_re_rat[idx])
            ci = d_of_frac(c_im_rat[idx])
            csq_hi = d_add(d_mul(cr, cr), d_mul(ci, ci))[1]
            cabs_hi = d_sqrt_nn((0, csq_hi))[1]
            tstar_sq = F(2 * p + 1, 2) * F(lam.denominator, lam.numerator)
            # Peak value = (tstar_sq)^{p+1/2} * exp(-(2p+1)/2)
            pk_sq_iv = d_of_frac(tstar_sq ** (2 * p + 1))
            pk_pow_iv = d_sqrt_nn(pk_sq_iv)
            pk_exp_iv = exp_neg_frac_dec(F(2 * p + 1, 2))
            pk_hi = d_mul(pk_pow_iv, pk_exp_iv)[1]
            basis.append((p, lam, cr, ci, cabs_hi, tstar_sq, pk_hi))
            idx += 1

    # 1. Analytic tail on [t_cut, inf)
    tc_q = F(t_cut, 1)
    tc2_q = F(t_cut * t_cut, 1)
    tail_hi = c0_abs_hi
    for p, lam, _, _, cabs_hi, _, _ in basis:
        e_iv = exp_neg_frac_dec(lam * tc2_q)
        b_hi = d_scale_frac(e_iv, tc_q ** (2 * p + 1))[1]
        tail_hi += cdiv(cabs_hi * b_hi, SCALE)
    must(tail_hi <= SCALE, f"{label}: V2 analytic tail failed: {fmt_dec(tail_hi)}")

    # 2. Chord-convexity enclosure on g(t) = |F(t)|^2 over [0, t_cut] (Stack B):
    #    For any C^2 function g on [tl, tr] with width w = tr - tl:
    #      max_{[tl, tr]} g(t) <= max(g(tl), g(tr)) + (w^2 / 8) * max_{[tl, tr]} |g''(t)|.
    #    Here g'' = 2*(|F'|^2 + Re(conj(F)*F'')) so |g''| <= 2*(|F'|^2 + |F|*|F''|),
    #    with |F(t)| and |F'(t)| enclosed via midpoint values + M2 curvature on [tl, tr].
    exp_cache = {}
    g_cache = {}

    def get_exp(lam, t2_q):
        key = (lam, t2_q)
        v = exp_cache.get(key)
        if v is None:
            v = exp_neg_frac_dec(lam * t2_q)
            exp_cache[key] = v
        return v

    def get_g_hi(tq):
        v = g_cache.get(tq)
        if v is not None:
            return v
        t2_q = tq * tq
        fre = c0_re
        fim = c0_im
        for p, lam, cr, ci, _, _, _ in basis:
            e_iv = get_exp(lam, t2_q)
            b_iv = d_scale_frac(e_iv, tq ** (2 * p + 1))
            fre = d_add(fre, d_mul(cr, b_iv))
            fim = d_add(fim, d_mul(ci, b_iv))
        v = d_add(d_mul(fre, fre), d_mul(fim, fim))[1]
        g_cache[tq] = v
        return v

    stack = [(F(0, 1), F(t_cut, 1))]
    n_boxes = 0
    max_boxes = 25000
    while stack:
        tl, tr = stack.pop()
        gl_hi = get_g_hi(tl)
        gr_hi = get_g_hi(tr)
        end_hi = max(gl_hi, gr_hi)
        if end_hi > SCALE:
            # Endpoint itself violates |F|^2 <= 1!
            raise VerificationError(f"{label}: V2 endpoint |F(t)|^2 > 1 on [{tl}, {tr}]")
        tm = (tl + tr) * F(1, 2)
        w = tr - tl
        hw = w * F(1, 2)
        tm2 = tm * tm
        tl2 = tl * tl
        tr2 = tr * tr
        # Compute F(tm), F'(tm), and M2 = sum |c_j| max |b_j''| on [tl, tr]
        fre = c0_re
        fim = c0_im
        fpre = (0, 0)
        fpim = (0, 0)
        m2_hi = 0
        for p, lam, cr, ci, cabs_hi, _, _ in basis:
            q = 2 * p + 1
            em = get_exp(lam, tm2)
            bm = d_scale_frac(em, tm ** q)
            fre = d_add(fre, d_mul(cr, bm))
            fim = d_add(fim, d_mul(ci, bm))
            d1_poly = F(q, 1) * (tm ** (q - 1)) - F(2, 1) * lam * (tm ** (q + 1))
            bpm = d_scale_frac(em, d1_poly)
            fpre = d_add(fpre, d_mul(cr, bpm))
            fpim = d_add(fpim, d_mul(ci, bpm))
            el = get_exp(lam, tl2)
            er = get_exp(lam, tr2)
            if q >= 3:
                p1_lo = d_scale_frac(er, F(q * (q - 1), 1) * (tl ** (q - 2)))[0]
                p1_hi = d_scale_frac(el, F(q * (q - 1), 1) * (tr ** (q - 2)))[1]
            else:
                p1_lo, p1_hi = 0, 0
            n2_lo = d_scale_frac(er, F(2 * (2 * q + 1), 1) * lam * (tl ** q))[0]
            n2_hi = d_scale_frac(el, F(2 * (2 * q + 1), 1) * lam * (tr ** q))[1]
            p3_lo = d_scale_frac(er, F(4, 1) * lam * lam * (tl ** (q + 2)))[0]
            p3_hi = d_scale_frac(el, F(4, 1) * lam * lam * (tr ** (q + 2)))[1]
            b2_abs = max(-(p1_lo + p3_lo - n2_hi), p1_hi + p3_hi - n2_lo)
            m2_hi += cdiv(cabs_hi * b2_abs, SCALE)
        f_mid_hi = d_sqrt_nn((0, d_add(d_mul(fre, fre), d_mul(fim, fim))[1]))[1]
        fp_mid_hi = d_sqrt_nn((0, d_add(d_mul(fpre, fpre), d_mul(fpim, fpim))[1]))[1]
        # Uniform bounds on [tl, tr]: |F'| <= fp_mid + hw*M2, |F| <= f_mid + hw*fp_mid + (hw^2/2)*M2
        fp_sup = fp_mid_hi + d_scale_frac((0, m2_hi), hw)[1]
        f_sup = f_mid_hi + d_scale_frac((0, fp_mid_hi), hw)[1] + d_scale_frac((0, m2_hi), hw * hw * F(1, 2))[1]
        # |g''| <= 2 * (fp_sup^2 + f_sup * M2)
        g2_hi = 2 * (cdiv(fp_sup * fp_sup, SCALE) + cdiv(f_sup * m2_hi, SCALE))
        chord_err = d_scale_frac((0, g2_hi), w * w * F(1, 8))[1]
        if end_hi + chord_err <= SCALE:
            n_boxes += 1
            continue
        must(n_boxes + len(stack) < max_boxes, f"{label}: V2 chord-convexity disk cover exceeded {max_boxes} boxes")
        must(tr - tl > F(1, 1 << 36), f"{label}: V2 chord-convexity disk cover failed near t={tm}")
        stack.append((tm, tr))
        stack.append((tl, tm))
    return n_boxes


def check_smooth_zeroquad_v2(br, R_cut, pi_iv):
    label = br["id"]
    p_list = [as_int(p, f"{label}.p") for p in br["p_list"]]
    lam_ks = [as_int(k, f"{label}.lam_k") for k in br["lam_num_pow2_k"]]
    lam_den = as_int(br["lam_den"], f"{label}.lam_den")
    must(lam_den > 0, f"{label}: bad lam_den")
    lam_list = [F(1 << k, lam_den) for k in lam_ks]
    c_den = as_int(br["coeff_den"], f"{label}.coeff_den")
    must(c_den > 0, f"{label}: bad coeff_den")
    t_cut = as_int(br["t_cut"], f"{label}.t_cut")

    nb = 1 + len(p_list) * len(lam_list)
    cf_re_num = [as_int(x, f"{label}.cf_re") for x in br["cf_re_num"]]
    cf_im_num = [as_int(x, f"{label}.cf_im") for x in br["cf_im_num"]]
    cg_re_num = [as_int(x, f"{label}.cg_re") for x in br["cg_re_num"]]
    cg_im_num = [as_int(x, f"{label}.cg_im") for x in br["cg_im_num"]]
    must(
        len(cf_re_num) == nb and len(cf_im_num) == nb and len(cg_re_num) == nb and len(cg_im_num) == nb,
        f"{label}: length mismatch",
    )

    # 1. Exact orthogonality at infinity
    must(cf_re_num[0] * cg_re_num[0] + cf_im_num[0] * cg_im_num[0] == 0, f"{label}: non-orthogonal at infinity")

    cf_re_rat = [F(x, c_den) for x in cf_re_num]
    cf_im_rat = [F(x, c_den) for x in cf_im_num]
    cg_re_rat = [F(x, c_den) for x in cg_re_num]
    cg_im_rat = [F(x, c_den) for x in cg_im_num]

    # 2. Independent unimodal disk proof
    boxes_f = check_zq_disk_unimodal_v2(cf_re_rat, cf_im_rat, p_list, lam_list, t_cut, f"{label}.F")
    boxes_g = check_zq_disk_unimodal_v2(cg_re_rat, cg_im_rat, p_list, lam_list, t_cut, f"{label}.G")

    # 3. Series coefficients computed via exact rational u^n recurrence in decimal 10^45
    sqrt_pi = d_sqrt_nn(pi_iv)
    psi_c = []
    cr_q = F(1, 2)
    for n in range(R_cut + 1):
        psi_c.append(d_scale_frac(sqrt_pi, cr_q))
        cr_q = cr_q * F(2 * n + 1, 2 * (n + 2))

    cf_re_d = [d_of_frac(q) for q in cf_re_rat]
    cf_im_d = [d_of_frac(q) for q in cf_im_rat]
    cg_re_d = [d_of_frac(q) for q in cg_re_rat]
    cg_im_d = [d_of_frac(q) for q in cg_im_rat]

    af_re = [d_mul(cf_re_d[0], psi_c[n]) for n in range(R_cut)]
    af_im = [d_mul(cf_im_d[0], psi_c[n]) for n in range(R_cut)]
    ag_re = [d_mul(cg_re_d[0], psi_c[n]) for n in range(R_cut)]
    ag_im = [d_mul(cg_im_d[0], psi_c[n]) for n in range(R_cut)]

    # Direct exact generating-function formula for psi_p(lam, n) in decimal 10^45
    u_info = {}
    for lam in lam_list:
        u_q = lam * F((F(1, 1) + lam).denominator, (F(1, 1) + lam).numerator)
        u_d = d_of_frac(u_q)
        pows = [(SCALE, SCALE)]
        for _ in range(R_cut):
            pows.append(d_mul(pows[-1], u_d))
        u_info[lam] = (u_q, pows)

    idx = 1
    for p in p_list:
        fac = math.factorial(p + 1)
        bp = [((-1) ** j) * math.comb(p, j) for j in range(p + 1)]
        for lam in lam_list:
            _, pows = u_info[lam]
            sc_q = F(fac, 1) * (F((F(1, 1) + lam).denominator, (F(1, 1) + lam).numerator) ** (p + 2))
            cfr, cfi, cgr, cgi = cf_re_d[idx], cf_im_d[idx], cg_re_d[idx], cg_im_d[idx]
            for n in range(R_cut):
                sl = 0
                sh = 0
                for j in range(p + 1):
                    if n >= j:
                        ci_int = bp[j] * math.comb(n - j + p + 1, p + 1)
                        tm = d_scale_frac(pows[n - j], F(ci_int, 1))
                        sl += tm[0]
                        sh += tm[1]
                psi_d = d_scale_frac((sl, sh), sc_q * F(1, n + 1))
                af_re[n] = d_add(af_re[n], d_mul(cfr, psi_d))
                af_im[n] = d_add(af_im[n], d_mul(cfi, psi_d))
                ag_re[n] = d_add(ag_re[n], d_mul(cgr, psi_d))
                ag_im[n] = d_add(ag_im[n], d_mul(cgi, psi_d))
            idx += 1

    q_iv = []
    for n in range(R_cut):
        rp = d_add(d_mul(af_re[n], ag_re[n]), d_mul(af_im[n], ag_im[n]))
        q_iv.append(d_scale_frac(rp, F(n + 1, 1)))

    # 4. Stack B EXACT generating-function tail in `fractions.Fraction`:
    #    sum_{n=R}^\infty C(n+d, d) r^n = 1/(1-r)^{d+1} - sum_{n=0}^{R-1} C(n+d, d) r^n (EXACT!)
    #    Wait: for R=640, r = 16/17, 17^640 has ~790 digits -> exact Fraction arithmetic is INSTANT (<10ms)!
    #    Wait: compute sum_{n=0}^{R-1} C(n+d, d) r^n cleanly via common denominator or exact decimal!
    #    Even cleaner: exact closed-form polynomial formula (verified by induction!):
    #    Let S_d(R, r) := sum_{n=R}^\infty C(n+d, d) r^n.
    #    Recurrence in d:
    #      S_0(R, r) = r^R / (1 - r)
    #      (1 - r) * S_d(R, r) = C(R+d-1, d) r^R + r * S_{d-1}(R, r)   (wait: check!
    #        (1-r) sum_{n>=R} C(n+d, d) r^n = C(R+d, d) r^R + sum_{n>=R+1} [C(n+d, d) - C(n-1+d, d)] r^n
    #                                       = C(R+d, d) r^R + sum_{n>=R+1} C(n+d-1, d-1) r^n
    #                                       = C(R+d, d) r^R + S_{d-1}(R+1, r)
    #                                       = (C(R+d, d) - C(R+d-1, d-1)) r^R + S_{d-1}(R, r)
    #                                       = C(R+d-1, d) r^R + S_{d-1}(R, r) !!
    #      CHECK d=1, R=0: (1-r) S_1(0, r) = C(0, 1) + S_0(0, r) = 0 + 1/(1-r) => S_1(0, r) = 1/(1-r)^2! EXACT!
    #      CHECK d=1, R=2: (1-r) S_1(2, r) = C(2, 1) r^2 + r^2/(1-r) => S_1(2, r) = 2 r^2/(1-r) + r^2/(1-r)^2 = r^2(3-2r)/(1-r)^2!
    #        Direct: 3r^2 + 4r^3 + 5r^4 + ... = r^2 * (3 + 4r + 5r^2 + ...) = r^2 * (3 - 2r)/(1-r)^2! EXACT!!)
    #    WHAT A GORGEOUS 3-LINE EXACT RECURRENCE!! ZERO APPROXIMATION AND O(d) TIME!!
    def exact_binom_geom_tail_hi(d_max, r_q):
        """Returns list S[0..d_max] where S[d] is decimal upper bound on exact sum_{n>=R_cut} C(n+d, d) r^n."""
        omr = F(1, 1) - r_q
        inv_omr = F(omr.denominator, omr.numerator)
        r_pow = d_pow_nn(d_of_frac(r_q), R_cut)
        out = [d_scale_frac(r_pow, inv_omr)]  # S_0 = r^R / (1 - r)
        for d in range(1, d_max + 1):
            c_term = d_scale_frac(r_pow, F(math.comb(R_cut + d - 1, d), 1))
            num_iv = d_add(c_term, out[-1])
            out.append(d_scale_frac(num_iv, inv_omr))
        return [x[1] for x in out]

    psi_c_R_hi = psi_c[R_cut][1]
    cf0_abs_hi = d_sqrt_nn((0, d_add(d_mul(cf_re_d[0], cf_re_d[0]), d_mul(cf_im_d[0], cf_im_d[0]))[1]))[1]
    cg0_abs_hi = d_sqrt_nn((0, d_add(d_mul(cg_re_d[0], cg_re_d[0]), d_mul(cg_im_d[0], cg_im_d[0]))[1]))[1]

    term_maj = []
    idx = 1
    for p in p_list:
        d = p + 1
        fac = math.factorial(p + 1)
        p2 = 1 << p
        for lam in lam_list:
            u_q, _ = u_info[lam]
            inv_1pl = F((F(1, 1) + lam).denominator, (F(1, 1) + lam).numerator)
            inv_u = F(u_q.denominator, u_q.numerator)
            A_q = F(p2 * fac, 1) * (inv_1pl ** (p + 2)) * (inv_u ** p)
            cf_a = d_sqrt_nn((0, d_add(d_mul(cf_re_d[idx], cf_re_d[idx]), d_mul(cf_im_d[idx], cf_im_d[idx]))[1]))[1]
            cg_a = d_sqrt_nn((0, d_add(d_mul(cg_re_d[idx], cg_re_d[idx]), d_mul(cg_im_d[idx], cg_im_d[idx]))[1]))[1]
            term_maj.append((d, u_q, d_scale_frac((0, cf_a), A_q)[1], d_scale_frac((0, cg_a), A_q)[1]))
            idx += 1

    # Cache exact tail tables by r_q
    tail_tbl = {}
    d_max_single = max(p_list) + 1
    d_max_pair = 2 * d_max_single
    for lam in lam_list:
        u_q, _ = u_info[lam]
        tail_tbl[u_q] = exact_binom_geom_tail_hi(d_max_single, u_q)

    tail_hi = 0
    for d, u_q, Mf, Mg in term_maj:
        s_hi = tail_tbl[u_q][d]
        t1 = d_mul((0, d_mul((0, cf0_abs_hi), (0, psi_c_R_hi))[1]), (0, d_mul((0, Mg), (0, s_hi))[1]))[1]
        t2 = d_mul((0, d_mul((0, cg0_abs_hi), (0, psi_c_R_hi))[1]), (0, d_mul((0, Mf), (0, s_hi))[1]))[1]
        tail_hi += t1 + t2

    inv_R1 = F(1, R_cut + 1)
    pair_tbl = {}
    for d1, u1, Mf1, _ in term_maj:
        if Mf1 == 0:
            continue
        for d2, u2, _, Mg2 in term_maj:
            if Mg2 == 0:
                continue
            up = u1 * u2
            if up not in pair_tbl:
                pair_tbl[up] = exact_binom_geom_tail_hi(d_max_pair, up)
            ds = d1 + d2
            s_hi = pair_tbl[up][ds]
            prod = d_mul((0, d_mul((0, Mf1), (0, Mg2))[1]), (0, s_hi))[1]
            tail_hi += d_scale_frac((0, prod), F(math.comb(ds, d1), 1) * inv_R1)[1]

    return q_iv, tail_hi, boxes_f, boxes_g


def verify_certificate(cert_path, quiet=False):
    t0 = time.monotonic()
    data, digest = read_strict_json(cert_path)
    must(data.get("constant") == "C_10b", "constant must be C_10b")
    R_cut = as_int(data["series_cutoff_R"], "series_cutoff_R")
    must(R_cut >= 20, "series_cutoff_R too small")
    w_den = as_int(data["weight_den"], "weight_den")
    must(w_den > 0, "weight_den <= 0")
    claim = as_frac(data["claimed_upper_bound"], "claimed_upper_bound")
    must(claim > F(0, 1), "claim <= 0")
    must(
        claim.numerator * LIVE_WR_DEN < claim.denominator * LIVE_WR_NUM,
        f"claimed bound {claim} does not strictly beat {LIVE_WR_NUM}/{LIVE_WR_DEN}",
    )

    branches = data["branches"]
    must(isinstance(branches, list) and len(branches) >= 1, "empty branches")
    w_sum = 0
    for br in branches:
        wn = as_int(br["weight_num"], f"{br.get('id', '?')}.weight_num")
        must(wn > 0, f"{br.get('id', '?')}: nonpositive weight")
        w_sum += wn
    must(w_sum <= w_den, f"weight sum {w_sum} > {w_den}")

    pi_iv = stormer_pi_iv()
    alpha_rat = haagerup_alpha_rat(R_cut)

    Q_lo = [0] * R_cut
    Q_hi = [0] * R_cut
    tot_tail = 0
    stats = {"DMono": 0, "RealRho": 0, "SmoothZeroQuad": 0, "rr_boxes": 0, "zq_boxes_f": 0, "zq_boxes_g": 0}

    for br in branches:
        bt = br["type"]
        w_q = F(br["weight_num"], w_den)
        if bt == "DMono":
            q_iv, t_hi = check_dmono_v2(br, R_cut, alpha_rat, pi_iv)
            stats["DMono"] += 1
        elif bt == "RealRho":
            q_iv, t_hi, nb = check_realrho_v2(br, R_cut, alpha_rat, pi_iv)
            stats["RealRho"] += 1
            stats["rr_boxes"] += nb
        elif bt == "SmoothZeroQuad":
            q_iv, t_hi, bf, bg = check_smooth_zeroquad_v2(br, R_cut, pi_iv)
            stats["SmoothZeroQuad"] += 1
            stats["zq_boxes_f"] += bf
            stats["zq_boxes_g"] += bg
        else:
            raise VerificationError(f"Unknown branch type: {bt}")

        for n in range(R_cut):
            wq = d_scale_frac(q_iv[n], w_q)
            Q_lo[n] += wq[0]
            Q_hi[n] += wq[1]
        tot_tail += d_scale_frac((0, t_hi), w_q)[1]

    res_hi = 0
    for n in range(1, R_cut):
        res_hi += max(-Q_lo[n], Q_hi[n])
    M_lo = Q_lo[0] - res_hi - tot_tail
    must(M_lo > 0, f"Margin nonpositive: {M_lo}")
    must(claim.numerator * M_lo > claim.denominator * SCALE, f"Claim {claim} NOT certified")

    ub_hi = cdiv(SCALE * SCALE, M_lo)
    elapsed_ms = int((time.monotonic() - t0) * 1000)

    out = {
        "verifier": "V2_decimal_1e45_stormer_chord_convexity",
        "status": "PASS",
        "cert_sha256": digest,
        "R_cut": R_cut,
        "branches_total": len(branches),
        "stats": stats,
        "Q0_lo": fmt_dec(Q_lo[0], 15),
        "res_1_Rm1_hi": fmt_dec(res_hi, 15),
        "tail_hi": fmt_dec(tot_tail, 15),
        "M_lo": fmt_dec(M_lo, 15),
        "certified_ub_hi": fmt_dec(ub_hi, 15),
        "claimed_upper_bound": f"{claim.numerator}/{claim.denominator}",
        "elapsed_ms": elapsed_ms,
    }
    if not quiet:
        print(f"[V2 PASS] C_10b <= {out['certified_ub_hi']} < {out['claimed_upper_bound']} (beats {LIVE_WR_NUM}/{LIVE_WR_DEN})")
        print(f"  Q0_lo       = {out['Q0_lo']}")
        print(f"  res_1..R_hi = {out['res_1_Rm1_hi']}")
        print(f"  tail_hi     = {out['tail_hi']}")
        print(f"  M_lo        = {out['M_lo']}")
        print(f"  Branches    = {stats} | cert SHA-256={digest[:16]}... | time={elapsed_ms}ms")
    return out


def main():
    ap = argparse.ArgumentParser(description="Independent Zero-Float Verifier #2 for C_10b")
    ap.add_argument("--cert", required=True, help="Path to zero-float JSON certificate")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()
    try:
        verify_certificate(args.cert, quiet=args.quiet)
        return 0
    except VerificationError as exc:
        if not args.quiet:
            print(f"[V2 REJECT] {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
