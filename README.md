# Complex Grothendieck Constant $C_{10b} = K_G^{\mathbb{C}}$ — Exact Zero-Float Upper Bound Certificate (`[Col2026-10b]`)

**Author:** Theo Coleman (BespokeWorks AI Ltd, [`@c1theo`](https://github.com/c1theo))  
**Date:** 25 December 2026  
**Target Constant:** $C_{10b} = K_G^{\mathbb{C}}$ in [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems/blob/main/constants/10b.md)

## Headline Certified Result

$$C_{10b} = K_G^{\mathbb{C}} \le 1.404896420566400 < \frac{140489643}{100000000} = 1.40489643$$

- **Prior Palomar-verified world record on `teorth/optimizationproblems` `main`:** $7024483/5000000 = 1.4048966$ (`[Du2026-10b-v2]`, unrounded `1.4048965940`).
- **Strict improvement:** **$-1.70 \times 10^{-7}$** headline rational jump (**$-1.794336006 \times 10^{-7}$** below $7024483/5000000$, and **$-1.734 \times 10^{-7}$** below `[Du2026-10b-v2]`'s unrounded `1.4048965940`).

## Self-Contained Mathematical Proof Structure

Unconditional convex mixture of **128** exact rational complex Gaussian rounding kernels over weight denominator $W_{\mathrm{den}} = 10^{14}$ at series cutoff $R = 640$:

1. **127 sparse `RealRho` polynomial-preprocessed `unitSign` kernels** ($K_P(w) = \mathbb{E}[\operatorname{sgn}(Z)\overline{\operatorname{sgn}(W)}]$ with $\mathbb{E}[Z\bar{W}] = P(w) = w\sum_k c_k |w|^{2k}$):
   - Exact rational $\ell_1$-norm bound $\sum_k |c_k| \le 1$ (complex Schur-power lifting).
   - Rigorous infinite tail $\sum_{n \ge R} |q_n| \le \frac{(\pi/4) M_P(R_{\mathrm{rad}})}{\sqrt{1-B}\, R_{\mathrm{rad}}^{R-1}(R_{\mathrm{rad}}-1)}$ via exact cosine interval covers proving $\operatorname{Re}(R_{\mathrm{rad}} e^{i\theta} P(R_{\mathrm{rad}} e^{i\theta})^2) \le B < 1$ on $[0, \pi]$ (Euler integral for ${}_2F_1(\tfrac12,\tfrac12;2;u)$ + Maximum Principle + Cauchy estimate).
2. **1 `41`-term radial `SmoothZeroQuad` Laguerre–Gaussian kernel** ($F(z) = f(|z|) z/|z|$, $G(z) = g(|z|) z/|z|$ with basis $1$ and $t^{2p+1} e^{-\lambda_k t^2}$ for $p \in \{0,1,2,3\}$, $\lambda_k = 2^k/32$, $k=0,\dots,9$, exact dyadic coefficients over $2^{40}$):
   - Exact orthogonality at infinity $\operatorname{Re}(c_f[0]\overline{c_g[0]}) = 0$ identically killing the slow $O(1/n^2)$ `unitSign` tail.
   - Unconditional disk bound $|F(t)|^2, |G(t)|^2 \le 1$ for all $t \in [0, \infty)$ certified via strict monotone analytic tail on $[28, \infty)$ ($2\lambda_{\min}\cdot 28^2 = 49 > 7$) plus exact adaptive interval bisection on $[0, 28]$.
   - Exact closed-form Laguerre–Gaussian series $q_n = (n+1)\operatorname{Re}(\alpha_n(F)\overline{\alpha_n(G)})$ and exact infinite geometric tail.
3. **Haagerup Duality Assembly:**
   - $Q_0^{\mathrm{lo}} = 0.711796252804650$
   - $\sum_{n=1}^{639} |Q_n|^{\mathrm{hi}} = 5.456188 \times 10^{-9}$
   - $\sum_b \frac{W_b}{W_{\mathrm{den}}} T_b^{\mathrm{hi}} = 5.1569 \times 10^{-11}$
   - $M_{\mathrm{lo}} = 0.711796247296892 > 0$, certifying $140489643 \cdot M_{\mathrm{lo}} > 100000000$.

## Certified Files & SHA-256 Digests

| File | Role | SHA-256 |
| ---- | ---- | ------- |
| `cert_c10b_col2026.json` | Zero-float exact rational certificate (`51,992` bytes) | `07ded72d689ffffe91c44c5256349f573851f69c726e1834fb917ccc12c3b1d0` |
| `verify_c10b_v1.py` | Verifier V1: binary dyadic-$2^{112}$, Machin $\pi$, Lipschitz circle cover (`25,223` boxes), 2nd-order midpoint-Taylor disk cover (`1,844` + `1,718` boxes), binomial-geometric majorant tail | `ca7bf317f86dcb1fac4a072f6d44ef90a582c5587da4ef6146c9a4861509129f` |
| `verify_c10b_v2.py` | Verifier V2: decimal-$10^{45}$, Størmer $\pi$, exact monotone-cosine circle cover (`5,909` boxes), chord-convexity $\|F\|^2$ disk cover (`1,856` + `1,732` boxes), exact generating-function tail recurrence | `f460029e61cc4df9656c6e5a9428494728de5101f420db07780c783f5a98b64a` |
| `audit_verifiers_ast.py` | Strict AST audit (`0` floats, `0` `ast.Div` `/`, `0` `ast.Assert`, `0` `eval`, strict `json.loads` guards) | `73f7bb26c2fb2bac0fb5f65b07f83f76d5fa01148555790a37737169cc344cbb` |
| `crosscheck_mpmath_80.py` | 80-digit `mpmath` + direct ${}_2F_1(\frac12,\frac12;2;sP(s)^2)$ analytic identity cross-check (`max err = 1.687e-80`) | `89a52bc1380d89571dbeb45fbbee3968e06ab63c3cac9b3bf7ca0fe2d703d690` |
| `test_negative_controls.py` | 12-case hostile mutation test suite against BOTH V1 and V2 under `python3 -B -O -I -S` (`12/12` rejected by both) | `02c4df7fb4601e632f90adf95f4af8d690d3b338e0b26ca9c92fbd68f04acf7b` |

## Independent Reproduction Commands

```bash
python3 audit_verifiers_ast.py verify_c10b_v1.py verify_c10b_v2.py
python3 -B -O -I -S verify_c10b_v1.py --cert cert_c10b_col2026.json
python3 -B -O -I -S verify_c10b_v2.py --cert cert_c10b_col2026.json
python3 crosscheck_mpmath_80.py --cert cert_c10b_col2026.json
python3 test_negative_controls.py --cert cert_c10b_col2026.json --v1 verify_c10b_v1.py --v2 verify_c10b_v2.py --workers 8
```

## AI Assistance Disclosure

Prepared with AI assistance under Theo Coleman's (BespokeWorks AI Ltd) direction, review, and full independent local replay, building on the `RealRho` + radial `ZeroQuad` complex Gaussian rounding framework of Heilman–Jones–Malavolta (`[HJN26]`), Du (`[Du2026-10b-v2]`), Iqbal (`[Iqb2026x]`), and Tiruviluamala (`[Tir2026-10b-v3]`).
