#!/usr/bin/env python3
"""
Hostile Negative-Control Mutation Test Suite (12 adversarial cases) for C_10b.
Verifies that BOTH independent zero-float stdlib verifiers (`verify_c10b_v1.py`
and `verify_c10b_v2.py`), executed under `python -B -O -I -S`, accept the genuine
certificate and STRICTLY REJECT all 12 hostile tampered certificates.
"""
import argparse
import copy
import json
import pathlib
import subprocess
import sys
import tempfile


def run_verifier(script_path, cert_path):
    cmd = [sys.executable, "-B", "-O", "-I", "-S", str(script_path), "--cert", str(cert_path), "--quiet"]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=1500)
    return proc.returncode, proc.stderr.strip()


def run_both_parallel(v1, v2, cert_path):
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=2) as ex:
        f1 = ex.submit(run_verifier, v1, cert_path)
        f2 = ex.submit(run_verifier, v2, cert_path)
        return f1.result(), f2.result()


def first_branch_idx(cert, btype):
    for i, b in enumerate(cert["branches"]):
        if b["type"] == btype:
            return i
    raise RuntimeError(f"No branch of type {btype} found")


def main():
    from concurrent.futures import ThreadPoolExecutor

    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", required=True)
    ap.add_argument("--v1", required=True)
    ap.add_argument("--v2", required=True)
    ap.add_argument("--workers", type=int, default=8)
    args = ap.parse_args()

    base_raw = pathlib.Path(args.cert).read_text(encoding="utf-8")
    base = json.loads(base_raw)

    idx_rr = first_branch_idx(base, "RealRho")
    idx_zq = first_branch_idx(base, "SmoothZeroQuad")

    mutations = []

    # 1. JSON float literal injection
    mutations.append(("NC01_json_float_injection", "raw", base_raw.replace('"series_cutoff_R": 640', '"series_cutoff_R": 640.0')))

    # 2. Simplex weight overflow (sum W_b = weight_den + 1)
    m2 = copy.deepcopy(base)
    m2["branches"][0]["weight_num"] += 1
    mutations.append(("NC02_simplex_weight_overflow", "obj", m2))

    # 3. Nonpositive branch weight (weight_num = 0)
    m3 = copy.deepcopy(base)
    m3["branches"][-1]["weight_num"] = 0
    mutations.append(("NC03_zero_branch_weight", "obj", m3))

    # 4. RealRho L1 norm breach (bump c_0 so sum |c_k| > 1)
    m4 = copy.deepcopy(base)
    k0, c0_str = m4["branches"][idx_rr]["terms"][0]
    a, b = map(int, c0_str.split("/"))
    m4["branches"][idx_rr]["terms"][0][1] = f"{a + b}/{b}"
    mutations.append(("NC04_realrho_l1_norm_breach", "obj", m4))

    # 5. RealRho false Cauchy bound B_bound (set B_bound = 1/1000 < true max Re(s P(s)^2))
    m5 = copy.deepcopy(base)
    m5["branches"][idx_rr]["B_bound"] = "1/1000"
    mutations.append(("NC05_realrho_cauchy_B_false", "obj", m5))

    # 6. SmoothZeroQuad orthogonality at infinity broken (Re(cf[0]*conj(cg[0])) != 0)
    m6 = copy.deepcopy(base)
    m6["branches"][idx_zq]["cf_im_num"][0] = 1
    mutations.append(("NC06_zq_orthogonality_broken", "obj", m6))

    # 7. SmoothZeroQuad disk bound breach on F (scale cf by 1005/1000 -> |F| > 1)
    m7 = copy.deepcopy(base)
    m7["branches"][idx_zq]["cf_re_num"] = [int(x * 1005 // 1000) for x in m7["branches"][idx_zq]["cf_re_num"]]
    m7["branches"][idx_zq]["cf_im_num"] = [int(x * 1005 // 1000) for x in m7["branches"][idx_zq]["cf_im_num"]]
    mutations.append(("NC07_zq_disk_bound_breach_F", "obj", m7))

    # 8. SmoothZeroQuad disk bound breach on G (scale cg by 1005/1000 -> |G| > 1)
    m8 = copy.deepcopy(base)
    m8["branches"][idx_zq]["cg_re_num"] = [int(x * 1005 // 1000) for x in m8["branches"][idx_zq]["cg_re_num"]]
    m8["branches"][idx_zq]["cg_im_num"] = [int(x * 1005 // 1000) for x in m8["branches"][idx_zq]["cg_im_num"]]
    mutations.append(("NC08_zq_disk_bound_breach_G", "obj", m8))

    # 9. SmoothZeroQuad t_cut too small (violates strict decay 2*lam_min*t_cut^2 > 2*p_max+1)
    m9 = copy.deepcopy(base)
    m9["branches"][idx_zq]["t_cut"] = 8
    mutations.append(("NC09_zq_tcut_too_small", "obj", m9))

    # 10. Overclaimed upper bound (strictly below certified 1/M_lo)
    m10 = copy.deepcopy(base)
    m10["claimed_upper_bound"] = "14048960/10000000"
    mutations.append(("NC10_overclaimed_bound", "obj", m10))

    # 11. Claim equal to live record (does not strictly beat 7024483/5000000)
    m11 = copy.deepcopy(base)
    m11["claimed_upper_bound"] = "7024483/5000000"
    mutations.append(("NC11_not_beating_live_wr", "obj", m11))

    # 12. Invalid DMono branch |c0| >= 1 (inject hostile DMono with c0 = -1/1)
    m12 = copy.deepcopy(base)
    m12["branches"][0]["weight_num"] -= 1
    m12["branches"].append({"id": "Hostile_DMono", "type": "DMono", "weight_num": 1, "c0": "-1/1"})
    mutations.append(("NC12_dmono_c0_abs_ge_1", "obj", m12))

    passed = 0
    with tempfile.TemporaryDirectory() as td:
        jobs = []
        for name, kind, payload in mutations:
            p = pathlib.Path(td) / f"{name}.json"
            if kind == "raw":
                p.write_text(payload, encoding="utf-8")
            else:
                p.write_text(json.dumps(payload), encoding="utf-8")
            jobs.append((name, p))

        # Run genuine + all 12 hostile mutations concurrently across worker pool
        with ThreadPoolExecutor(max_workers=max(2, args.workers)) as ex:
            gen_f1 = ex.submit(run_verifier, args.v1, args.cert)
            gen_f2 = ex.submit(run_verifier, args.v2, args.cert)
            mut_futs = [
                (name, ex.submit(run_verifier, args.v1, p), ex.submit(run_verifier, args.v2, p))
                for name, p in jobs
            ]
            rc1, err1 = gen_f1.result()
            rc2, err2 = gen_f2.result()
            if rc1 != 0 or rc2 != 0:
                print(f"FATAL: Genuine certificate failed! V1 rc={rc1} ({err1}), V2 rc={rc2} ({err2})")
                return 1
            print("[GENUINE] Both V1 and V2 PASS under `python -B -O -I -S`!", flush=True)

            for name, f1, f2 in mut_futs:
                r1, _ = f1.result()
                r2, _ = f2.result()
                ok = (r1 != 0) and (r2 != 0)
                tag = "REJECTED BY BOTH (PASS)" if ok else f"FAIL (V1 rc={r1}, V2 rc={r2})"
                print(f"  [{name:30s}] {tag}", flush=True)
                if ok:
                    passed += 1

    print(f"\n[NEGATIVE-CONTROLS SUMMARY] {passed}/{len(mutations)} hostile mutations rejected by BOTH V1 and V2!")
    return 0 if passed == len(mutations) else 1


if __name__ == "__main__":
    raise SystemExit(main())
