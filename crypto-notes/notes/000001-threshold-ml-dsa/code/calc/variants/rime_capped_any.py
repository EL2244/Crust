"""What Rime under two counts sends for any T of N, on group estimates or on stock pieces, and what its rivals send at the same cap.

Run: python3 rime_capped_any.py [--all PART]
The rows of the theorem in proofs/rime-capped-any.md are computed each time. The wide tables are stored in _rime_capped_any.json (--all rows, more or rivals
computes one part again, in ten to thirty minutes of one core), and a sample is computed again. A cap is the number of signatures if one signer set makes them all.
Rounds count from the message on, with spare sessions ready for the repeats, or for Glaze spare blocks.
The 7 microseconds for a rest and 18 for a sample are a rule that sets the largest sample of the check, and no timing. The printed hours follow this rule.
"""
import json
import os
import sys
from functools import lru_cache
from math import ceil, comb, exp, hypot, log, log2, log10, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import _capped_joint_glaze as GL
import _rime_capped as RC
from _rime_capped import hints, price, pz

STORE, checks, CAPS = Path(__file__).resolve().parent/"_rime_capped_any.json", [], (16, 18, 19, 20, 21, 22, 24, 26, 28, 30, 33, 36, 40, 44, 0)      # 0 stands for 2^44 attempts
SIZES = {3: ((3, 5), (4, 7), (5, 7), (5, 9), (7, 10), (7, 13), (9, 11), (9, 13), (11, 13)), 2: ((2, 3), (3, 5), (4, 6), (4, 7), (5, 7))}
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
split = lambda T, N, p: sum(comb(T - 1, a)*comb(N - T, T - 1 - a)/(T - a)**p for a in range(T) if 0 <= T - 1 - a <= N - T)
@lru_cache(None)
def sharing(T, N):
    """The variance of a rest and of a piece, and of the noise of a group by its size, in units of the variance that the hidden piece keeps."""
    ty = [(k, 0) for k in range(1, N - T + 1)]; m, p = GL.opt(T, N, ty, lambda p: GL.rest(T, N, T, ty, p), seeds=3); p = np.where(p < 1e-3, 0, p); p /= p.sum()
    return GL.rest(T, N, T, ty, p), 1/p[0], {k: comb(N - T + 1, k)/x for (k, _), x in zip(ty, p[1:]) if x}
def row(rung, T, N, lq, n, lim=8.05, room=1.0, **k):
    """One row. The whole key shifts the released sum, which lowers the rate of the format a little, and the row pays for it, in rounds too. A row that this takes past lim rounds is priced again with less room."""
    g, sets = N - T + 1, comb(N - 1, T - 1); m, piece = (split(T, N, 2), 1) if rung == 2 else sharing(T, N)[:2]
    o = dict(stock=True, L=.7, filt=.972) if rung == 2 else {}
    r = price(T, lq or 44, attempts=not lq, m=m, div=g, resp=3200, n=n, any=dict(N=N, sets=sets, kurt=2 - 1.23*split(T, N, 4)/m**2 if rung == 2 else 2), lim=lim*room, **o, **k)
    w = [7*x*sqrt(comb(N, T - 1)*piece) for x in r["prior"]]; f = r["nb"]/1536
    r["wide"] = (pz(hypot(r["s1"], w[0]))/pz(r["s1"]))**1280*hints(round(hypot(r["sa"], w[1])), round(hypot(r["sb"], w[1])), f, log(65536))/hints(r["sa"], r["sb"], f, log(65536))
    for x in ("kB", "down", "attempts", "rounds"): r[x] /= r["wide"]
    if r["rounds"] > lim: return row(rung, T, N, lq, n, lim, room*r["wide"], **k)
    r["hours"] = r["n"]*(7*sets + 18)/3.6e9/r["ppass"]
    return r
def best(rung, T, N, lq, k):
    """The least of three samples within 4% of the bytes of the largest, which is at most 10^8 and takes a party ten hours of one core or less for one run."""
    top = min(1e8, 10*3.6e9/(7*comb(N - 1, T - 1) + 18)); top = int(top//10**int(log10(top))*10**int(log10(top))); rs = [row(rung, T, N, lq, n, **k) for n in sorted({10**6, min(10**7, top), top})]
    r = next(r for r in rs if r["kB"] <= 1.04*rs[-1]["kB"]); return [float("%.4g" % r[x]) for x in ("kB", "attempts", "rounds", "down", "n", "hours")]
def table(jobs):
    with Pool(os.cpu_count()) as pool: got = iter(pool.starmap(best, [(u, T, N, lq, k) for _, u, T, N, caps, k in jobs for lq in caps], 1))
    return {"%s|%d of %d" % (name, T, N): [next(got) if lq in caps else None for lq in CAPS] for name, u, T, N, caps, k in jobs}
rows = lambda: table([(3, 3, T, N, CAPS, {}) for T, N in SIZES[3]])
more = lambda: table([(2, 2, T, N, (20, 22, 24, 26, 30, 36, 40, 0), {}) for T, N in SIZES[2]] + [(name, 3, T, N, (20, 24, 30), k) for name, k in (("five rounds", dict(lim=5.05, turns=(0, 1))), ("106 places on a coset", dict(coset=106))) for T, N in SIZES[3]])
GZ = {"Glaze": {}, "Glaze, centred": dict(centred=1), "Glaze, shared proofs": dict(proof="shared"), "Glaze, shared proofs, centred": dict(proof="shared", centred=1), "Glaze, proofs by pairs": dict(proof="pairs"), "Glaze on modules, long pools": dict(eng="long"), "Glaze on transfers": dict(eng="ot"),
      "Glaze on transfers, centred": dict(eng="ot", centred=1), "Glaze on transfers, two stages": dict(eng="ot", staged=1)}
RCAPS = (18, 20, 22, 24, 26, 30, 36, 40, 44)
def capped(u, T, N, lq, on, law=None):
    """Rime under a cap. Stock pieces take the law of shifts of their own sharing where it is stored, and a Gaussian law elsewhere."""
    import capped_level as CV
    own = "u%d_%d_%d" % (T, N, T); a = (split(T, N, 2), law or (own if own in CV.KC else "g0.03"), .7, CV.STOCK) if u == 2 else (sharing(T, N)[0], None, .8, CV.NARROW)
    r = CV.rime(T, a[0], N*comb(N - 1, T - 1), a[1], lq, a[2], a[3], N - T + 1, 0, on, on); assert r[8] < .02
    return float("%.4g" % r[0])
def rivals():
    from _rime_capped_rivals import covered, glaze
    out = {"%s|%d of %d" % (f, T, N): [covered(glaze(T, N, lq, **GZ[f])) for lq in RCAPS] for T, N in SIZES[3] if T > 4 for f in GZ}
    for u in SIZES:
        for T, N in SIZES[u]:
            for name, on in (("Rime under a cap", False), ("Rime under a cap, shaped and centred", True)):
                out["%s, rung %d|%d of %d" % (name, u, T, N)] = [capped(u, T, N, lq, on) for lq in RCAPS]
    return out
if __name__ == "__main__":
    S = json.loads(STORE.read_text()) if STORE.exists() else {}
    if "--all" in sys.argv:
        part = sys.argv[-1]; v = {"rows": rows, "more": more, "rivals": rivals}[part](); S = json.loads(STORE.read_text()) if STORE.exists() else {}; S[part] = v
        STORE.write_text("{\n" + ",\n".join('"%s":{\n' % p + ",\n".join(json.dumps(k) + ":" + json.dumps(v, separators=(",", ":")) for k, v in S[p].items()) + "}" for p in S) + "\n}\n"); sys.exit(0)
    import capped_level as CV
    from _rime_capped_parts import level, scores
    from _rime_capped_rivals import glaze
    from rime_capped_costs import smooth
    x = [sharing(*a)[0] for a in ((4, 7), (5, 9), (7, 13), (7, 10))]; check("control: rests have variance %.2f, %.2f, %.2f and %.2f (1.70, 1.85, 2.08 and 1.86 in capped_noise_keys.out)" % tuple(x), all(abs(u - v) < .01 for u, v in zip(x, (1.70, 1.85, 2.08, 1.86))))
    x = price(9, 24)["kB"]; check("control: the model returns %.1f kB for 9 of 9 at 2^24 (37.1)" % x, abs(x - 37.1) < .1)
    x = [CV.rime_row(s, 3, 24, False, False)[0] for s in ("3 of 5", "5 of 9", "7 of 13")]; check("control: Rime under a cap with an undivided count sends %.1f, %.0f and %.0f kB (9.5, 28 and 150)" % tuple(x), all(abs(u/v - 1) < .03 for u, v in zip(x, (9.5, 28, 150))))
    x = glaze(7, 10, 64, bits=(10,), lim=5.6)[0]; check("control: Glaze sends %.0f kB at 7 of 10 with no cap (its note computes 165)" % x, abs(x/165 - 1) < .03)
    R = dict(S["rows"], **S["more"]); at = lambda u, T, N, lq: R["%s|%d of %d" % (u, T, N)][CAPS.index(lq)]; some = ((3, 5, 9, 22), (3, 9, 11, 26), (2, 4, 7, 30))
    check("a sample of three stored rows is computed again", all(abs(row(*k, at(*k)[4])["kB"]/at(*k)[0] - 1) < .01 for k in some))
    check("control seen to fail: at a cap sixteen times higher the sample is missed", all(row(u, T, N, lq + 4, at(u, T, N, lq)[4])["kB"]/at(u, T, N, lq)[0] > 1.05 for u, T, N, lq in some))
    x = max(y[2] for k, v in R.items() if "five" not in k for y in v if y), max(y[2] for k, v in R.items() if "five" in k for y in v if y), row(3, 7, 13, 30, at(3, 7, 13, 30)[4], 8.1, 8.05/8.1)["rounds"]
    check("stored rows take at most %.3f rounds (8.05 allowed), or %.3f (5.05); priced once at 7 of 13 and 2^30, a row takes %.3f (seen to fail)" % x, x[0] <= 8.05 < x[2] and x[1] <= 5.05)
    x = S["rivals"]["Rime under a cap, rung 2|4 of 7"][RCAPS.index(24)], capped(2, 4, 7, 24, False), capped(2, 4, 7, 24, False, "g0.03")
    check("Rime under a cap on stock pieces at 4 of 7 and 2^24: stored %.1f kB, computed again %.1f; on the Gaussian law %.1f (seen to fail)" % x, abs(x[1]/x[0] - 1) < .002 < abs(x[2]/x[0] - 1))
    s, x = S["rivals"]["Glaze|9 of 13"][RCAPS.index(30)], [glaze(9, 13, 30, passes=n) for n in (12, 1)]
    check("Glaze at 9 of 13 and 2^30: stored %.1f kB, computed again %.1f at a level that meets the attempts of the row within %.3f bit; after one pass on the count %.1f, %.1f bits off (seen to fail)" % (s, x[0][0], abs(x[0][4]), x[1][0], abs(x[1][4])), abs(x[0][0]/s - 1) < .002 < abs(x[1][0]/s - 1) and abs(x[0][4]) < .02 < abs(x[1][4]))
    print("\nSharings, rounded up: T of N | pieces, held by a party | rest m_0 | gamma | v_k by size | groups of a party | log2 binom(N, T - 1)")
    up, sums = lambda x, d: ceil(x*10**d)/10**d, []
    for T, N in SIZES[3]:
        m, gam, v = sharing(T, N); gam, v = up(gam, 3), {k: up(x, 2) for k, x in v.items()}; p = np.array([1/gam] + [comb(N - T + 1, k)/x for k, x in v.items()]); m1 = up(GL.rest(T, N, T, [(k, 0) for k in v], p), 3); sums.append(p.sum() <= 1 and m1 < 1.002*m)
        print("%d of %d | %d, %d | %.3f | %.3f | %s | %d | %.1f" % (T, N, comb(N, T - 1), comb(N - 1, T - 1), m1, gam, ", ".join("%d: %.2f" % kv for kv in v.items()), sum(comb(N - 1, k - 1) for k in v), log2(comb(N, T - 1))))
    check("with variances rounded up the precisions sum to at most 1, and m_0 moves by under 0.2%", all(sums))
    print("on stock pieces, m_0:", ", ".join("%d of %d %.2f" % (T, N, split(T, N, 2)) for T, N in SIZES[2]))
    print("\nRows of the theorem, with J = 2^16, J p_ok = 4, eta = 1/4, peak 490, 16 open sessions a party and Z = 30; widths and counts of one party")
    print("T of N, cap | sqrt V_1, V_A, V_B | L, L', L'', m | sigma | upsilon | hat sigma | M, bits of the flip | K, n_s | log2 Q, Q_a | a, R, log2 Gamma_0/a | n_c, l, hours | nu at the mean, chi nu^2, Omega_0, nu_Z | all pass | bits lost | draws, chance to keep | log2 eps_1, eps_n | log2 eps_good + eps_Z, floor | attempts, sessions | kB sent, received | rounds | rate lost to the wide key")
    more, eps, fl = [], [], []
    for u, T, N, lq in [(3, 3, 5, 20), (3, 3, 5, 24), (3, 5, 7, 24), (3, 5, 9, 24), (3, 7, 10, 20), (3, 7, 10, 24), (3, 7, 10, 30), (3, 7, 10, 0), (3, 7, 13, 24), (3, 9, 13, 24), (3, 11, 13, 24), (2, 3, 5, 24), (2, 4, 7, 24)]:
        s = at(u, T, N, lq); r = row(u, T, N, lq, s[4]); more.append((u, T, N, lq, r, s)); G = r["grid"]; g = N - T + 1; e = smooth(T, r); eps.append(e)
        qa = r["Qa"]*(1 if lq else g); key = 31*2.0**(-130*(1 - 2**-14)) + (8*qa*2.0**(131 + r["lu"])*exp(r["om"] - r["chi"]*r["xz"]))**(1 - 2**-14); hid = 4*g + 6*comb(g, 2) + 1 + (sum(comb(g, k) for k in sharing(T, N)[2]) if u == 3 else 0); f = 2.0**24*key + (hid + 1)*2.0**-104; fl.append((key, f))
        print("%s%d of %d, %s2^%d | %.0f, %.0f, %.0f | %d, %d, %d, %d | %.2f, %.3f | %.3f, %.3f | %.2f, %.3f | %.3f, %.1f | %d, %d | %.2f, %.2f | %d, %d, %.2f | %.0e, %d, %.2g | %.4f, %d, %.1f, %.4f | %.2f | %.1f | %.1f, %.2f | %.0f, %.0f | %.1f, %.1f | %.1f, %.1f | %.1f, %.1f | %.1f | %.3f" % (
            "stock, "*(u == 2), T, N, "attempts "*(not lq), lq or 44, *(r[k]/sqrt(T) for k in ("s1", "sa", "sb")), G[0], G[1]//G[0], G[2], r["nb"]//6, *r["prior"], *r["ups"], *r["post"], exp(r["lnM"]), log2(1 + 1/(exp(r["lnM"]) - 1)), r["K"], r["ask"],
            log2(r["Q"]/g), log2(qa/g), r["a"], r["R"], log2(r["g0"]), r["n"], r["lu"], r["hours"], r["nu"], r["chi"], r["om"], r["nu"]*sqrt(r["xz"]), r["ppass"], r["L"], r["draws"], r["held"], *e, log2(key), log2(f), r["attempts"], r["sessions"]/r["wide"], r["kB"], r["down"], r["rounds"], 1 - r["wide"]), flush=True)
    check("these rows are the stored ones", all(abs(r["kB"]/s[0] - 1) < .002 for *_, r, s in more))
    check("at each row eps_1 is under 2^-1500, eps_n under 2^-20, the chance to keep over 0.06, the terms of the check under 2^-123.9 and the floor under 2^-95", all(a < -1500 and b < -20 for a, b in eps) and all(r["held"] >= .06 and r["draws"] <= 16 for *_, r, s in more) and all(k < 2**-123.9 and f < 2**-95 for k, f in fl))
    x = [r["rounds"] + 2*r["sessions"]/r["wide"] for *_, r, s in more]; print("rounds of these rows if the set is named with the message, with Commits made ahead and one session at a time (Open and Refine add two rounds for each): %.1f to %.1f" % (min(x), max(x)))
    print("\nThe same rows: log2 Pi_1, Pi_2 of one party; theta_b m_0 sigma_b^2; deviations of the test of norms; S_0; levels nu_z: count c_z, bound p_z")
    for u, T, N, lq, r, s in more:
        v = [r[k]**2/T for k in ("s1", "sa", "sb")]; m = r["nb"]//6; m0 = split(T, N, 2) if u == 2 else sharing(T, N)[0]; w = [m0*(r["prior"][0]*(1 - r["ups"][0]))**2/v[0], m0*(r["prior"][1]*(1 - r["ups"][1]))**2*(m/v[2] + (256 - m)/v[1])/256]
        print("%s%d of %d, 2^%d%s | %s | %s | %.1f | %d | %s %.4f" % ("stock, "*(u == 2), T, N, lq or 44, " attempts"*(not lq), ", ".join("%.2f" % log2(y/a**2/(N - T + 1)) if y else "none" for y, a in zip(r["ups"], r["post"])), ", ".join("%.4f" % (49*r["chi"]*y/r["nu"]**2*(u == 3)) for y in w),
              r["z"]*(u == 3), level(scores(r["sa"], r["sb"], r["nb"], r["grid"][0])[0], 4/65536), " ".join("%.4f: %d, %.2g;" % (r["nu"]*sqrt(a), b, c) for a, b, c in zip(*r["lv"])), r["nu"]*sqrt(r["xz"])))
    print("\nlog2 of the cap: kB sent (attempts, samples, hours of the check with repeated runs); A is a proof for 2^44 attempts of each party")
    for k, v in R.items(): print(k, "|", " | ".join("%s: %.3g (%.3g, %.0e, %.2g)" % (c or "A", x[0], x[1], x[4], x[5]) for c, x in zip(CAPS, v) if x))
    print("\nrivals, kB sent in eight rounds with spare blocks or sessions committed ahead, at caps 2^%s" % ", ".join(map(str, RCAPS)))
    for k, v in S["rivals"].items(): print(k, "|", " | ".join("%.3g" % x for x in v))
    print("\nthe largest cap of the table up to which the form sends less")
    for k, v in S["rivals"].items():
        u = 2 if "rung 2" in k else 3; mine = [(c, x[0]) for c, x in zip(CAPS, R["%d|%s" % (u, k.split("|")[1])]) if c and x]; last = "never"
        for c, x in mine:
            if x >= exp(np.interp(c, RCAPS, np.log(v))): break
            last = str(c) + "+"*(c == mine[-1][0])
        print(" ", k, last)
    for sized in (0, 1):
        tokens = lambda T, N, c: ({3: 8.8, 4: 9.3, 5: 9.4, 7: 9.7, 9: 10.1, 11: 10.5}[T] - 4)*(CV.clip(c, N - T + 1) if sized else 1) + 4
        print("  Graupel with tokens" + ", sized to the cap"*sized, ", ".join("%d of %d %d" % (T, N, max(c for c, x in zip(CAPS, R["3|%d of %d" % (T, N)]) if c and x[0] < tokens(T, N, c))) for T, N in SIZES[3]))
    for T, N, lo in ((3, 5, 19), (5, 9, 17.6), (7, 10, 17.4), (9, 13, 16.6)):
        x = [(c, r["kB"]) for c in np.arange(lo, lo + .7, .2) for r in [row(3, T, N, c, 10**6)] if not r["lnM"]]; print("no test at %d of %d up to 2^%.1f, at %.2f kB" % (T, N, *x[-1]))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
