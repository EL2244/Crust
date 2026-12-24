"""What Rime with earned responses sends at 17 of 25 on a key on small groups, if each party runs the sampled check on all of its rests.

Run: python3 earned_nearer_sets_check.py [--all [form ...] | --time]
Rows are stored in _earned_sets_rows.json (--all searches them again, in about a quarter of an hour on two cores, and --all classes those of one form). --time builds the three programs in C and prints their times. Hours take a round 150 ns for a pair, between the stored times of written code and of plain loops.
The key is the narrower one on ML-DSA-87, at the price that security/margins.md gives, and a row covers 2^44 attempts of each party.
"""
import json
import re
import subprocess
import sys
import tempfile
from math import comb, exp, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.special import ndtr

import _earned_nearer as NR
import _earned_sets_check as SC
import _rime_earned as RE

HERE, checks = Path(__file__).resolve().parent, []
STORE, M0, NS, RESTS = HERE/"_earned_sets_rows.json", {3: 3.599, 4: 3.035, 5: 2.737, 6: 2.568, 9: 2.400}, 150e-9, comb(24, 16)
SHAPES = [(a, *b) for a in (118000, 121000) for b in ((42000, 22000, 55000, 41), (42000, 21000, 55000, 41), (42000, 22000, 65000, 41), (42000, 21000, 65000, 41), (42000, 22000, 55000, 34))]
LOW, QUOTA = ((3.0, .3),), .04
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
def row(m0, n, level, how, sets=0):
    k = dict(m0=m0, wide=320, check="sample", n=int(n), filters=RE.FILTERS[3:4], admit=(.99,), sets=sets, th=1. if how == "classes" else 0. if how[0] in "nl" else .5); key = (((.7, .45), level),)
    def at(s, **more):
        r = NR.price(87, 17, 25, 44, key, 222.1, only=s, tails=SC.plain, **k); sk = sqrt(2*(r["w1"]**2/1792 + (1 - r["w1"])**2*r["rows"]/256)); t = SC.plain
        if how == "classes": t = SC.classes(LOW, sk, 1.)
        if how[0] == "l": t = SC.late(float(how[5:]))
        if how[0] == "s": t = SC.spectral(float(how[9:]), sqrt(r["sd"]**2 - (1 - r["w1"])**2*r["sv"]), tuple(SC.refined(r["w1"], (s[1]/s[2])**2, (s[1]/s[3])**2, s[4], k["filters"][0])))
        return NR.price(87, 17, 25, 44, key, 222.1, only=s, tails=t, **k, **more) if more or t is not SC.plain else r
    r = min((at(s) for s in SHAPES), key=lambda x: x["kB"]); return at(tuple(r[x] for x in ("s1", "sa", "sb", "sr", "m")), fine=r["chi"])
def jobs():
    j = [(M0[h], n, lv, "plain") for h in M0 for n in (1e5, 1e6, 1e7) for lv in (2.0, 16.8)] + [(M0[h], n, lv, "classes") for h in (5, 9) for n in (1e6, 1e7, 3e7) for lv in (2.0, 16.8)]
    j += [(M0[5], n, 2.0, how) for n, how in ((1e6, "no norms"), (3e5, "plain"), (3e6, "plain"), (1e8, "plain"), (1e5, "spectral 1e7"), (1e6, "late .22"), (1e7, "late .22"))]
    return j + [(M0[h], 2e7, lv, "plain", 680) for h in (3, 5) for lv in (2.0, 16.8)] + [(4.45, 1e8, lv, "plain", 3797) for lv in (2.0, 16.8)]
name = lambda j: "|".join(map(str, j))
def one(j): r = row(*j); print(name(j), round(r["kB"], 1), file=sys.stderr, flush=True); return name(j), {k: float("%.6g" % v) if isinstance(v, float) else v for k, v in r.items() if k not in ("tot",)}
def kernel(flags, source, *args, where):
    subprocess.run(["gcc", "-O3", *flags, "-o", where/"a", HERE/source], check=True); return subprocess.run([where/"a", *map(str, args)], cwd=where, capture_output=True, text=True)
if __name__ == "__main__":
    if "--all" in sys.argv:
        got = json.loads(STORE.read_text()) if sys.argv[2:] else {}
        with Pool(2) as p: got.update(p.map(one, [j for j in jobs() if j[3] in sys.argv[2:] or not sys.argv[2:]], 1))
        STORE.write_text(json.dumps(got, indent=0, separators=(",", ":"), default=float).replace(",\n", ",").replace("},", "},\n")); sys.exit(0)
    S = json.loads(STORE.read_text()); at = lambda *j: S[name(j)]; kb = lambda r: "%.0f" % r["kB"]; hours = lambda n: RESTS*n*NS/3600; part = LOW[0][1]*(1 - QUOTA) + QUOTA
    print("kB sent at two bits lost; at ML-DSA-65's level and 1.5 bits over it, for 10^5, 10^6 and 10^7 samples on each rest (%.1f, %.0f and %.0f core-hours at %.0f ns)" % (*map(hours, (1e5, 1e6, 1e7)), NS*1e9))
    for h in M0: print("  factor %.3f (groups of %d):" % (M0[h], h), " | ".join("%s; %s" % (kb(at(M0[h], n, 2.0, "plain")), kb(at(M0[h], n, 16.8, "plain"))) for n in (1e5, 1e6, 1e7)))
    for h in (5, 9): print("  two classes, factor %.3f:" % M0[h], " | ".join("%.0e in the upper class, %.0f hours: %s; %s" % (n, hours(n*part), kb(at(M0[h], n, 2.0, "classes")), kb(at(M0[h], n, 16.8, "classes"))) for n in (1e6, 1e7, 3e7)))
    print("  groups of 5, two bits:", "; ".join("%s %.0e: %s" % (how, n, kb(at(M0[5], n, 2.0, how))) for n, how in ((1e6, "no norms"), (3e5, "plain"), (3e6, "plain"), (1e8, "plain"), (1e5, "spectral 1e7"), (1e6, "late .22"), (1e7, "late .22"))))
    print("  1,000 listed sets, 2e7 samples, %.1f hours, beside the samples:" % (680*2e7*NS/3600), " | ".join("groups of %d: %s; %s" % (h, *[kb(at(M0[h], 2e7, lv, "plain", 680)) for lv in (2.0, 16.8)]) for h in (3, 5)), "| two blocks, 1e8 samples, %.0f hours: %s; %s" % (3797e8*NS/3600, *[kb(at(4.45, 1e8, lv, "plain", 3797)) for lv in (2.0, 16.8)]))
    late = NR.price(87, 17, 25, 44, (((.7, .45), 2.0),), 222.1, m0=M0[5], wide=320, check="none", bits=103, filters=RE.FILTERS[3:4], admit=(.96,), only=(118000, 42000, 22000, 65000, 41), fine=180)
    print("  a late check whose failures are bounded by the mean over keys, at 2^-126 for a level: %.0f at least" % late["kB"])
    print("rows: factor, samples, level, form | sqrt V_1; V_W; V_A; V_B | L, L', L'', m; L_0 | G; k of g | M | K; D | mean nu; nu_Z | chi nu^2, theta, Omega_0 | passes | a; R; log2 Gamma_0/a | bits lost: MLWE; ST | kB sent; received; attempts; rounds")
    worst = [-9, 0, -1e9]
    for j in [(M0[5], 1e6, 2.0, "plain"), (M0[5], 1e7, 2.0, "classes"), (M0[5], 1e7, 16.8, "classes"), (M0[3], 1e7, 2.0, "plain"), (M0[9], 1e7, 2.0, "classes"), (M0[9], 1e7, 16.8, "classes"), (M0[5], 2e7, 2.0, "plain", 680)]:
        r = S[name(j)]; e = SC.exact(r, LOW*(j[3] == "classes")); worst = [max(a, b) for a, b in zip(worst, (e["mlwe"] - r["L"], e["clip"], e["key"]))]
        print("  %s | %.0f; %.0f; %.0f; %.0f | %d, %d, %d, %d; %d | %d; %d of %d | %.3f | %d; %d | %.4f; %.4f | %d, %.1f, %.1f | %.2f | %d; %d; %.1f | %.2f; %.1f | %.0f; %.0f; %.1f; %.1f" % (
            ", ".join(map(str, j)), *[r[x]/sqrt(17) for x in ("s1", "sr", "sa", "sb")], *r["grid"][:3], r["m"], r["grid"][3], r["G"], *r["pick"], exp(r["lm"]), r["K"], r["D"], r["nu"], e["nuz"], r["chi"], r["th"], r["om"], r["pp"], e["a"], e["R"], e["g0"], e["mlwe"], e["st"], r["kB"], r["down"], r["attempts"], r["rounds"]), flush=True)
    check("by the formulas these rows lose at most %.2f bit more than they aim at; clipped mass at most %.1e; terms of the key under 2^%.1f" % tuple(worst), worst[0] < .1 and worst[1] < .5 and worst[2] < -123.9)
    eps = [max(x) for x in zip(*[RE.smooth(S[name(j)]) for j in ((M0[5], 1e6, 2.0, "plain"), (M0[5], 1e7, 16.8, "classes"), (M0[3], 1e7, 2.0, "plain"))])]; check("eps_1 under 2^%.0f and eps_n under 2^%.0f on three shapes" % tuple(eps), eps[0] < -1500 and eps[1] < -60)
    r = at(M0[5], 1e6, 2.0, "plain"); bad = SC.exact(dict(r, n=10**5)); check("control seen to fail: with a tenth of the samples the first row loses %.1f bits" % bad["mlwe"], bad["mlwe"] > 3)
    x = NR.price(87, 17, 25, 44, (((.7, .45), 2.0),), 222.1, m0=M0[5], wide=320, check="none", filters=RE.FILTERS[3:4], admit=(.96,), only=(118000, 42000, 22000, 65000, 41), fine=180)["kB"]; check("control: with no check the search returns row 14 (%.0f kB, printed 511)" % x, abs(x/511 - 1) < .005)
    dl = 17*(r["sb"]**-2 - r["sa"]**-2); d = sqrt(dl*236*1792*1.15/12)/256; a = sqrt(dl*59*287*r["m0"])*.45; up = (2*1.3*a*d + d*d)/r["nu"]**2; top = np.sort(abs(np.random.default_rng(2).normal(size=(4000, 256))))[:, -59:].sum(1)*.45*sqrt(M0[3])/128
    check("the margin for steps of 2^-8 is %.2e, and raises the squared shift by under %.4f of its mean; the 59 largest sizes of a row sum to %.2f of 2^15 in the mean on groups of 3, with the deviation %.3f" % (d, up, top.mean(), top.std()), up < SC.LIFT + .001 and top.mean() + 8*top.std() < 1)
    from _glaze_groups import key_of
    k, rng = key_of(17, 25, 5), np.random.default_rng(0); w = k.weights(17); rs = [{p: float(v) for p, v in k.rest(0, [0, *sorted(1 + rng.choice(24, 16, replace=False))], w).items()} for _ in range(24)]
    q = np.mean([(sum(v*b[p]*float(k.alpha[len(p[0])]) for p, v in a_.items() if p in b)/k.variance(17))**2 for i, a_ in enumerate(rs) for b in rs[:i]]); z = (LOW[0][0] - .1 - 3.5*sqrt(q))/sqrt(1 - q)
    check("squared lengths of two rests of a party have the correlation %.3f in the mean; with a common part 3.5 deviations out a share %.3f lies over the bound, under the quota" % (q, ndtr(-z)), ndtr(-z) < QUOTA)
    with tempfile.TemporaryDirectory() as t:
        t = Path(t); c = RE.fit_pool(87, 1, 4.0, .95)[0][:64]; X = rng.normal(size=(32, 7, 256))*.745; Y = np.rint(256*X).astype(np.int16); s = rng.random((32, 128)).astype(np.float32)*1e-3; I = np.argsort(rng.random((64, 7, 256)), 2)[:, :, :41]
        p = ((c @ RE.RC.COS.T)**2 + (c @ RE.RC.SIN.T)**2).astype(np.float32); body = np.float32(1e-9).tobytes() + b"".join(Y[i].tobytes() + s[i].tobytes() for i in range(32))
        (t/"in.bin").write_bytes(body + b"".join(np.nonzero(u)[0].astype(np.int32).tobytes() + u[u != 0].astype(np.int32).tobytes() + I[i].astype(np.int32).tobytes() + p[i].tobytes() for i, u in enumerate(c)))
        turn = lambda u: np.array([np.concatenate([-u[256 - a:], u[:256 - a]]) for a in range(256)]); want = np.array([(np.take_along_axis(Y.astype(np.int64) @ turn(u), I[i][None], 2)**2).sum((1, 2))*1e-9 + s @ p[i] for i, u in enumerate(c)])
        W = int(kernel(["-mavx2", "-mfma", "-mno-avx512f"], "_earned_sets_check.c", 1, 64, "dump", where=t).stdout); got = np.fromfile(t/"out.bin", np.float32).reshape(64, W)/want[:, :W] - 1
        check("the program in C meets plain sums on 64 samples within 2^-15", abs(got).max() < 2**-15); check("control seen to fail: on the sets of other samples it does not", abs(got[:-1] + 1 - want[1:, :W]/want[:-1, :W]).max() > 1e-3)
        for f, src, a_ in "--time" in sys.argv and ((["-march=native"], "_earned_sets_written.c", (480, 128)), (["-march=native"], "_earned_sets_check.c", (400, 256)), (["-mavx2", "-mfma", "-mno-avx512f"], "_earned_sets_check.c", (800, 256)), (["-march=native"], "_earned_sets_walk.c", ())) or (): print("  " + kernel(f, src, *a_, where=t).stdout.strip())
    timed = (HERE/"_earned_sets_times.txt").read_text(); mid = lambda pattern: np.median([float(x) for x in re.findall(pattern, timed)])
    print("measured (_earned_sets_times.txt): %.0f ns for a pair with written code, %.0f with plain loops, %.0f on AVX2; %.2f ms to write the code of a sample; %.0f s for the sums over subsets" % (mid(r"code: ([\d.]+)"), mid(r"32: ([\d.]+)"), mid(r"16: ([\d.]+)"), mid(r"and (\d+) us")/1e3, mid(r"additions, (\d+) s")))
    print("memory: %.1f GB of rounded rests, %.2f of spectra and %.2f of counts; %.2f GB for one polynomial of the walk, if a sampler draws one at a time; draws for groups of 3, 4, 5: %s minutes at 0.2 ms" % (RESTS*3584e-9, RESTS*512e-9, RESTS*164e-9, 1271626*1024e-9, ", ".join("%.0f" % (key_of(17, 25, h).counts()[2]*.2e-3/60) for h in (3, 4, 5))))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
