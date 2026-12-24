"""What Rime with earned responses sends at 17 of 25 when 17 to 25 parties sign on one key on small groups, on ML-DSA-87's narrower key.

Run: python3 earned_nearer_more_present.py [--all]
Rows are stored in _earned_more_present_rows.json (--all searches them again, in about ten minutes on two cores). Each run reads the stored rows by the formulas of the theorem.
"""
import json
import sys
from fractions import Fraction
from math import ceil, comb, exp, lcm, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import _earned_more_present as MP
import _rime_earned as RE
from _glaze_groups import key_of

STORE, checks, PAIR, P = Path(__file__).resolve().parent/"_earned_more_present_rows.json", [], (.7, .45), 222.1
SIZES, AIM, ORDER, SAMPLES = (17, 18, 19, 20, 21, 23, 25), {"two": 2.0, "level": 16.8}, {"two": (384, 32), "level": (32, 6)}, {17: 1e6, 18: 1e6, 19: 3e6, 20: 1e7, 21: 1e7, 23: 1e8, 25: 1e8}
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
def factor(h, size):
    k = key_of(17, 25, h); w = k.weights(size)
    return ceil(1000*max(sum(c*w[p]**2*Fraction(k.steps(p[0], r), 1024)/Fraction(str(r))**2 for p, c, _ in k.terms(size)[1]) for r in PAIR))/1000
def row(h, size, how, level, form):
    """how: none or sample. form: masked (the lemma, the union by holders, the wider pick) or alone (the costs of the base)."""
    k = dict(check=how, m0=factor(h, size), wide=320, g=9, top=3, **(dict(filters=RE.FILTERS[3:4], admit=(.96,)) if how == "none" else dict(n=int(SAMPLES[size]), filters=RE.FILTERS[1:2], admit=(.987,))))
    L = AIM[level]
    if form == "masked": k.update(cost=MP.masked, split=True, picks=RE.PICKS, orders=[ORDER[level]], bits=133, tails=MP.tails)
    r = MP.price(87, size, 25, 44, ((PAIR, L),), P, **k)
    near = {(r["s1"] + d, *x) for d in (-6000, -3000, 0, 3000) for x in (tuple(r[y] for y in ("sa", "sb", "sr", "m")), (42000, 22000, 65000, 41), (40000, 21000, 65000, 34), (42000, 21000, 65000, 41))}
    return min((x for o in sorted(near) if (x := MP.price(87, size, 25, 44, ((PAIR, L),), P, **dict(k, only=o, fine=r["chi"])))), key=lambda x: x["kB"])
jobs = lambda: [(h, s, how, lv, "masked") for h in (5, 3) for how in ("none", "sample") for lv in AIM for s in SIZES] + [(5, s, how, "two", "alone") for how in ("none", "sample") for s in SIZES]
name = lambda j: "|".join(map(str, j))
def one(j): r = row(*j); print(name(j), round(r["kB"], 1), file=sys.stderr, flush=True); return name(j), {k: float("%.6g" % v) if isinstance(v, float) else v for k, v in r.items() if k not in ("tot", "sv")}
if __name__ == "__main__":
    if "--all" in sys.argv:
        with Pool(2) as p: out = dict(p.map(one, jobs(), 1))
        STORE.write_text(json.dumps(out, indent=0, separators=(",", ":")).replace(",\n", ",").replace("},", "},\n")); sys.exit(0)
    S = json.loads(STORE.read_text()); at = lambda *j: MP.printed(S[name(j)]); kb = lambda x: ("%.0f" if x >= 99.5 else "%.1f") % x
    print("h | size: m_0; 2^24 gamma(2,2), gamma(3,2), gamma(3,3); copies in a rest; log2 of the largest weighted sum; l_t from t_r to 9")
    big = []
    for h in (3, 5):
        k = key_of(17, 25, h); unit = 2**24*lcm(*range(1, 10))*lcm(*k.kappa.values())
        for s in SIZES:
            w, terms = k.weights(s), k.terms(s)[1]; top = log2(sum(c*abs(w[p])*unit*11*sqrt(k.steps(p[0], .7)) for p, c, _ in terms)); ls = [MP.union(25, s, 9, t) for t in range(s - 16, 10)]; big.append((sum(x[1] for x in terms), top, max(ls)))
            print("  %d | %d: %.3f; %s; %d; %.1f; %s" % (h, s, factor(h, s), ", ".join(str(int(x*2**24)) for p, x in w.items() if p[1] > 1), *big[-1][:2], " ".join(map(str, ls))))
    check("the weights of the union sum to 1 at most", all(sum(9*comb(8, t - 1)*comb(16, s - t)*2**-MP.union(25, s, 9, t) for t in range(s - 16, 10)) <= 1 for s in range(17, 26)))
    check("a rest reads at most 892 copies, sums stay under 2^52, l_t is at most 30, and all sizes have 2^%.2f pairs" % log2(9*sum(comb(24, s - 1) for s in range(17, 26))), all(max(x[i] for x in big) <= b for i, b in enumerate((892, 52, 30))) and 9*sum(comb(24, s - 1) for s in range(17, 26)) < 2**23.5)
    print("kB sent; received, at the sizes", *SIZES)
    for j in [(h, how, lv, "masked") for h in (5, 3) for how in ("none", "sample") for lv in AIM] + [(5, how, "two", "alone") for how in ("none", "sample")]:
        print("  h = %d, %s, %s, %s:" % j, " | ".join("%s; %s" % (kb(r["kB"]), kb(r["down"])) for s in SIZES for r in [at(j[0], s, *j[1:])]))
    print("rows: h, check, level, size | sqrt V_1; V_W; V_A; V_B | L, L', L'', m; L_0 | G; k of g | M, rounded up | K; D | n_c | mean nu | chi nu^2, Omega_0 | key passes | attempts, rounds | s of one core: signer; coordinator | log2 eps_1, eps_n")
    worst = [-1e9, -1e9]
    for h, how, lv in ((5, "none", "two"), (5, "sample", "two"), (5, "none", "level"), (3, "none", "two")):
        for s in SIZES:
            r = at(h, s, how, lv, "masked"); e = MP.narrow(r); worst = [max(a, b) for a, b in zip(worst, e)]; share = RE.fit_pool(87, *r["filt"])[1]
            print("  %d, %s, %s, %d | %.0f; %.0f; %.0f; %.0f | %d, %d, %d, %d; %d | %d; %d of %d | %.4f | %d; %d | %.0e | %.4f | %d, %.1f | %.2f | %.1f, %.1f | %.2f; %.1f | %.0f, %.0f" % (
                h, how, lv, s, *[r[x]/sqrt(s) for x in ("s1", "sr", "sa", "sb")], *r["grid"][:3], r["m"], r["grid"][3], r["G"], *r["pick"], exp(r["lm"]), r["K"], r["D"], r["n"], r["nu"], r["chi"], r["om"], r["pp"], r["attempts"], r["rounds"],
                r["attempts"]*1.35*(1.07 + .2*r["draws"] + r["pick"][1]/share*.005)/1e3, r["attempts"]*1.35*.0135, *e), flush=True)
    check("eps_1 lies under 2^%.0f, and eps_n at half of the covariance under 2^%.0f" % tuple(worst), worst[0] < -1500 and worst[1] < -20)
    check("each pick meets both conditions at the printed M", all(MP.fits_pick(at(*j)) for j in jobs()))
    print("samples: %.1e shifts at a party, %.0f core-hours at 150 ns; all seven checks pass with chance %.2f" % ((w := sum(comb(24, s - 1)*SAMPLES[s] for s in SIZES)), w*150e-9/3600, np.prod([at(5, s, "sample", "two", "masked")["pp"] for s in SIZES])))
    print("menus by the formulas: bits lost on MLWE; on SelfTargetMSIS with the flip; log2 of the terms of the key; clipped mass")
    got = {}
    for label, rows, lv in [("h = %d, %s, %s" % (h, how, lv), [at(h, s, how, lv, "masked") for s in SIZES], lv) for h in (5, 3) for how in ("none", "sample") for lv in AIM] + [("h = 5, samples from 19 on, two", [at(5, s, "sample" if s > 18 else "none", "two", "masked") for s in SIZES], "two")]:
        e = got[label] = MP.lost(rows, *ORDER[lv]); print("  %s: %.2f; %.1f; %.1f; %.1e" % (label, e["mlwe"], e["st"], e["key"], e["clip"]), flush=True)
    check("menus with no check lose at most 2.05 or 17 bits, the terms of the key stay under 2^-123.9, and SelfTargetMSIS keeps 15 bits over ML-DSA-65's level", all(e["mlwe"] < (2.05 if "two" in k else 17) for k, e in got.items() if "none" in k) and all(e["key"] < -123.9 and MP.ST[87] - e["st"] > 218.8 and e["clip"] < .5 for e in got.values()))
    print("  one credit for all rows: %.2f and %.2f bits on the first two menus" % tuple(MP.lost([at(5, s, "none", lv, "masked") for s in SIZES], *ORDER[lv], common=True)["mlwe"] for lv in AIM))
    far = [MP.lost([at(5, s, "none", "two", "masked") for s in SIZES], *o, la=la, draw=-68)["mlwe"] for la, o in ((45, (256, 32)), (46, (192, 16)), (48, (64, 6)), (50, (32, 6)))]; print("  the first menu at 2^45, 2^46, 2^48 and 2^50 attempts:", ", ".join("%.1f" % x for x in far))
    r = at(5, 19, "none", "two", "masked"); bad = MP.lost([r], *ORDER["two"], mask=False)["mlwe"]; best = min(MP.lost([r], a, R, mask=False)["mlwe"] for a in (2, 3, 4, 8) for R in (32, 512))      # a large loss is least at a small order
    check("control seen to fail: the row for 19, read with each response seen alone, loses %.0f bits at the order of the menu, and %.0f of its %.0f at the best of 8 orders and splits" % (bad, best, P), bad > P > best > 10)
    x = min(MP.lost([at(5, s, "none", "two", "masked") for s in SIZES], a, R, mask=False)["mlwe"] for a in (2, 3, 4, 8) for R in (32, 512)); print("  the whole menu at the best of these: %.0f bits" % x)
    print("  the row for 17, read the same way: %.1f bits" % MP.lost([at(5, 17, "none", "two", "masked")], *ORDER["two"], mask=False)["mlwe"])
    x = at(5, 17, "none", "two", "alone"); check("control: with the costs of the base the search returns %.0f kB at 17 (511), and the formulas %.2f bits (2.0 before the rounding)" % (x["kB"], RE.exact(x)["mlwe"]), abs(x["kB"]/511 - 1) < .02 and abs(MP.lost([x], x["a"], x["R"], mask=False, split=False)["mlwe"] - RE.exact(x)["mlwe"]) < .05)
    rng = np.random.default_rng(1); nu, lm, t, n = .5, .9, 3, 4_000_000; u, w1, w2 = rng.normal(size=(3, n)); f = lambda z: np.maximum(nu*z/sqrt(1 - MP.Z) + nu*nu/2 - lm, 0); mc = sqrt((f(u/sqrt(t) + w1*sqrt(1 - 1/t))*f(u/sqrt(t) + w2*sqrt(1 - 1/t))).mean())
    check("the integral for n_t meets a sample (%.4f, %.4f)" % (MP.pair(np.array([nu]), lm, t)[0], mc), abs(MP.pair(np.array([nu]), lm, t)[0]/mc - 1) < .01)
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
