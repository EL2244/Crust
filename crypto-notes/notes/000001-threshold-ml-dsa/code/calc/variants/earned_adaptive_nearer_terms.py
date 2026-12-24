"""The bound of Corollary A4 in proofs/rime-earned-properties.md with all advantages zero, on the rows of its Table A3, and the conditions on roundings and on eps_1 in the proof of that corollary.

Run: python3 earned_adaptive_nearer_terms.py   (about a minute)
The bound is C(25, 16) times that of Theorem 4 of proofs/rime-earned.md for the released win, which is at least that for the approval win. Its form is Theorem 1 of proofs/rime-capped-any.md,
with Table 1 of proofs/rime-capped-levers.md, eps'_gen of proofs/glaze-keygen.md and the changes of Theorem A2, Lemmas A3 and A4 and Theorems A7 and A8 of proofs/rime-earned-nearer.md.
Counts: Q_h = 2^128, Q_a = 2^44, Q_c = 2^68 Commits of each party, and one run or one deal. Levels, order and loss of a row come from the functions that print Table A3, on the stored rows.
The chance that a deal passes its check is the estimate of these rows, with 0.98 for (E3).
For the roundings, e is their share of the variance in the second part of a rest, the larger of the two shares, as bounds() of earned_nearer_costs.py forms it for the bounds of (E3).
"""
import json
import re
import sys
from math import comb, exp, log, log2
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from mpmath import mp, mpf
from scipy.optimize import brentq, minimize_scalar

import earned_adaptive_nearer as AN
import earned_nearer_costs as NC
import earned_nearer_menus as EM
import earned_nearer_shaped_nonce as SN
import _rime_earned as RE
from _earned_larger_groups import Stored

here, checks = Path(__file__).resolve().parent, []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
load = lambda f: json.loads((here/f).read_text())
two, lg = lambda e: mpf(2)**e, lambda x: float(mp.log(x, 2))
N, T, g, QH, QA, QC, PK = 25, 17, 9, two(128), two(44), two(68), 1 - two(-14)
def bound(x, deal, runs=1, kappa=0, passes=None):
    """x: for each row Z + 1, kappa_0, eps_Z, G, m, K, T_r, the flip in bits, log2 of the rests under (E3) with no check or None; the bits of the Renyi step; a_0; eps_1; chained; the chance that a deal passes."""
    rows, e1 = x["rows"], (1 + two(x["e1"]))/(1 - two(x["e1"])); shaped = any(r["v"] for r in rows); size = T if len(rows) == 1 else N; qc = N*QC; gq = g*QA
    gen = runs*g*(g - 1)*two(-174) + QH*two(-255) + QH**2*two(-511) + N**3*runs**2*two(-256) + N*(runs + 1)*QH*two(-512) + N**2*(runs + 1)**2*two(-512)
    once = (0 if deal else gen) + (g*qc)**2*two(-385) + 5*QH**2*two(-513)
    run = QH*(two(-245 if x["chained"] else -246) + two(-255)) if deal else QH*two(-254) + N**3*two(-256) + N**2*two(-512) + two(-200)
    eA = two(-200) + two(-540)
    good = sum(mpf("1.01")*(r["levels"]*two(-r["bits"] + kappa))**PK + two(-252) + QH*two(-512) + (two(r["e3"])*(two(-153.9) + two(-165)) if r["e3"] else 0) for r in rows)
    one = g*QC*QH*two(-382) + 2*size*gq*QH*two(-512) + gq*two(-256) + size*gq*two(-700) + shaped*max(r["K"] for r in rows)*qc*two(-230)
    G, m = max(r["G"] for r in rows), max(r["m"] for r in rows); old = G*gq*(QH + G*gq)*e1**4*two(4*(7*m - 2048)) + gq*two(-500); e3 = 2*gq*two(-300)
    l1 = (1 + shaped)*two(24)*gq*(e1 - 1); Y = len(rows)*eA + two(max(r["flip"] for r in rows))*mp.exp(l1)*e3
    step = two(x["bits"])*(mp.exp(l1 + two(-14) + two(-89))*(e3 + Y))**(1 - 1/mpf(x["a0"])); core = max(r["eZ"] for r in rows) + old + step
    last = mp.exp(gq*two(-59) + two(-71.5))*core**PK; qg = (1 + two(-100))/mpf(passes or x["passes"]) if deal else runs
    return dict(all=lg(comb(N, T - 1)*(once + qg*(run + len(rows)*eA + good + one + last))), once=lg(once), run=lg(run), good=lg(good), one=lg(one), last=lg(last), step=lg(step), old=lg(old))
far = lambda r, nuz, more=0: 2*g*QA*4*r["pick"][1]*two(r["bits"] + r["lu"] + more)*2*mp.exp(r["om"] - r["chi"]*(mpf(nuz)/r["nu"])**2)      # eps_Z = 2 g Q_a J p_ok g p_Z
flip = lambda r: log2(1 + 1/min(exp(r["lm"]) - 1, r["pick"][0]*(exp(r.get("low", 1)*r["lm"]) - 1) - 1 if r["pick"][0] < r["pick"][1] else 9))
row = lambda r, levels, eZ, e3=None: dict(levels=levels, bits=r["bits"], eZ=eZ, G=r["G"], m=r["m"], K=r["K"], v=r.get("v", 0), flip=flip(r), e3=e3)
def read(j):
    """A line of Table A3: E's form, a row for exactly 17, or a menu."""
    kind, r = j[0], j[1]
    if kind == "base":
        r = dict(r, at=tuple(r["at"])); eps = RE.smooth(r); e = RE.exact(r, eps=(max(eps[0], -1500), max(eps[1], -60))); rows, e1, ok = [row(r, len(RE.tails(*r["at"])[0]), far(r, e["nuz"]))], eps[0], 1
    elif kind == "one":
        e = NC.read(r); lv = NC.setting(r["h"], r["n"], r["sets"], NC.spread(r)).get("tails", RE.tails)(*r["at"]); ok = r["pp"]*(.98 if r["n"] else 1)
        rows, e1 = [row(r, len(lv[0]), far(r, e["nuz"], r["n"] > 0), None if r["n"] else r["lu"])], e["e1"]
    else:
        a, R = j[2]; e = dict(EM.MP.lost(r, a, R), a=a, R=R); c = [EM.MP.parts_of(x, a, R)[1] for x in r]; rows = [row(x, round(y[0]*2.0**x["bits"]), mpf(y[1])) for x, y in zip(r, c)]; e1, ok, r = max(RE.smooth(x)[0] for x in r), 1, r[0]
    a0 = e["a"]*(1 - 1/e["R"]); return dict(rows=rows, bits=e["mlwe"] - r["P"]*(1/a0 + 2**-14), a0=a0, e1=e1, chained=kind != "base", passes=ok, key=e["key"], kB=r["kB"])
def gammas(r):
    """Scales and shapes of the gamma variables whose moments bound H_B at one root, for the roundings, in units of e h_0."""
    w1, rb, rw, mu = r["w1"], (r["sa"]/r["sb"])**2, (r["sa"]/r["sr"])**2, r["m"]/256; wa = (1 - w1)/(7*(1 - mu + mu*rb) + rw); return (w1/7, 7), (wa*rw, 1), (wa*rb, 7)
def shape(s1, sa, sb, sr, m):
    """The share of the first part in the mean shift at the widths (0.7, 0.45), as price() of _earned_nearer.py forms it."""
    a, b = 1792*(.7/s1)**2, (256/sr**2 + 7*((256 - m)/sa**2 + m/sb**2))*.45**2; return dict(w1=a/(a + b), sa=sa, sb=sb, sr=sr, m=m, h=5, pair=(.7, .45))
def chernoff(parts, x): return minimize_scalar(lambda t: -t*x - sum(k*log(1 - t*s) for s, k in parts), bounds=(0, (1 - 1e-9)/max(s for s, _ in parts)), method="bounded", options=dict(xatol=1e-9)).fun/log(2)
def share(r): k = Stored(r["h"], "17"); w = k.weights(17); return float(sum(c*w[p]**2 for p, c, _ in k.terms(17)[1]))*1.5/1024/(k.variance(17)*r["pair"][1]**2)
def whole(r):
    """The peak part by part, if e is read as the share in the mean of H over both parts."""
    p, low = gammas(r), (r["pair"][1]/r["pair"][0])**2; mean = r["w1"]*low + 1 - r["w1"]; return 7 + chernoff([(p[0][0]*low/mean, 7), *[(s/mean, k) for s, k in p[1:]]], 50)
def roundings(r, peak=50, mean=4):
    """log2 of Chernoff's bound: the peak over 128 roots, on one variable of shape 15 at the largest scale and part by part; the mean over the roots, a sum of squares of coefficients."""
    p = gammas(r); return 7 + chernoff([(max(s for s, _ in p), 15)], peak), 7 + chernoff(p, peak), chernoff([(s/128, 128*k) for s, k in p], mean)
if __name__ == "__main__":
    A, F, B, C, M = map(load, ("_earned_adaptive_rows.json", "_earned_adaptive_nearer.json", "_rime_earned_rows.json", "_earned_nearer_rows.json", "_earned_menus_rows.json"))
    menu = lambda S, key, lv, sizes: [EM.MP.printed(S[EM.name(((6, "17"), s, "none", key, lv))]) for s in sizes]
    lines = [("E's form, fives", [("base", A["0.7|0.5|227|0.7|17|25|groups 5"]), ("base", A["0.7|0.5|227|2|17|25|groups 5"]), ("base", B["narrower|level|17|25|groups 5"])])]
    lines += [(t, [("one", F[NC.name((.7, h, n))]), ("one", F[NC.name((2.0, h, n))]), ("one", C[NC.name((45, "level", h, n))])]) for t, h, n in (("no check, sixes", 6, 0), ("no check, nines", 9, 0), ("sixes, 10 core-hours", 6, 1e6), ("nines, 100 core-hours", 9, 1e7))]
    lines += [("a menu on sixes", [("menu", menu(F, "0.5", "room", AN.SIZES), (1024, 32)), ("menu", menu(F, "0.5", "two", AN.SIZES), (384, 32)), ("menu", menu(M, "0.45", "level", EM.SIZES), (32, 6))])]
    with Pool(4) as p: got = p.map(read, [j for _, x in lines for j in x], 1)
    print("1. log2 of the bound after 16 falls, all advantages zero: line, kB sent at 17 | one run; a deal | Q_g of a deal | before the guess: eps_once of a run; eps_run of a run, of a deal; eps_good; eps_1; the term of eps_core; in it eps_2 and the Renyi step")
    out = []
    for (t, _), x in zip([y for y in lines for _ in range(3)], got):
        a, b = bound(x, 0), bound(x, 1); out.append((a["all"], b["all"], x)); print("  %s, %.0f | %.2f; %.2f | %.2f | %.1f; %.1f, %.1f; %.1f; %.1f; %.1f; %.0f, %.0f" % (t, x["kB"], a["all"], b["all"], 1/x["passes"], *[a[k] for k in ("once", "run")], b["run"], *[a[k] for k in ("good", "one", "last", "old", "step")]))
    run, deal = max(o[0] for o in out), max(o[1] for o in out if o[2]["chained"]); worst = max((o for o in out if o[2]["chained"]), key=lambda o: o[1])[2]
    check("in all three columns the bound reaches 2^%.2f for one run, under 2^-102, and 2^%.2f for a deal on chained seeds, under 2^-95" % (run, deal), run < -102 and deal < -95)
    print("   the deal stays under 2^-95 if it passes with chance %.2f or more" % (np.ceil(100*brentq(lambda v: bound(worst, 1, passes=v)["all"] + 95, .1, 1))/100))
    check("control: eps_good and eps_Z meet the terms of the key that the scripts of the table print, within 0.03 bit", all(abs(log2(2**bound(x, 0)["good"] + float(max(r["eZ"] for r in x["rows"]))) - x["key"]) < .03 for x in got))
    e = [float(y) for y in re.search(r"one run 2\^(\S+), a deal 2\^(\S+);", (here/"earned_adaptive_costs.out").read_text()).groups()]
    check("control: E's form lies within 0.5 bit under the figures of earned_adaptive_costs.py (%.1f, %.1f), which takes 2^-125 for eps_Z" % tuple(e), all(0 <= e[i] + .05 - o[i] < .5 for o in out[:3] for i in (0, 1)))
    bad = bound(got[3], 0, runs=4)["all"], bound(got[3], 0, kappa=2)["all"], bound(worst, 1, passes=.4)["all"]
    check("controls seen to fail: four runs give 2^%.1f, kappa_0 = 128 gives 2^%.1f, and a deal that passes with chance 0.4 gives 2^%.1f" % bad, bad[0] > -102 and bad[1] > -102 and bad[2] > -95)
    print("2. the roundings under (E3) with no check, log2 of the chances: row | e | the peak passes 50 e h_0, on one gamma variable of shape 15; part by part | the mean passes 4 e h_0 | the peak, if e is the share over both parts")
    four = [F[NC.name((L, h, 0))] for L in (.7, 2.0) for h in (6, 9)]; more = [("eight rounds, " + k, r) for k, r in C.items() if not r["n"]] + [("%.0f bits" % j[3], shape(j[4], 42000, j[5], 65000, 41)) for j in SN.ROWS[:2]]
    for k, r in [("(0.7, 0.5), h = %d, %.0f kB" % (r["h"], r["kB"]), r) for r in four] + more: print("  %s | %.1e | %.1f; %.1f | %.0f | %.1f" % (k, share(r), *roundings(r), whole(r)))
    both = lambda r, i: np.logaddexp2(roundings(r)[i], roundings(r)[2])
    check("on the four rows at (0.7, 0.5) peak and mean together stay under 2^%d on one variable and 2^%d part by part, where 2^-165 is asked" % tuple(np.ceil(max(both(r, i) for r in four)) for i in (0, 1)), max(both(r, 0) for r in four) < -165)
    check("on the other rows with no check they stay under 2^%d part by part, and e is under 10^-4 on all rows" % np.ceil(max(both(r, 1) for _, r in more)), max(both(r, 1) for _, r in more) < -165 and max(map(share, four + [r for _, r in more])) < 1e-4)
    rng, p = np.random.default_rng(1), gammas(four[0]); x = sum(s*rng.gamma(k, size=2000000) for s, k in p); seen = (x > 6).sum()
    check("control: %d of 2,000,000 draws pass 6, a share of 2^%.1f, under the bound 2^%.1f part by part" % (seen, log2(seen/len(x)), chernoff(p, 6)), seen > 100 and log2(seen/len(x)) < chernoff(p, 6) < log2(seen/len(x)) + 6)
    check("control seen to fail: a peak of 40 e h_0 has only 2^%.0f part by part" % roundings(four[0], 40)[1], roundings(four[0], 40)[1] > -165)
    eight = [x["e1"] for (t, _), x, i in zip([y for y in lines for _ in range(3)], got, range(18)) if i % 3 < 2 and 3 <= i < 15]
    check("3. eps_1 on the %d rows for exactly 17 lies from 2^%.0f to 2^%.0f, under 2^-4600" % (len(eight), min(eight), max(eight)), len(eight) == 8 and max(eight) < -4600)
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
