"""The smoothed rounding, which has no test: the printed rows, their constants and controls.

Run: python3 smoothed_table.py
"""
import sys
from math import log, sqrt

import numpy as np

import _whiteout_helped as FH
import _rounding_costs as CE
from _smoothed_params import bits, counted, dual_sum, fit, k9, norm_ok, row_theta
from _smoothed_rule import G, Closed, Mixed, Noise, edge_law, phi

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
LAW = edge_law(np.random.default_rng(3))
D3 = ((8, 8, 8), G / 256)
# name, engines, T, makers, hidden, b', all noise beside c t0, dither; for each rung: width of s2, order, g of the rule, L
ROWS = [("2 of 3, pair seeds, lean", ["three"], 2, 3, 1, 6, 9500, None, (16, 256, .56, 243000), (8, 256, .25, 3530000)),
 ("2 of 3, pair seeds", ["three"], 2, 3, 1, 7, 11500, None, (20, 256, .52, 360000), (8, 256, .25, 4190000)),
 ("2 of 3, own pieces", ["three, own"], 2, 3, 2, 7, 11500, None, (24, 256, .42, 560000), (8, 256, .25, 6910000)),
 ("3 of 5", ["3 of 5"], 3, 5, 3, 7, 11500, None, (24, 256, .46, 519000), (8, 256, .25, 6360000)),
 ("4 of 7", ["4 of 7"], 4, 7, 4, 7, 11500, None, (24, 256, .48, 497000), (8, 256, .25, 6100000)),
 ("5 of 9", ["5 of 9"], 5, 9, 5, 7, 11500, None, (24, 256, .50, 481000), (8, 256, .25, 5940000)),
 ("7 of 13", ["7 of 13"], 7, 13, 7, 7, 11500, None, (24, 256, .52, 457000), (8, 256, .25, 5720000)),
 ("9 of 17", ["9 of 17", "17 of 17, f 8"], 9, 17, 9, 8, 11500, None, (24, 256, .50, 482000), (8, 256, .25, 5830000)),
 ("13 of 25", ["13 of 25, seeds"] + ["13 of 25, keys of %d" % g for g in (7, 5, 3, 2)], 13, 25, 13, 8, 11500, None, (24, 256, .52, 468000), (8, 256, .25, 5710000)),
 ("5 of 7, f 2", ["5 of 7, f 2"], 5, 7, 5, 7, 11500, None, (24, 256, .42, 567000), (8, 256, .25, 7160000)),
 ("9 of 13, f 4", ["9 of 13, f 4"], 9, 13, 9, 7, 11500, None, (24, 256, .44, 534000), (8, 256, .25, 6850000)),
 ("17 of 25, f 8", ["17 of 25, f 8, %s, packed 5" % k for k in ("seeds", "keys of 3", "keys of 2")], 17, 25, 17, 8, 11500, None, (24, 256, .42, 554000), (8, 256, .25, 6930000)),
 ("3 of 3", [(k, 3) for k in ("squares", "silent", "ot")], 3, 3, 1, 6, 11500, None, (20, 256, .56, 336000), (8, 256, .25, 4060000)),
 ("17 of 25, f 16, all make pieces", [(k, 17) for k in ("squares", "silent", "ot")], 17, 25, 9, 8, 11500, None, (20, 256, .50, 369000), (8, 256, .25, 4350000)),
 ("17 of 17", [(k, 17) for k in ("squares", "silent", "ot")], 17, 17, 1, 8, 11500, None, (16, 128, .78, 98000), (8, 256, .50, 1130000)),
 ("17 of 17, dithered", [("ot", 17)], 17, 17, 1, 8, 11500, D3, (12, 128, None, 338000), (8, 256, None, 2170000))]
check("control: Whiteout's Frugal budget leaves (28.7, 6.02)", [round((1 / 64**2 + 49 * 270000 / s**2)**-.5, d) for s, d in ((117000, 1), (22000, 2))] == [28.7, 6.02])
check("control: its Narrow and Wide rows stand within half a bit of 182.7", all(abs(bits(*x) - 182.7) < .5 for x in ((7.5, 1.4), (7.25, 1.42))))
check("control: K9 is 1.61 at (25.29, 6)", round(k9(25.29, 6.0), 2) == 1.61)
check("control: the rule with tau = 1 beyond t = 1 costs 2 per side", abs(Closed(8000.0, 256, 1600, 0).cost - 2) < .001)
check("K9 at the least widths of rung 2, (7, 6), is %.3f, under 1.64" % k9(7, 6), k9(7, 6) <= 1.64 < k9(7, 5.9))
check("one row: 2^%.1f at width 3,000 with the test on slots, 2^%.1f without, 2^%.1f at width 10" % (row_theta(3000), row_theta(3000, False), row_theta(10)), row_theta(3000) < -9000 and row_theta(3000, False) > -100 and row_theta(10) > -100)
d = [(dual_sum(*x) + 1) / 2 - 1 for x in ((20000, 1600), (24000, 1600), (29000, 1700))]; check("deferral of one piece is under 2^-1500", max(d) < -1500)
# helped Whiteout at the pass rate of these rows (second width 21,000, where hints fit in 0.89 of the steered attempts, by smoothed_extra.py) and at their loss (1.66 bits of K9; 182.5 bits)
lo, hi = 5.0, 6.0
for _ in range(30): mid = (lo + hi) / 2; lo, hi = (lo, mid) if log(k9(8.6, mid), 2) <= 1.66 else (mid, hi)
FH.ALL["matched, rung 2"] = (32000, 21000, 64, 64, hi, 19, .887, 640, 2); FH.BUD["matched, rung 2"] = FH.budget(FH.ALL["matched, rung 2"])
left = lambda B: ((1 / 64**2 + 49 * B / 120000**2)**-.5, (1 / 64 + 49 * B / 21000**2)**-.5); lo, hi = 1e5, 2e7
for _ in range(16): mid = sqrt(lo * hi); lo, hi = (mid, hi) if FH.bits(*left(mid)) >= 182.5 else (lo, mid)
FH.ALL["matched, rung 3"] = (120000, 21000, 64, 8, None, 20, .872, 640, 3); FH.BUD["matched, rung 3"] = (lo, left(lo))
good, fac, looks, tight, gap = True, {2: [], 3: []}, [], {}, {}
def shorter(L, widths, rung):
    """The share of L that goes if both budgets of Lemma 4 fail with 2^-193 in place of 2^-160. The second width stays, and on rung 3 the first too."""
    (a1, a2), lo, hi = widths(counted(L), 160), L / 2, L
    for _ in range(24):
        mid = (lo + hi) / 2; b1, b2 = widths(counted(mid, 193), 193); lo, hi = (mid, hi) if b2 >= a2 and (b1 >= a1 or rung == 2 and b1 >= 7) else (lo, mid)
    return 100 * (1 - lo / L)
# the indices of n makers, one rounded down, move the cut with a variance of (n - 1) / 12 squared steps (smoothed_toy.py); the rows charge n / 12
for name, engs, T, n, h, b, total, dith, *rungs in ROWS:
    kap = G / 2**b; sn = sqrt(total**2 - n * kap * kap / 12 - 49 * 400 * n - (63 / 4 * kap * kap if dith else 0)); sig = round(sqrt(h / n * sn * sn - 9), -1); out = []
    for rung, (ss, a, g, L) in zip((2, 3), rungs):
        sy = 100000 if rung == 2 and h / n > .2 else 120000
        if dith: N = Noise(sig, *dith); r = Mixed(N, a, 100 * ss, .1, N.off.max(), .6, .7); tab, cost = r.table(24), r.mean * G * N.dev / 2
        else: r = Closed(sig, a, 97 * ss, g); tab, cost = r.table(), r.cost
        ph = phi(LAW, tab, ss / 16); B = counted(L); P = r.budget(B, 160); a1, a2 = (1 / 64**2 + B / (h / n * sy * sy - 9))**-.5, (1 / ss**2 + P)**-.5
        if not dith: looks.append(1536 * r.looks); tight[name, rung] = shorter(L, lambda B, stat: ((1 / 64**2 + B / (h / n * sy * sy - 9))**-.5, (1 / ss**2 + r.budget(B, stat))**-.5), rung)
        spent = P / (49 * L) * G * (N.dev if dith else sig)      # the proved budget for each of the 49 L that L challenges give at a root in the mean; a cut shows 1.8064 (smoothed_extra.py)
        if not dith: gap[name, rung] = spent
        loss = L * log(1 + ph) / a / log(2) + 192 / a; p = fit(total) * norm_ok(sqrt(sy * sy + 49 * 4096 * n))
        kb = [CE.coarse(e, b)["kB"] * ((1.14 if e[0] == "ot" else 1 + 9 / (2 * b + 3)) if dith else 1) / p for e in engs]
        lvl = bits(round(a1, 2), round(a2, 2)) if rung == 3 else k9(a1, a2)
        good &= (a1 >= 7 and a2 >= 6 and lvl <= 1.64 if rung == 2 else lvl >= 183.2) and loss < (.9 if a > 128 else 1.6) and 16.5 * sig + 100 * ss <= G / 2
        good &= dith is not None or h == 1 or (sy / sqrt(n) >= 20000 and sn / sqrt(n) >= 1600)
        f = n - h if n > 3 or h == 2 or T == 3 else 1
        plain, same = (FH.life(f"{k}, rung {rung}", n, f, K=64 if n > T else 1) for k in ("one challenge", "matched"))
        if 2 * h > n: fac[rung].append((L * p / plain, L * p / same, same, FH.sent(f"matched, rung {rung}", n, T)[0] / 1e3))
        out.append(f"rung {rung}: g {g}, L {L:,}, {L * p:,.0f} signatures, kB {'; '.join(f'{x:.1f}' for x in kb)}, pass {p:.3f}, left ({a1:.2f}, {a2:.2f}), {'K9' if rung == 2 else 'core-SVP'} {lvl:.2f}, "
                   f"cost {cost:.2f}, matrix x{P / r.mean / B:.2f}, over Fisher x{spent / 1.8064:.1f}, Phi0 {ph:.1e}, loss {loss:.2f}, helped Whiteout {plain:,.0f}, matched {same:,.0f}")
    print(f"{name} | engines {'; '.join(e if isinstance(e, str) else e[0] for e in engs)} | b' {b}, y' {sn:.0f}, hidden {sig:.0f} | " + " | ".join(out), flush=True)
check("each row meets the conditions of section 4", good)
top = gap.pop(("17 of 17", 2)); span = lambda rungs, d: "%.2f to %.2f" % tuple(f(x / d for (_, u), x in gap.items() if u in rungs) for f in (min, max))
print(f"rows with no dither: the proved budget in units of 1 / (2 gamma_2 sigma) is {span((3,), 1)} on rung 3 and {span((2,), 1)} on rung 2, or {span((2, 3), 1.8064)} times the Fisher information; at 17 of 17 on rung 2 it is {top:.2f}, or {top / 1.8064:.2f} times")
last = tight.pop(("17 of 17", 2))
print(f"rows with no dither: looks per attempt in the mean, each an update of rank one, {min(looks):.0f} to {max(looks):.0f}; budgets at 2^-193 cost {min(tight.values()):.2f} to {max(tight.values()):.2f}% of L, and {last:.2f}% at 17 of 17 on rung 2")
for rung in (2, 3):
    x = np.array(fac[rung]); print(f"rung {rung}, honest majority: life over helped Whiteout {x[:, 0].min():.1f} to {x[:, 0].max():.1f} as printed, {x[:, 1].min():.1f} to {x[:, 1].max():.1f} matched; matched lives {x[:, 2].min():,.0f} to {x[:, 2].max():,.0f} at {x[:, 3].min():.1f} to {x[:, 3].max():.1f} kB")
check("matched, the gain is about 3 on rung 2 and 2 on rung 3", 2.7 < min(x[1] for x in fac[2]) and max(x[1] for x in fac[2]) < 3.5 and 1.9 < min(x[1] for x in fac[3]) and max(x[1] for x in fac[3]) < 2.4)
check("control: twice the cap leaves s2 under 5", (1 / 576 + Closed(8000.0, 256, 97 * 24, .52).budget(counted(936000), 160))**-.5 < 5)
cliff = [phi(LAW, Closed(8670.0, 256, 97 * 24, g).table(), 1.5) for g in (.46, .44, .42, 0)]; print("3 of 5, rung 2: Phi0 at g = 0.46, 0.44, 0.42 and 0:", ", ".join(f"{x:.1e}" for x in cliff))
check("control: a smaller g has no small moment at this order", cliff[0] < 1e-4 and cliff[2] > 1 and cliff[3] > 1e9)
r = Closed(8670.0, 256, 97 * 24, .46); m = r.t > 1
print(f"3 of 5, rung 2: {1536 * r.looks:.0f} looks and {1536 * 2 * 8670 / G * .3989:.0f} crossings per attempt")
for k in (1, 2, 4):
    B = counted(6360000 * k); r = Closed(8670.0, 256, 97 * 8, .25); w = (1 / 4096 + B / (.6 * 120000**2))**-.5, (1 / 64 + r.budget(B, 160))**-.5; print(f"3 of 5, rung 3, {k} times the cap: {bits(round(w[0], 2), round(w[1], 2)):.1f} bits")
for rung, L, ss, sy in ((2, 554000, 24, 1e5), (3, 6930000, 8, 1.2e5)):
    w = (1 / 4096 + 49 * L / (16 / 25 * sy * sy))**-.5, (1 / ss**2 + 49 * L / (16 / 25 * 11092**2 + 16 * 2046**2 / 12))**-.5; print(f"17 of 25, f 8, nine disks read at the end of life, rung {rung}: left ({w[0]:.1f}, {w[1]:.1f}), {bits(round(w[0], 2), round(w[1], 2)):.0f} bits")
for nm in ("3 of 5", "7 of 13"):
    e, one = CE.coarse_eng(CE.SET[nm], 7, 32), CE.coarse_eng(CE.SET[nm], 7, 1); print(f"{nm}: a batch of 32 sends {e['batch']:.0f} kB ahead; a batch of one costs {one['kB'] / .885:.1f} kB per signature")
print(f"13 of 25 on all seeds: {CE.coarse('13 of 25, seeds', 8)['secs'] / .885:.0f} core-seconds of streams per signature")
e = CE.coarse("17 of 25, f 8, seeds", 8); print(f"17 of 25, f 8, on all seeds, not packed: {e['kB'] / .885:.1f} kB and {e['secs'] / .885:.0f} core-seconds of streams per signature")
lost = {(r[5], r[6]): 100 * (1 - fit(sqrt(r[6]**2 + (G / 2**r[5])**2 / 6)) / fit(r[6])) for r in ROWS if not r[7]}
print("if no maker rounds down, the second moment is (makers + 2) / 12, and fewer attempts pass than the rows print:", ", ".join(f"{x:.1f}% at b' {b} and noise {t:,}" for (b, t), x in sorted(lost.items())))
print(f"{sum(checks)} of {len(checks)} checks hold"); sys.exit(0 if all(checks) else 1)
