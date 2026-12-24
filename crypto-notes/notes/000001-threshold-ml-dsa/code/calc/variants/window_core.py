"""The capped window on an ideal rounding: constants of the theorems, and margins, attempts and lives for a Gaussian s2.

Run: python3 window_core.py
"""
import importlib
import json
import sys
from math import exp, log, log1p, log2, sqrt
from pathlib import Path

from _window import SIG, crowd, full_life, lwe, margin, partner, price, q, ripple, widen, window

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "short-keys"))
dual_sum = importlib.import_module("_theta").dual_sum
checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)

print("K9 on 1,280 coefficients and releases at full noise, for each width left:", [(a, round(exp(1280 * (log1p(ripple(a, 9)) - log1p(-ripple(a, 1)))), 3), round(full_life(a))) for a in (5.5, 6.0, 6.5, 7.5)])
k9 = exp(1536 * log1p(ripple(6.0, 9)) + 1280 * log1p(ripple(25.29, 9)))
check("control: Flurry's K9 at (25.29, 6.0) is %.3f (1.61)" % k9, round(k9, 2) == 1.61)
check("control: Whiteout's rows stand within half a bit of 182.7", all(abs(price(*x) - 182.7) < .5 for x in ((7.5, 1.4), (7.25, 1.42))))
print("log2 mean of Theta, for h honest makers of N:", [(h, n, round(dual_sum(sqrt((SIG ** 2 / n - 4) * h / 2), 600 * sqrt(h)))) for h, n in ((1, 3), (1, 17), (1, 25), (9, 17))])

print("instance (a10, a20) | widths of the proof | log2 attempts | margin | ln K, n0, lambda0, chi, D1 | most false lifts in an attempt | releases at full noise | attempts")
attempts = lambda m: 1 / window(m, 300) / 0.976   # the cut and the release rate of section 3 of the proof, as in window_rows.py
level, rows = price(sqrt(20 / 3), sqrt(20 / 3)) + 1, []
stored = {r["a20"]: r for r in json.loads((HERE / "_window_rows.json").read_text())["rung3"]}
for a20, lq in ((1.7, 23), (2.0, 24), (2.3, 24), (2.6, 25), (3.0, 25), (3.5, 26), (4.0, 26)):
    a10 = partner(a20, level); a1, a2 = widen(a10), widen(a20); m, r = margin(a2, lq); most = crowd(a2, m, lq)
    rows.append((r[0], most, (stored[a20]["m"][str(lq)], stored[a20]["full_life"], stored[a20]["a1"]) == (m, round(full_life(a1)), round(a1, 3))))
    print(f"{a10:.3f}, {a20} | {a1:.3f}, {a2:.3f} | {lq} | {m} | {r[0]:.4f}, {r[1]}, {r[2]:.4f}, {r[3]:.4f}, {r[4]} | {most} | {full_life(a1) / 1e6:.1f} million | {attempts(m):.2f}", flush=True)
check("each row has ln K under ln 1.5 and at most 21 false lifts in an attempt", all(k < log(1.5) and most <= 21 for k, most, _ in rows))
check("each row is the stored one", all(x[2] for x in rows))
print(f"attempts at margin 196: {attempts(196):.2f}; at margin 88 on an exact rounding, before release: {1 / window(88, 0):.2f}")
m = margin(2.71, 64, top=90)[0]; check(f"at 2^64 attempts width 2.71 needs margin {m} (213), above 196", m == 213)
low = min(v["bits"] for v in lwe(1024, log2(q), [(2.77, 1280), (2.6, 1280)], "classical").values())
m, r = margin(widen(2.6), 25, many=int(182 - low))
check(f"with one polynomial of s2 given away ({low:.1f} bits) after {r[1]} false lifts, the margin falls from 119 to {m} (113)", m == 113)
print(f"{sum(checks)} of {len(checks)} checks hold"); sys.exit(0 if all(checks) else 1)
