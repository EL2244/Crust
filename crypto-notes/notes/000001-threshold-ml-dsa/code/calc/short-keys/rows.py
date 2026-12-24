"""The parameter rows of Nilas and Flurry, with the bounds that their proofs read.

Run: python3 rows.py
"""
import math

import numpy as np
from mpmath import exp, floor, log, mp, mpf, pi

from _rows import BASE, FLURRY, Q, NILAS, flurry, join, log2_w1, log_k, nilas, width
from _theta import dual_sum

mp.prec = 400
rho = lambda k: exp(-mpf(25) * k * k / 8192)
cut, whole = 1 + 2 * sum(rho(k) for k in range(1, 144)), 1 + 2 * sum(rho(k) for k in range(1, 400))
mass = [floor(2**128 * rho(k) / cut) for k in range(1, 144)]
alpha = max(log(whole / cut), log((1 - 2 * sum(mass) / mpf(2) ** 128) * whole))
delta = lambda s: 2 * sum(exp(-2 * (pi * s * j) ** 2) for j in range(1, 4))


def excess(w1, w2):
    """log2 of a bound on ln(sampled mass / exact mass) for one vector of 1,280 and 1,536 values."""
    total = 0
    for w, n in ((w1, 1280), (w2, 1536)):
        total += n * len(w) * alpha
        for i in range(1, len(w)):
            total += n * (delta(BASE * width(w[:i]) / width(w[: i + 1])) + delta(width(w[: i + 1])))
    return float(log(total, 2))


print(f"base table: first threshold {int(sum(mass))}, log2 excess of a draw {float(log(alpha, 2)):.1f}")
print("\nNilas: T, weights of s2, y, y', b, b_z, B, cap, R, z_sup, z_poly, e_sup, e_norm, e_root, v0, vs")
rows = [nilas(t) for t in NILAS]
for r in rows:
    print(*(r[k] for k in "t s2 y1 y2 b bz B cap R z_sup z_poly e_sup e_norm e_root v0 vs".split()))
print("\nNilas: T, deviations of s1, s2, y, y', posterior, K, gap, least join, log2 excess of share and nonce, log2 mass of w1, bytes sent")
for r in rows:
    print(r["t"], *(f"{width(r[k]):.1f}" for k in ("s1", "s2", "y1", "y2")), "%.2f %.3f" % r["post"],
          f"{math.exp(log_k(*r['post'])):.4f} {r['gap']:.0f} {min(join(r[k]) for k in ('s1', 's2', 'y1', 'y2')):.3f}",
          f"{excess(r['s1'], r['s2']):.1f} {excess(r['y1'], r['y2']):.1f} {log2_w1(r['b']):.0f}", r["sent"])
print("\nFlurry (pieces with weights [1, 7] and [1, 3]): makers, weights of y, y', b, B at 6, B at 7.5, R, deviations of y, y',")
print("posteriors at both budgets, K at both, log2 excess of a nonce, log2 dual theta sum, log2 mass of w1, bytes sent")
for f in map(flurry, FLURRY):
    print(f["n"], f["y1"], f["y2"], f["b"], f["B"][6], f["B"][7.5], f["R"], f"{width(f['y1']):.1f} {width(f['y2']):.1f}",
          *("%.1f %.2f" % f["post"][p] for p in (6, 7.5)), *(f"{math.exp(log_k(*f['post'][p])):.3f}" for p in (6, 7.5)),
          f"{excess(f['y1'], f['y2']):.1f} {dual_sum(width(f['y1']), width(f['y2'])):.0f} {log2_w1(f['b']):.0f}", f["sent"])
print(f"control: the dual theta sum at deviations 3000 and 600 must be above 1, log2 = {dual_sum(3000, 600):.0f}")

print("\nNilas: T, log2 chance that part 5 refuses an honest response when the split secret adds 1,620 to the root of the energy,")
print("log2 of the sum over the five parts, and a control that must pass -64 in the last row (6,000 in place of 1,620)")
for r in rows:
    tail = lambda add: 128 * math.exp(6 * math.log((x := (math.sqrt(r["e_root"]) - add / math.sqrt(128 * (r["v0"] + r["vs"]))) ** 2) / 12) + 6 - x / 2)
    print(r["t"], f"{math.log2(tail(1620)):.2f} {math.log2(4 / 2**67 + tail(1620)):.2f}", *([f"{math.log2(4 / 2**67 + tail(6000)):.2f}"] if r["t"] == 128 else []))

print("\nRounding to b bits, over all residues: range and q times the mean of the error, and the variance proxy of the")
print("centred error over (q/2^b + 2)^2/12")
w = np.arange(Q, dtype=np.int64)
for b in range(9, 14):
    x = ((2 ** (b + 1) * w + Q) // (2 * Q)) % 2**b
    err = ((2 * Q * x + 2**b) // 2 ** (b + 1) - w + Q // 2) % Q - Q // 2
    v, n = np.unique(err, return_counts=True)
    step = Q / 2**b
    slopes = np.geomspace(0.002, 30, 200) / step
    mean = (n * v).sum() / Q
    proxy = max(2 * math.log1p((n / Q * np.expm1(s * (v - mean))).sum()) / s**2 for s in np.concatenate([-slopes, slopes]))
    print(b, v.min(), v.max(), (n * v).sum(), f"{proxy / ((step + 2) ** 2 / 12):.4f}",
          f"control, over (q/2^b - 8)^2/12 it must pass 1: {proxy / ((step - 8) ** 2 / 12):.3f}")
