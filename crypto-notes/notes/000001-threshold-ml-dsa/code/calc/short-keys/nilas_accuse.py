"""The chance that an honest response of Nilas fails the test of the coordinator, and smaller figures of proofs/nilas-progress.md.

Run: python3 nilas_accuse.py
"""
import math

import numpy as np
from scipy.special import ive, log_ndtr
from scipy.stats import binom

from _rows import NILAS, Q, log_energy, log_peak, nilas, width

print("Rounding to b bits: least and largest size of a cell, whether the errors on each cell are consecutive, the range of their")
print("centres, their mean, and log2 of the excess over 1 of the factor that the mean costs for 1,536 values")
v, factor = np.arange(Q, dtype=np.int64), {}
for b in range(9, 14):
    step = 1023 * 2 ** (13 - b)
    cell = ((2 ** (b + 1) * v + Q) // (2 * Q)) % 2**b
    err = ((2 * Q * cell + 2**b) // 2 ** (b + 1) - v + Q // 2) % Q - Q // 2
    size, low, high = np.bincount(cell), np.full(2**b, Q), np.full(2**b, -Q)
    np.minimum.at(low, cell, err)
    np.maximum.at(high, cell, err)
    room = (Q / 2**b + 2) ** 2 / 12 - (step + 1) ** 2 / 12 - 1 / 4
    factor[b] = math.expm1(1536 * err.mean() ** 2 / (2 * room))
    print(b, size.min() - step, size.max() - step, (size > step).sum(), bool((high - low + 1 == size).all()),
          ((low + high) / 2).min(), ((low + high) / 2).max(), f"{err.mean():.2e} {math.log2(factor[b]):.1f}")

print(f"\nlog2 of 4 I_512(400)/I_0(400), the excess of a mean over 256 angles: {math.log2(4 * ive(512, 400) / ive(0, 400)):.0f}")
stock = math.sqrt(6) * 4 / math.sin(math.pi / 512)
print(f"root of the most energy that six polynomials on [-4, 4] have at a root: {stock:.1f}")
print(f"log2 of the bound on the chance that the peak of a challenge exceeds 639.9: {log_peak(639.9, 49) / math.log(2):.2f}")


def parts(r, add):
    y1, s1, s2 = width(r["y1"]) ** 2, width(r["s1"]) ** 2, width(r["s2"]) ** 2
    v0 = width(r["y2"]) ** 2 + (Q / 2 ** r["b"] + 2) ** 2 / 12
    x = (math.sqrt(r["e_root"]) - add / math.sqrt(128 * (r["v0"] + r["vs"]))) ** 2
    return [math.log(2560) + log_ndtr(-r["z_sup"] / math.sqrt(y1 + 49 * s1)),
            math.log(5) + log_energy(r["z_poly"] ** 2, y1, s1, 1, 49),
            math.log(3072) - (r["e_sup"] - 4) ** 2 / (2 * (v0 + 49 * s2)),
            log_energy((r["e_norm"] - 157) ** 2, v0, s2, 6, 49),
            math.log(128) + 6 * math.log(x / 12) + 6 - x / 2]


print("\nT, error of the table in part 5, log2 of its share of the root of the bound, log2 of the five parts, log2 of their sum with all factors")
for r in map(nilas, NILAS):
    table = math.sqrt(2) * 16 * r["e_norm"] / 2**17 + math.sqrt(3)
    p = parts(r, stock + table)
    total = sum(map(math.exp, p)) * (1 + factor[r["b"]]) * (1 + 2.0**-70) + 2.0**-256
    print(r["t"], f"{table:.1f} {math.log2(table / math.sqrt(147 * 128 * r['v0'])):.1f}", *(f"{x / math.log(2):.2f}" for x in p), f"{math.log2(total):.3f}")
least = lambda p, f: next(k for k in range(1, 10**4) if binom.cdf(f, k, p) < 2.0**-20)
print(f"\n17 of 25, eight cheaters from the start and at any time, q' = 0.8: keys for 2^-20 with deadlines {least(0.2, 8)} and {least(0.2, 16)},")
print(f"keys in a block {165 * 9}, blocks for 2^-20 without deadlines {least(0.1, 0)} and {least(0.1, 8)}")
r = nilas(128)
print(f"control: with 6,000 for the slack of part 5 the last row must pass -64: {math.log2(sum(map(math.exp, parts(r, 6000)))):.2f}")
