"""Figures for proofs/lower-bounds/reject-gap.md: row (m), section 5, and the counts on random sets of rows in section 4.

Run: python3 reject-gap-moments.py
"""
import math
import numpy as np
from scipy import optimize
from scipy.stats import norm

B0, D, TAU, SIZES = 0.020277, 2816, 49, (3, 5, 7, 9, 13, 17)
GAMMA = 2 / math.e * math.exp(-1.3 / 128)      # gamma' in the model of the spectrum, for ln(1/p) up to 1.3
NOISE = 0.002                                  # the error of the empirical second moment


def lift(b):
    """Lambda of the first file."""
    x = optimize.brentq(lambda x: norm.pdf(x) / norm.cdf(x) - b, -30, 12)
    return -norm.logcdf(x)


def forced(log_r, lam, b, s):
    """ln r by Theorem 17, for a key part s times the shortest hard length, if the pass chance is exp(-log_r)."""
    r = math.exp(log_r)
    part = (1 + (math.sqrt(2 * (r - 1)) + r - 1 + NOISE) ** 2 / lam ** 2) / D       # the share of the dimensions that V may take
    if part >= 0.9:
        return -1
    volume = lambda y: part * math.log((s * s - y) / part) + (1 - part) * math.log(y / (1 - part))
    top = s * s * (1 - part)
    y = top if volume(top) <= 1e-12 else optimize.brentq(volume, 1e-12, top)   # the least squared length off V, in units of b^2
    return math.log((2 - lam - NOISE) / (2 - 2 * b * math.sqrt(y * GAMMA) + s * s * b * b))


print("T =", *SIZES)
for s in (1.0, 1.5, 2.0):
    row = []
    for t in SIZES:
        b, best = B0 * math.sqrt(t), 0
        for lam in np.linspace(0.002, 0.08, 157):
            if forced(1e-9, lam, b, s) > 0:
                best = max(best, optimize.brentq(lambda x: forced(x, lam, b, s) - x, 1e-9, 1))
        row.append(f"{math.exp(t * best):.4f} ({best / b:.3f})")
    print(f"key part of {s} times the shortest length, attempts (slope):", " ".join(row))
few = 17 * math.log((2 - NOISE) / (2 - 2 * B0 * math.sqrt(17 * GAMMA) + B0 * B0 * 17))
print(f"a test that bends few directions, T = 17: {math.exp(few):.4f} ({few / (17 ** 1.5 * B0):.3f})")

miss = lambda w: sum(math.log2((256 - i) / (1536 - i)) for i in range(w))
print("log2 of the chance that 1,280 random rows miss 23 and 24 wrong roundings:", round(miss(23), 2), round(miss(24), 2))
solved = (math.sqrt(0.5) - math.sqrt(0.02)) * math.sqrt(TAU) * math.sqrt(24 / 4) / 24500
print(f"   b_E {solved:.6f}, attempts at T = 17: {math.exp(17 * lift(solved * math.sqrt(17))):.4f}")
print("a test that hides 30 + 150 signs in the mean:", *(f"{math.exp(t * lift(math.sqrt(TAU * t * (30 / 24500 ** 2 + 150 / 124000 ** 2)))):.4f}" for t in SIZES))
places = lambda a: (sum(math.log2(max(1280 - a - i, 1e-9) / (1280 - i)) for i in range(150))
                    + sum(math.log2((256 + a - i) / (1536 - i)) for i in range(30)))
print("   log2 of the chance that 1,280 random places miss them all, at the best split between the blocks:", round(max(map(places, range(1280))), 2))
