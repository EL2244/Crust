"""Figures for Lemmas E4 and E5 of proofs/rime-variants.md and the second ending of Lemma 10 of proofs/rime-wider.md.

Run: python3 continuous_errors.py   (under a minute)
It prints the factor of Lemma E5 at four pairs of widths with core-SVP prices, tests the lemma's two bounds on the density
of one coefficient, and prices a Renyi step at two narrow widths. The control narrows the added normal, and its true ratio
must leave the bounds of the printed split.
"""
import importlib
import os
import sys
from math import cos, exp, log2, pi, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "margins"))
lwe = importlib.import_module("_coresvp").lwe

LQ = log2(8380417)


def vartheta(v): return 2 * sum(exp(-2 * pi * pi * v * x * x) for x in range(1, 40))
def normal(v, x): return exp(-x * x / (2 * v)) / sqrt(2 * pi * v)
def smooth(v, w): return w * (v - w) / v
def price(n, m, a, b): return min(x["bits"] for x in lwe(n, LQ, [(a, n), (b, m)], "classical").values())


def factor(parts):
    """log2 of the factor of Lemma E5; parts lists (count, real variance, integer variance)."""
    return sum(n * log2((1 + vartheta(smooth(v, w))) / (1 - vartheta(smooth(v, w)))) for n, v, w in parts)


def ratios(v, w, added):
    """Least and largest ratio of the density of an integer error plus a normal of variance added to the normal of variance v."""
    z = sum(normal(w, k) for k in range(-60, 61))
    r = [sum(normal(w, k) * normal(added, x - k) for k in range(-60, 61)) / z / normal(v, x) for x in (i / 64 for i in range(-256, 257))]
    return min(r), max(r)


def moment(v, w, a):
    """log2 of the mean of (P/Q)^(a-1) under P, for P normal of variance v and Q an integer error plus a normal."""
    s, z, h, total = smooth(v, w), 1 + vartheta(w), 0.004, 0.0
    for i in range(-int(12 * sqrt(v) / h), int(12 * sqrt(v) / h) + 1):
        x = i * h
        wave = 1 + 2 * sum(exp(-2 * pi * pi * s * k * k) * cos(2 * pi * k * x * w / v) for k in range(1, 8))
        total += normal(v, x) * (z / wave) ** (a - 1) * h
    return log2(total)


ok = True
print(f"log2 vartheta(4) = {log2(vartheta(4)):.2f}; distance over 3,840 coefficients 2^{log2(3840 * vartheta(4)):.1f}")
print(f"second ending at width 0.66: log2 vartheta = {log2(vartheta(4 * (1 - 2**-10 / 0.66**2))):.2f}")
ok &= log2(vartheta(4)) < -112.9 and log2(3840 * vartheta(4)) < -100.5 and log2(vartheta(4 * (1 - 2**-10 / 0.66**2))) < -112.6

print("\nwidths | integer widths | log2 factor | core-SVP bits, both | bounds hold on one coefficient; control")
for name, (a, b), gap, (c, d) in (("suite 7", (7.17, 1.47), 2**-10, (7.12, 1.21)), ("suite 7, 6 of 9", (7.26, 1.48), 2**-10, (7.12, 1.21)),
                                  ("Pingo", (7.2, 1.475), 2**-18, (7.15, 1.22)),
                                  ("ramp", (7.04, 1.403), 2**-18, (6.98, 1.10))):
    k = factor([(1280, a * a - gap, c * c), (1536, b * b - gap, d * d)])
    v, w = b * b - gap, d * d
    lo, hi = ((1 + s * vartheta(smooth(v, w))) / (1 + vartheta(w)) for s in (-1, 1))
    inside = lambda r: lo - 1e-12 <= r[0] and r[1] <= hi + 1e-12
    good, bad = inside(ratios(v, w, v - w)), inside(ratios(v, v - (v - w) / 2, (v - w) / 2))
    ok &= k < 1 and good and not bad
    print(f"{name} ({a}, {b}) | ({c}, {d}) | {k:.2f} | {price(1280, 1536, a, b):.1f}, {price(1280, 1536, c, d):.1f} | {good}; {bad}")

print("\nsecond width, eight rows | log2 factor at the best split | Renyi step: advantage, bits, order")
for b in (0.9, 0.663):
    v = b * b
    k = factor([(2048, v, v / 2)])
    ok &= k > 200
    steps = []
    for lam in (192, 249):
        bits, a = min(((2048 * moment(v, v / 2, a) + lam) / a, a) for a in (1.5, 2, 2.5, 3, 4, 8, 12, 14, 16, 18, 22))
        steps.append(f"2^-{lam}, {bits:.1f}, {a}")
    print(f"{b} | {k:.0f} | {'; '.join(steps)}")
print(f"core-SVP bits at (3.5, 0.9) and (3.43, 0.636): {price(1792, 2048, 3.5, 0.9):.1f}, {price(1792, 2048, 3.43, 0.636):.1f}")
print("all bounds and controls hold" if ok else "FAILED")
sys.exit(0 if ok else 1)
