"""Least number of attempts when each signer tests its own shares and any d shares are blind.

Run: python3 share_contrast.py
For each cell a linear program proposes multipliers and a polynomial, and exact arithmetic checks them.
"""
from fractions import Fraction as Fr
from math import comb, erfc, exp, floor, log, log2, pi, sqrt

import numpy as np
from numpy.polynomial import chebyshev
from scipy.optimize import linprog


def constants(eps, b0, root_gamma, b1sq, top):
    """The two factors of the Gaussian step at the best cut-off, the first rounded down and the second up."""
    best = None
    for step in range(20, 900, 2):
        k = step / 100
        slope, x = k + k / (k * k + 2), sqrt(eps) * (1 + sqrt((k + 1 / k) * sqrt(2 * pi) * exp(k * k / 2)))
        if x < 0.5:
            kappa = slope * root_gamma * b0
            a, b = exp(kappa) * (1 - x) ** 2, exp(-kappa + b1sq / 2 + (k * k + 1) * top / 2) * (1 + x) ** 2
            if best is None or a / b > best[0] / best[1]:
                best = (a, b)
    return Fr(floor(best[0] * 10**4), 10**4), Fr(floor(best[1] * 10**4) + 1, 10**4)


def clear(t, h):
    """The chance that a random set of h of the t tests holds none of k refusals, for k = 0..t."""
    return [Fr(comb(t - k, h), comb(t, h)) for k in range(t + 1)]


def cheb(t, d):
    rows = []
    for k in range(t + 1):
        x, row = Fr(2 * k, t) - 1, [Fr(1)]
        row.append(x)
        while len(row) <= d:
            row.append(2 * x * row[-1] - row[-2])
        rows.append(row[:d + 1])
    return rows


def certified(t, f, d, a, b, spoil=False):
    """An upper bound on the pass rate, with coalitions of 0..f that always accept."""
    g, v = [clear(t, t - j) for j in range(f + 1)], cheb(t, d)
    gf, vf, scale = np.array(g, float).T, np.array(v, float), 1e3
    upper = np.c_[float(b) * gf, -vf, -np.ones(t + 1)]
    lower = np.c_[-float(a) * gf, vf, np.zeros(t + 1)]
    rhs = np.r_[-scale / float(a), np.zeros(2 * t + 1)]
    r = linprog(np.r_[np.zeros(f + d + 2), 1], A_ub=np.r_[upper, lower], b_ub=rhs, bounds=[(0, None)] * (f + 1) + [(None, None)] * (d + 2),
                method="highs-ds", options=dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10))
    lam = [max(Fr(x), Fr(0)) / Fr(scale) for x in r.x[:f + 1]]
    q = [Fr(x) / Fr(scale) for x in r.x[f + 1:f + d + 2]]
    if spoil:
        q[-1] *= Fr(101, 100)
    s = [sum(l * row[k] for l, row in zip(lam, g)) for k in range(t + 1)]
    p = [sum(c * w for c, w in zip(q, v[k])) for k in range(t + 1)]
    return max((k == 0) / a + b * s[k] - p[k] for k in range(t + 1)) + max(0, max(p[k] - a * s[k] for k in range(t + 1)))


def layer(t, f, d, a, b):
    """An upper bound on the pass rate of one layer, in which each tester names at most one index."""
    g, v = [clear(t, t - j) for j in range(f + 1)], cheb(t, d)
    gf, vf, scale = np.array(g, float).T, np.array(v, float), 1e3
    upper = np.c_[float(b) * gf, -vf, -np.array([(t - k) / t for k in range(t + 1)])]
    lower = np.c_[-float(a) * gf, vf, np.zeros(t + 1)]
    r = linprog(np.r_[np.zeros(f + d + 2), 1], A_ub=np.r_[upper, lower], b_ub=np.r_[-scale / float(a), np.zeros(2 * t + 1)],
                bounds=[(0, None)] * (f + 1) + [(None, None)] * (d + 2), method="highs-ds",
                options=dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10))
    lam = [max(Fr(x), Fr(0)) / Fr(scale) for x in r.x[:f + 1]]
    q = [Fr(x) / Fr(scale) for x in r.x[f + 1:f + d + 2]]
    s = [sum(l * row[k] for l, row in zip(lam, g)) for k in range(t + 1)]
    p = [sum(c * w for c, w in zip(q, v[k])) for k in range(t + 1)]
    p = [x - p[t] for x in p]
    slack = max(max(Fr(0), (p[k] - a * s[k]) * t / (t - k)) for k in range(t))
    p = [p[k] - slack * Fr(t - k, t) for k in range(t + 1)]
    assert s[t] == 0 and all(p[k] <= a * s[k] for k in range(t + 1))
    return max(((k == 0) / a + b * s[k] - p[k]) * t / (t - k) for k in range(t))


def contrast(h, d):
    """Twice the least uniform error of degree d for the indicator of 0 on 0..h."""
    v, t = chebyshev.chebvander(2 * np.arange(h + 1) / h - 1, d), (np.arange(h + 1) == 0) * 1e3
    one = np.ones(h + 1)
    return 2e-3 * linprog(np.r_[np.zeros(d + 1), 1], A_ub=np.r_[np.c_[v, -one], np.c_[-v, -one]], b_ub=np.r_[t, -t],
                          bounds=[(None, None)] * (d + 1) + [(0, None)], method="highs").x[-1]


def down(x):
    """Two digits, rounded down on the exact value."""
    x = Fr(x)
    e = floor(np.log10(float(x)))
    digits = Fr(10) ** (e - 1 - (x < Fr(10) ** e))
    return f"{float(floor(x / digits) * digits):,.10g}" if x < 1e6 else f"2^{floor(log2(x))}"


reference = lambda eps: constants(eps, 0.02028, 0.982, 0.06**2, 49 * 0.06**2 / 1280)
s1, s2, var = 68734.0, 17183.0, 20 / 3
w1, w2 = 256 * 49 * var / s1**2, 256 * 49 * var / s2**2
b2 = 5 * w1 + 6 * w2
gamma = (1 - 98 * w1 / b2 / 256) ** (5 * w1 / b2) * (1 - 98 * w2 / b2 / 256) ** (6 * w2 / b2)
moulin = constants(2.0**-64, sqrt(b2), sqrt(gamma), b2, 2401 * var / s2**2)
pi0 = 0.794 * 1280 * sqrt(49 * 40 / 9) / 2**20
box = (Fr(1), Fr(4 * 2.0**-64 / pi0))
columns = [reference(2.0**-64), reference(2.0**-44), reference(2.0**-30), moulin, box]
print("factors:", ", ".join(f"({float(a):.4f}, {float(b):.4g})" for a, b in columns))
print(f"Moulin's widths with a key of deviation 2.58: shift {sqrt(b2):.4f}; box: a second key misses the response with chance {pi0:.4f} or more")
nine = max((exp((k + k / (k * k + 2)) * 0.982 * 0.02028 * 3) * (1 - 2.0**-32 * (1 + sqrt((k + 1 / k) * sqrt(2 * pi) * exp(k * k / 2)))) ** 2) ** 9
           for k in np.arange(7, 8.6, 0.01))
print(f"control: the same factor gives the Gaussian file's count at T = 9, {nine:.1f}")
print("control: contrast of d + 1 tests times 2^d:", [float(round(contrast(d + 1, d) * 2**d, 6)) for d in (1, 4, 8, 12)])
print("T f d | one coalition, reference | all coalitions: reference 2^-64, 2^-44, 2^-30, Moulin's widths, box | zero at one list (Lemma 6): box, layer")
for t, f, d in ((3, 1, 1), (4, 1, 1), (5, 1, 1), (5, 2, 2), (7, 2, 2), (7, 3, 3), (10, 3, 3), (9, 4, 4), (13, 4, 4), (13, 6, 6), (17, 2, 2), (17, 4, 4), (17, 4, 6), (17, 4, 8),
                (17, 8, 8), (25, 2, 2), (25, 4, 4), (25, 8, 8), (25, 8, 12), (25, 12, 12)):
    h = t - f
    one = lambda a, b: float(a - b) / contrast(h, d) + float(b)
    row = [max(1 / certified(t, f, d, a, b), one(a, b) * (1 - 1e-6)) for a, b in columns]
    a, b = columns[0]
    extra = f"{down(h**d)} {down(h**(d - 1))}" if h == d + 1 else "- -"
    print(t, f, d, "|", down(one(a, b)), "|", " ".join(down(x) for x in row), "|", extra)
print("control: a polynomial spoiled by 1% certifies only", down(1 / certified(17, 8, 8, *columns[0], spoil=True)), "at 17, 8, 8")
big = ((17, 8, 8), (25, 8, 8), (25, 12, 12))
count = lambda ab, cells=big, fn=certified: " ".join(down(1 / fn(*x, *ab)) if ab[0] > ab[1] else "none" for x in cells)
print("looser errors, reference widths, at (17, 8, 8), (25, 8, 8), (25, 12, 12):")
for e in (24, 20, 18, 16):
    print(f"  2^-{e}:", count(reference(2.0**-e)))
print(f"  an untested response errs by b0^2 / 4 = 2^{log2(0.02028**2 / 4):.1f}")
curve = np.log([(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)])
shortest = lambda w: sqrt(min(49 * (1280 * exp(2 * np.interp(x, curve[:, 0], curve[:, 1])) / w**2 + 1536 * exp(2 * x) / 24500**2) for x in np.arange(0, 2.77, 0.001)))
print(f"first width free (control: shortest shift {shortest(124000):.4f} at 124,000): width, shift, counts, refusals of the response")
for w in (140000, 160000, 170000, 180000, 195000, 200000):
    ab = constants(2.0**-64, shortest(w), 0.9787, 0.06**2, 49 * 0.06**2 / 1280)
    print(f"  {w:,} {shortest(w):.4f}", count(ab, big[:2]), f"{(1 - erfc((2**19 - 196) / w / sqrt(2))) ** -1280:.1f}")
print("first block only, at 124,000:")
for name, r in (("stock deviation", sqrt(var)), ("deviation 0.83", 0.83)):
    b0 = sqrt(49 * 1280) * r / 124000
    print(f"  {name}: shift {b0:.4f},", count(constants(2.0**-64, b0, sqrt(1 - 98 * 0.2 / 256), b0 * b0, 2401 * r * r / 124000**2)))
print("one layer passes once in, at 2^-64:", count(columns[0], fn=layer), "; at 2^-50:", count(reference(2.0**-50), fn=layer), "; Moulin's widths:", count(moulin, fn=layer))
print("  least layers for p = 0.55 at 2^-50:", " ".join(down(0.55 / layer(*x, *reference(2.0**-50))) for x in big), "; least boxes at 2^-44:", " ".join(down(0.55 / certified(*x, *columns[1])) for x in big))
shut = (Fr(1), Fr(0))
print("tests that shut out a list: one box", count(shut), "; one layer", count(shut, fn=layer))
n = 0.55 / 0.607 / layer(25, 8, 8, *shut)
print(f"  layers for p = 0.55 at (25, 8, 8): {down(n)}, tokens of 32 bytes for nine speakers {float(n) * 288 / 1e6:.1f} MB; at (17, 8, 8) by Lemma 6: 2^{log2(0.54 / 0.607 * 9**7):.2f} for p = 0.54")


def root(above, low, high):
    """The lower end of the interval at which above turns false, by bisection."""
    for _ in range(18):
        low, high = ((low + high) / 2, high) if above((low + high) / 2) else (low, (low + high) / 2)
    return low


# A key that ends after 2^cap attempts lets a proof err by n / 2^cap for each pass, if a pass takes n attempts.
least = lambda cap, factors, cell=(25, 8, 8), top=13: 2 ** root(lambda x: 1 / certified(*cell, *factors(2 ** (x - cap))) > 2**x, 0, cap - top)
refusals = lambda w: (1 - erfc((2**19 - 196) / w / sqrt(2))) ** -1280
wide = lambda cap, w: 1 / certified(25, 8, 8, *constants(refusals(w) / 2**cap, shortest(w), 0.9787, 0.06**2, 49 * 0.06**2 / 1280))
print("a key that ends, (25, 8, 8): cap in attempts, least attempts at the reference widths, and at the first width where the count meets the verifier's refusals")
for cap in range(18, 33):
    print(f"  cap 2^{cap}: {floor(100 * least(cap, reference)) / 100:.2f} {floor(100 * refusals(root(lambda w: wide(cap, w) > refusals(w), 130000, 166000))) / 100:.2f}")
for cap in (19, 21):
    print(f"  under a cap of 2^{cap}: (17, 8, 8) {down(least(cap, reference, big[0]))}, (25, 12, 12) {down(least(cap, reference, big[2]))}, the box at (25, 8, 8) {down(least(cap, lambda e: (Fr(1), Fr(4 * e / pi0)), top=9))}")
