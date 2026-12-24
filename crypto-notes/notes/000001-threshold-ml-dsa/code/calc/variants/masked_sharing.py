"""Numbers of proofs/lower-bounds/masked-sharing.md: the chain bound for joint tests at T < N.

Run:  python3 masked_sharing.py              prints the figures and checks each against the text
      python3 masked_sharing.py --controls   changes a premise of each figure; each check must then fail
"""
import itertools
import sys
from math import exp, log, sqrt

import numpy as np

from _masked_sharing import attempts, best_sharing, build, least, shift, spread, universal, value

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds, shown):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + ": " + shown, flush=True)
    if not holds:
        failed.append(name)


def at_least(name, x, printed):
    check(name, printed <= x < 1.07 * printed, f"{x:.3g}")


def about(name, x, printed, tol=.02):
    check(name, abs(x / printed - 1) < tol, f"{x:.3g}")


EPS = 2.0 ** (-52 if CONTROLS else -64)
OFF = 1 if CONTROLS else 0                     # the controls take one party more
b0, W = shift(6.3, 1.41, 124000, 24500)
print("The small case, and controls against printed figures")
gam = np.linspace(0, .9, 90001)
two = (1 / (1 - gam) + (1 if CONTROLS else 1.5) / (1 + (1 if CONTROLS else 2) * gam)) / 2
about("2 of 3: least chain value 1.16", two.min(), 1.16, .005)
about("2 of 3: the least factor of a sharing is the same", best_sharing(2, 3 + OFF)[0], 1.16, .005)
for T, a in ((9, 4.13), (13, 7.89), (17, 15.1)):
    about(f"T = N = {T}: the bound for checked inputs", attempts(T, 1, b0, W, EPS, 1, 0, 1 / T, None), a, .01)
print("Who sees what, on a random key at 3 of 5")
rng = np.random.default_rng(1)
psi = {J: rng.standard_normal(12) for J in itertools.combinations(range(5), 2)}
key = np.linalg.lstsq(np.array(list(psi.values())), np.ones(10), rcond=None)[0]
levels = [[{0}, {1}, {2}], [{0, 1}, {2}], [{0, 1, 2}]]
def onto(p):
    Q = np.zeros((3, 3))
    for B in p: Q[np.ix_(sorted(B), sorted(B))] = 1 / len(B)
    return Q
fam = [[J for J in psi if any({0, 1, 2} - set(J) <= B for B in p)] for p in levels]
Xi = np.zeros((12, 3))
for r, p in enumerate(levels):
    Pr = onto(p) - (onto(levels[r + 1]) if r < 2 else 0)
    Xi += np.linalg.pinv(np.array([psi[J] for J in fam[r]])) @ np.array([Pr[min({0, 1, 2} - set(J))] for J in fam[r]])
worst = 0
for r, p in enumerate(levels):
    for J in (list(psi) if CONTROLS else fam[r]):
        u = onto(p) @ rng.standard_normal(3)
        worst = max(worst, abs((Xi @ u - u[min({0, 1, 2} - set(J))] * key) @ psi[J]))
check("the part of the responses at level r is free of the hidden direction of each coalition of that level", worst < 1e-9, "largest product under 1e-9" if worst < 1e-9 else "a product is not zero")
print("Table 1")
MU1, MU = .005, .02
rows = {(3, 5): (1.36, 1.31, 1.34, 1.6, 1.6, 1.5, 1.5), (7, 10): (1.67, 1.52, 1.62, 3.6, 3.9, 3.0, 3.2),
        (13, 19): (2.05, 1.74, 1.90, 13, 16, 9.1, 11), (17, 25): (2.21, 1.84, 2.04, 27, 44, 18, 26)}
for (T, N), pr in rows.items():
    N += OFF
    F, g0 = best_sharing(T, N)
    B = build(T, N, 2 if T > 7 else 9)
    S = {sp: spread(T, N, B, MU1, MU, sp) for sp in (1.05, 1.1, 1.2)}
    lo, v = least(T, N, B, MU1, MU)
    v0, _, ev = value(g0, T, B, MU1, MU)
    own = lambda b, w, **kw: attempts(T, v0, b, w, EPS, (1 + MU1) * ev.max(), 1 - ev.sum() / T / v0, ev.max() / ev.sum(), S, **kw)
    about(f"{T} of {N}: least factor", F, pr[0], .004)
    check(f"{T} of {N}: least chain value {pr[1]}", 0 <= lo - pr[1] < .01 and v - lo < 1e-3, f"{lo:.3f}")
    about(f"{T} of {N}: chain value of the best sharing", v0, pr[2], .004)
    at_least(f"{T} of {N}: any sharing", universal(T, lo, b0, W, EPS, MU1, S), pr[3])
    at_least(f"{T} of {N}: best sharing", own(b0, W), pr[4])
    at_least(f"{T} of {N}: any sharing, wide", universal(T, lo, .86 * b0, W, EPS, MU1, S), pr[5])
    at_least(f"{T} of {N}: best sharing, wide", own(.86 * b0, W), pr[6])
print("All hard pairs at 17 of 25, each narrowed to the lower corner of its cell")
HARD = [(log(x), log(y)) for x, y in ((1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63))]
def line(x):
    i = min(max(0, sum(x >= p[0] for p in HARD) - 1), len(HARD) - 2)
    (x0, y0), (x1, y1) = HARD[i], HARD[i + 1]
    return y0 + (y1 - y0) * (x - x0) / (x1 - x0)
xs = np.unique(np.concatenate([np.arange(log(.62), log(1.2), .03), np.arange(log(1.2), log(1.33), .008), log(1.41) + np.arange(-15, 24) * .004, np.arange(log(1.55), log(1.8), .01), np.arange(log(1.8), log(3.6), .04)]))
cells = [(0, exp(line(xs[0])))] + [(exp(a), exp(line(b))) for a, b in zip(xs[:-1], xs[1:])] + [(exp(xs[-1]), 0)]
few = np.array([7.0, 7.2, 7.35, 7.45, 7.65, 7.8])
low_any = low_own = 1e9
for r2, r1 in cells:
    b, w = shift(r1, r2, 124000, 24500)
    low_any = min(low_any, max(universal(T, lo, b * s, w, EPS, MU1, S, cuts=few) for s in ((1,) if b < 1.1 * b0 else (1, .9, .8, .7))))
    low_own = min(low_own, max(own(b * s, w, cuts=few) for s in ((1,) if b < 1.1 * b0 else (1, .9, .8, .7))))
at_least("any sharing, any hard pair: 27", low_any, 27)
at_least("best sharing, any hard pair: 43", low_own, 43)
print("Further figures at 17 of 25")
for s, a, c in ((1, 59, 15), (.86, 33, 10.2)):
    about(f"the bound with the root of F put in, at {s} b0", attempts(T, F, s * b0, W, EPS, 1, 0, 1 / T, None), a)
    about(f"independent parts, at {s} b0", attempts(T, 1, s * b0, W, EPS, 1, 0, 1 / T, None), c)
for s, a in ((1, 117), (.86, 59)):
    x = attempts(17, 3.11, s * b0, W, EPS, 1 / .28, 0, 1 / (.28 * 17 * 3.11), None)
    check(f"two blocks, first level 3.11, least eigenvalue 0.28, at {s} b0", a <= x < a + 1, f"{x:.1f}, or {.75 * x:.1f} kB at 750 B a piece")
for name, F1, val, a in (("any sharing", lo, universal(T, lo, b0, W, EPS, MU1, S), 7.1), ("best sharing", v0, own(b0, W), 7.7), ("independent parts", 1, attempts(T, 1, b0, W, EPS, 1, 0, 1 / T, None), 7.9)):
    about(f"slope, {name}", log(max(val, 1.01)) / (T * b0 * sqrt(F1)), a, .01)
below, above = (attempts(T, f, b0, W, EPS, 1, 0, 1 / T, None) for f in (3.14, 3.15))
check("the estimate passes the 133.3 attempts of 100 kB at 750 B near F = 3.15 at the reference widths", below < 1e5 / 750 < above, f"{below:.1f} at 3.14, {above:.1f} at 3.15")

print(f"{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if CONTROLS else not failed) else 1)
