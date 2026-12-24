"""The chance that a true key of the joined form fails a test against faults (specs/glaze-joined.md, section 3; proofs/glaze-joined-keys.md, section 1).

Run: python3 glaze_joined_fault_tests.py   (seconds)
Each bound is a Chernoff bound on exact masses: Pr[sum of X_i < floor] <= E[exp(-lam X)]^n exp(lam floor), at the best lam on a grid.
Part 1: a rest at N = T, which is one piece, a discrete Gaussian of variance rho^2, under half its mean squared length.
Part 2: a recentred key under half its mean squared length at the variance 100 rho^2, as the dealer's noise itself and as
floor(-Psi / 64) on the grid, where Psi has variance 4^6 100 rho^2. Variances are taken at 0.999, which covers their rounding.
Part 3: a centre on the grid with under a quarter of odd values on a part. Its parity is that of the sum of the pieces, and one
piece of deviation 8 steps or more makes it uniform up to a bias that the script bounds.
Controls: a floor at 0.95 of the mean, or a test at 0.48 of odd values, loses the bound, and a piece of width 0.45 at N = T misses the bound.
"""
from math import exp, log, log2, pi

import numpy as np

KEYS = [("65 (7.2, 1.475)", (7200, 1475), (5, 6)), ("87 (1.0, 0.663)", (1000, 663), (7, 8)), ("87 (0.7, 0.45)", (700, 450), (7, 8))]
ok = True


def line(good, text):
    global ok
    ok = ok and good
    print(("ok    " if good else "FAILS ") + text)


def masses(variance, step=1):
    """Values and masses of floor(X / step) for a discrete Gaussian X on the integers."""
    reach = step * (int(40 * variance ** 0.5 / step) + 2)
    x = np.arange(-reach, reach)
    p = np.exp(-x.astype(float) ** 2 / (2 * variance))
    return np.arange(-reach // step, reach // step), (p / p.sum()).reshape(-1, step).sum(1)


def short(values, p, count, floor, mean):
    """log2 of the bound on a squared length under the floor."""
    squares = values.astype(float) ** 2
    return min(0.0, min((count * log(float(p @ np.exp(-lam * squares))) + lam * floor) / log(2) for lam in np.linspace(0.002, 2, 1000) / mean))


def parts(widths, counts, factor, step, slack, share):
    out = []
    for w, c in zip(widths, counts):
        mean = factor * (w / 1000) ** 2
        out.append(short(*masses(slack * mean * step ** 2, step), 256 * c, share * 256 * c * mean, mean))
    return out


print("1. key | log2 of the chance that a piece is too short at N = T: first part, second part | control, a floor at 0.95 of the mean")
for name, widths, counts in KEYS[:2]:
    x, control = parts(widths, counts, 1, 1, 1, 0.5), parts(widths, counts, 1, 1, 1, 0.95)
    line(max(x) < -170 and min(control) > -20, "%s | %.1f, %.1f | %.1f, %.1f" % (name, *x, *control))
x = parts(*KEYS[2][1:], 1, 1, 1, 0.5)
line(x[1] > -170, "control, widths (0.7, 0.45), which no row with N = T has | %.1f, %.1f" % tuple(x))

print("2. key | log2 of the chance that a recentred key is too short: on the integers; on the grid | control, a floor at 0.95 of the mean")
worst = -999.0
for name, widths, counts in KEYS:
    x, y, control = parts(widths, counts, 100, 1, 0.999, 0.5), parts(widths, counts, 100, 64, 0.999, 0.5), parts(widths, counts, 100, 64, 0.999, 0.95)
    worst = max(worst, log2(sum(2 ** v for v in y)))
    line(max(x + y) < -171 and min(control) > -20, "%s | %.1f, %.1f; %.1f, %.1f | %.1f, %.1f" % (name, *x, *y, *control))


def odd(count, share, bias):
    p = 0.5 - bias
    return -count * (share * log2(share / p) + (1 - share) * log2((1 - share) / (1 - p)))


print("3. format | log2 of the chance that under a quarter of the values of a part are odd | control, at 0.48")
bias = 2 * sum(exp(-pi * pi * 8 ** 2 * k * k / 2) for k in (1, 3, 5))
for name, counts in (("65", (5, 6)), ("87", (7, 8))):
    x = [odd(256 * c, 0.25, bias) for c in counts]
    worst = log2(2 ** worst + sum(2 ** v for v in x))
    line(max(x) < -240 and odd(256 * counts[1], 0.48, bias) > -20, "%s | %.1f, %.1f | %.1f" % (name, *x, odd(256 * counts[1], 0.48, bias)))
line(worst < -170, "both tests of a dealer on the grid, on both parts: 2^%.1f; bias of a parity under 2^%.0f" % (worst, log2(bias)))
print("all bounds and controls hold" if ok else "a check failed")
