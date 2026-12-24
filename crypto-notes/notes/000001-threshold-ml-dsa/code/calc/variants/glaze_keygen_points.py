#!/usr/bin/env python3
"""Lambda_0 for the form of the five rounds that opens u_0 as points (proofs/glaze-keygen.md, Table B), at 17 of 25.
Run: python3 glaze_keygen_points.py   (under a minute; needs numpy, mpmath)

The groups of s among the m = 9 hidden parties bring c = C(m, s) noises of the least variance w = 100 rho^2 / c.
Formula: Lemma G (f) of proofs/glaze.md with c - 1 steps, each at the variance w / 2. By step: the same proof with the variance
w (j - 1) / j of step j. Exact: the largest |log-ratio| between the sum of c discrete Gaussians and one of variance c w, from a
convolution in integers, cut far under this value. The ratio reads the value modulo c only, so c / 2 values give it. Each is
summed over all coefficients.
Checks: at c = m the formula returns glaze_key.out and glaze_keygen_joined.out, and exact <= by step <= formula in each cell.
At three pairs (w, 9) the exact value is that of glaze_key.out. Control: one step at the variance w lies under it in each cell.
"""
import re
from functools import cache
from math import ceil, comb, sqrt
from pathlib import Path

import numpy as np
from mpmath import exp, fsum, log, mp, mpf, pi

from _glaze_key_rows import ALPHA_0

mp.prec = 800
M, SIZES, KEYS = 9, (1792, 2048), ((1000, 663), (700, 450), (1000, 1000))
ok = True


def step(v):
    """ln of the factor of one step whose normal density has the variance v."""
    theta = 2 * fsum(exp(-2 * pi * pi * v * x * x) for x in range(1, 40))
    return log((1 + theta) / (1 - theta))


@cache
def exact(w, c):
    half = ceil(sqrt(40 * w * w + 100 * w)) + 1  # a dropped term lies under exp(-2 pi^2 w - 50)
    one = np.array([int(exp(-mpf(x * x) / (2 * w)) * 2 ** 700) for x in range(-half, half + 1)], dtype=object)
    total = one
    for _ in range(c - 1):
        total = np.convolve(total, one) >> 700
    wide = [exp(-mpf(x * x) / (2 * c * w)) for x in range(-c * half, c * half + 1)]
    scale = fsum(wide) / int(total.sum())
    return max(abs(log(int(total[c * half + x]) * scale / wide[c * half + x])) for x in range(c // 2 + 1))


def cell(widths, c):
    """The three sums and the control, and the exact value on one coefficient of the first part."""
    w = [mpf(int(ALPHA_0)) * x * x / 10 ** 6 / c for x in widths]
    both = lambda f: sum(n * f(v) for n, v in zip(SIZES, w))
    return (both(lambda v: (c - 1) * step(v / 2)), both(lambda v: fsum(step(v * (j - 1) / j) for j in range(2, c + 1))),
            both(lambda v: exact(v, c)), both(step), exact(w[0], c))


print("key | s | noises | Lambda_0: formula; by step; exact | log2 of the exact log-ratio on a coefficient of the first part")
for widths in KEYS:
    for s in range(2, M):
        formula, by_step, true, control, first = cell(widths, comb(M, s))
        good = control < true <= by_step <= formula
        ok = ok and good
        print("%s(%g, %g) | %d | %d | %.3g; %.2g; %.2g | %.1f" % ("ok    " if good else "FAILS ", widths[0] / 1000, widths[1] / 1000, s, comb(M, s),
                                                             formula, by_step, true, log(first, 2)))
text = lambda name: Path(__file__).with_name(name).read_text()
printed = [float(re.search(pattern, text(name), re.M).group(1)) for name, pattern in (
    ("glaze_keygen_joined.out", r"87 \(1.0, 0.663\), 17 of 25 \| (-[\d.]+) \|"), ("glaze_keygen_joined.out", r"87 \(0.7, 0.45\), 17 of 25 \| (-[\d.]+) \|"),
    ("glaze_key.out", r"^87 \(1, 1\), 17 of 25 \| 9 \|.*\| (-[\d.]+) \| 682"), *(("glaze_key.out", r"^%s, 9 \| (-[\d.]+) \|" % w) for w in ("0.300", "4.884", "11.111")))]
found = [float(log(cell(widths, M)[0], 2)) for widths in KEYS] + [float(log(exact(w, M), 2)) for w in (mpf(3) / 10, mpf(663) ** 2 / 90000, mpf(100) / 9)]
ok = ok and all(abs(x - y) < 0.06 for x, y in zip(found, printed))
show = lambda x: "%.2f, %.2f, %.1f; %.1f, %.1f, %.1f" % tuple(x)
print("log2 of the formula at c = m; of the exact value at w = 0.3, 4.884 and 11.111: %s. Printed there: %s" % (show(found), show(printed)))
print("all checks and controls hold" if ok else "A CHECK OR A CONTROL FAILS")
