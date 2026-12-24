#!/usr/bin/env python3
"""Limit 2 of proofs/glaze-keygen.md: a count of the replays after which verdicts on the mean term of (K4) fix the hidden piece.
Run: python3 glaze_keygen_replay.py   (from code/calc/variants; needs numpy, scipy and numba; seconds)

A rest of the copied party is a.h + k + f + n: hidden values h that stay (the piece, and the noises of groups with other honest parties),
known values k that change with the seeds, known values f that stay, and a hidden noise n that is new. The mean term is a weighted square
norm, so its unknown part is 2 <a.h, k> plus noise. A verdict at a threshold with failure rate p is a one-bit measurement. It keeps the
share phi(z)^2 / p (1 - p) of the information, or 2 / pi at the median (Van Vleck and Middleton, 1966). A verdict is read on one rest, and
the count is the one at which the posterior deviation of the piece's second part falls to the error. A free threshold follows the estimate of h, so only
n blurs the verdict, and replays take the best split over the kinds of sets, by the honest parties in them. A fixed threshold and an even split stand beside it.
"""
from itertools import combinations
from math import pi, sqrt

import numpy as np
from scipy import optimize, stats

import _glaze_key_check as kc
import _glaze_key_rows as keys
import _glaze_rows as gr
from _block_keys_model import Line, variances

LINES = [Line(gr.Row(gr.F65, gr.WIDE, 5, 7, 5, 115000, 20250, 910, 0, 0, 10), 0), Line(gr.Row(gr.F65, gr.WIDE, 5, 7, 5, 112500, 24000, 798, 0, 0, 11), 45000),
         Line(gr.Row(gr.F87, (700, 450), 7, 10, 7, 97500, 23500, 343, 0, 0, 11), 50000)]


def rests(row):
    """Party 0 is copied and parties under m are honest. The priors of h, and for each kind of set a and the variances of k, f and n, over rho^2."""
    alpha, noise = keys.read(keys.ROWS[row.t, row.n])
    beta = kc.weights(row, False)
    left = {k: x / 2 ** kc.BITS / row.scale for k, x in kc.left(row, beta).items()}
    honest = set(range(row.m))
    draws = [(set(g) | {0}, float(alpha if size == row.m else noise[size - 1])) for size in range(1, row.m + 1) for g in combinations(range(1, row.n), size - 1)]
    hidden = sorted((d for d in draws if d[0] <= honest and len(d[0]) > 1), key=lambda d: -len(d[0]))
    out = []
    for inside in (set(c) for j in range(row.m) for c in combinations(range(1, row.m), j)):
        s = {0} | inside | set(range(row.m, row.m + row.t - 1 - len(inside)))
        w = lambda g: left[len(g & s)] if len(g) == row.m else beta[len(g), len(g & s) - 1] / 2 ** kc.BITS
        total = lambda test: sum(w(g) ** 2 * v for g, v in draws if test(g))
        out.append((np.array([w(g) for g, _ in hidden]), total(lambda g: g & honest == {0} != g), total(lambda g: len(g & honest) > 1 and g - honest), total(lambda g: g == {0})))
    return np.array([v for _, v in hidden]), out


def count(line, error, share, free=True):
    (v, shape), (prior, kinds), rho = variances(line), rests(line.row), [x / 1000 for x in line.row.widths]
    load = [rho[min(j, 1)] ** 2 / float(x) for j, x in enumerate(v)]
    size = sum(256 * k * (x / load[1]) ** 2 for k, x in zip(shape, load))
    info = [share * k / size / ((not free) * (a * a @ prior) * k + (a * a @ prior + k + f) * n + n * n / 2) * np.outer(a, a) for a, k, f, n in kinds]
    split = lambda z, x: np.linalg.inv(np.diag(1 / prior) + np.exp(x) * np.average(info, 0, z * z))[0, 0] * rho[1] ** 2
    even = np.ones(len(info))
    post = lambda x: np.exp(optimize.minimize(lambda z: np.log(split(z, x)), even).fun) if free else split(even, x)
    return np.exp(optimize.brentq(lambda x: post(x) - error ** 2, 0, 30, xtol=1e-4))


def control(free, d=40, runs=40000):
    """One-bit verdicts at the median on d coordinates: the error of the correlation estimate over the formula's."""
    rng = np.random.default_rng(1)
    h, k, n = rng.normal(size=d), rng.normal(size=(runs, d)), rng.normal(size=(runs, d))
    known = free * (h + 0.1 * rng.normal(size=d))
    x = ((h + k + n) ** 2 - k * k - 2 * known * k).sum(1)
    guess = known + np.sign(x - np.median(x)) @ k / runs * x.std() * sqrt(pi / 2) / 2
    return (guess - h).std() / sqrt(d * (3.5 - free) / (2 / pi) / runs)


if __name__ == "__main__":
    rare = lambda p: stats.norm.pdf(stats.norm.isf(p)) ** 2 / p / (1 - p)
    print("row | deviation of the piece | replays for an error of 1 and of 0.3: free threshold | fixed at the median, even split")
    for line in LINES:
        prior, kinds = rests(line.row)
        assert all(abs(a * a @ prior + k + f + n - kc.variance(line.row)) < 1e-9 for a, k, f, n in kinds)
        print("  %s%s | %.2f | %s" % (line.row.name, ", centred" if line.dev0 else "", sqrt(prior[0]) * line.row.widths[1] / 1000,
              " | ".join("; ".join("%.1e" % count(line, e, 2 / pi, free) for e in (1.0, 0.3)) for free in (True, False))))
    print("a verdict that fails with chance 10^-4 tells %.0f times less than one at the median" % (2 / pi / rare(1e-4)))
    print("control: a toy on 40 coordinates meets both formulas within a quarter:", all(0.75 < control(free) < 1.25 for free in (True, False)))
