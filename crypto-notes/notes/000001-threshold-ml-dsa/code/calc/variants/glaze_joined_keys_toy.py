"""Steps 3 and 4 of the sampler in section 5 of proofs/glaze-joined-keys.md against the true masses, on one coefficient.

Run: python3 glaze_joined_keys_toy.py   (under a minute)
Four parties at threshold 3: six pieces, an estimate for each party, a part of the centre noise for each party, and the sum of
all pieces and parts. Each of two falls shows a part and then pieces. True masses come from a sum over the integer points within
six deviations, which must meet the normal integral, and those of the sampler from a sum over a fine grid of its noisy copy Y.
The script prints the largest ratio of true to sampled mass over all orders of falls, at 40 points with pieces up to 6 and parts up to 3 in size,
beside the bound of Lemma 5 at these variances. The rounding of step 2, the class modulo 64 and the image are left out, and groups have one size.
Controls: a soft width near zero, parts that ignore the copy, one wider piece, and a sum that stops at pieces of size 6.
"""
import sys
from itertools import combinations, permutations
from math import comb

import numpy as np

N, L = 4, 6
HELD = list(combinations(range(N), 2))
P = np.array([[j in b for b in HELD] + [0] * N for j in range(N)], float)
TOTAL, ALL = np.array([1.0] * 6 + [0.0] * N), np.ones(6 + N)
phi = lambda x, var: np.exp(-x * x / (2 * var)) / np.sqrt(2 * np.pi * var)
rng, WIDE, GAPS = np.random.default_rng(3), np.arange(-60, 61), []


def given(mean, cov, row, value):
    gain = cov @ row / (row @ cov @ row)
    return mean + gain * (value - row @ mean), cov - np.outer(gain, row @ cov)


def start(v, w, y, e):
    cov = np.linalg.inv(np.diag(1 / v) + P.T @ P / w)
    return given(cov @ P.T @ y / w, cov, ALL, e)


def plan(order):
    """The steps of the falls: a part, then the new pieces."""
    out, seen = [], set()
    for i in order:
        new = [k for k, b in enumerate(HELD) if i in b and k not in seen]
        seen |= set(new)
        out += [[6 + i], new]
    return out


def spreads(v, w, order):
    mean, cov = start(v, w, np.zeros(N), 0)
    out = [TOTAL @ cov @ TOTAL]
    for step in plan(order):
        for k in step:
            mean, cov = given(mean, cov, np.eye(10)[k], 0)
        out.append(TOTAL @ cov @ TOTAL)
    return out


def sampled(v, w, y, e, order, x, chi, var, blind):
    copy = np.arange(-30, 30, min(0.05, chi ** 0.5 / 4))
    mean, cov = start(v, w, y, e)
    first, weight = TOTAL @ mean, phi(copy, var[0] - var[-1] + chi) * (copy[1] - copy[0])
    for j, step in enumerate(plan(order)):
        row, s = np.isin(np.arange(10), step) * 1.0, np.arange(-40, 41)
        slope, centre, own = row @ cov @ TOTAL / (row @ cov @ row), row @ mean, row @ cov @ row
        moved = TOTAL @ mean - first + slope * (s[:, None] - centre)
        kernel = phi(s[:, None] - centre, own) * (1 + 0 * copy if blind and j % 2 == 0 else phi(copy - moved, var[j + 1] - var[-1] + chi))
        weight = weight * kernel[int(row @ x) + 40] / np.maximum(kernel.sum(axis=0), 1e-300)
        mean, cov = given(mean, cov, row, row @ x)
        for k in step[:-1]:
            weight = weight * phi(x[k] - mean[k], cov[k, k]) / phi(WIDE - mean[k], cov[k, k]).sum()
            mean, cov = given(mean, cov, np.eye(10)[k], x[k])
    return weight @ phi(TOTAL @ x - first - copy, var[-1] - chi)  # the density of the planted sum; its rounding is left out


def weigh(v, w, y, e, four, ranges):
    """The weight of the pieces given the estimates, alone and with four parts that complete the sum."""
    grid = np.meshgrid(*ranges, indexing="ij", sparse=True)
    mass = np.exp(-sum(a * a / (2 * b) for a, b in zip(grid, v)) - sum((y[j] - sum(grid[k] for k in range(6) if P[j, k])) ** 2 for j in range(N)) / (2 * w))
    return mass, mass * four[int(e) + 240 - sum(grid)]


def integral(v, w, y, e):
    """The same total weight with real normal pieces and parts."""
    a, Q = v[6:].sum(), P[:, :6]
    theta, b = np.diag(1 / v[:6]) + Q.T @ Q / w + 1 / a, Q.T @ y / w + e / a
    return (2 * np.pi) ** 3 / np.linalg.det(theta) ** 0.5 * np.exp(b @ np.linalg.solve(theta, b) / 2 - y @ y / (2 * w)) * phi(e, a)


def worst(v, w, chi, blind=False, orders=None, fixed=None):
    true = np.round(rng.standard_normal(10) * v ** 0.5)
    y, e = np.round(P @ true + rng.standard_normal(N) * w ** 0.5), true.sum()
    one = phi(WIDE, v[6])
    two = np.convolve(one, one)
    four, far = np.convolve(two, two), [np.arange(-r, r + 1) for r in (6 * v[:6] ** 0.5).astype(int)]
    out, norm = 0, sum(weigh(v, w, y, e, four, [[a], [b]] + far[2:])[1].sum() for a in far[0] for b in far[1])
    mass, joint = weigh(v, w, y, e, four, [np.arange(-L, L + 1)] * 6)
    joint, cut = joint.ravel(), joint.sum()
    GAPS.append((abs(norm / integral(v, w, y, e) - 1), 1 - cut / integral(v, w, y, e)))
    picks = np.concatenate([rng.choice(joint.size, 30, p=joint / cut), rng.choice(np.flatnonzero((joint > 1e-11 * cut) & (joint < 1e-9 * cut)), 10)])
    for order in orders or permutations(range(N), 2):
        var = spreads(v if fixed is None else fixed, w, order if fixed is None else (0, 1))
        for p in picks:
            pieces = np.array(np.unravel_index(p, mass.shape)) - L
            a, b = rng.integers(-3, 4, 2)
            x = np.concatenate([pieces, np.zeros(N)])
            x[6 + order[0]], x[6 + order[1]] = a, b
            real = mass.ravel()[p] * one[a + 60] * one[b + 60] * two[int(e - pieces.sum() - a - b) + 120] / norm
            out = max(out, real / sampled(v, w, y, e, order, x, chi, var, blind))
    return out


def lemma(v, w, chi):
    """The variances of Lemma 4 by stage, and the sum of Lemma 5 without the two terms of the rounding, from the closed forms at m = 2."""
    theta = lambda x: 2 * sum(np.exp(-2 * np.pi ** 2 * x * j * j) for j in range(1, 400))
    stages = [(0, 4 * v[6]), (0, 3 * v[6]), (1, 3 * v[6]), (1, 2 * v[6]), (2, 2 * v[6])]  # parties that have shown pieces, and the variance of the hidden centre noise
    var = [1 / (1 / (comb(N - k, 2) * v[0]) + 4 / ((N - k) * w) + 1 / a) for k, a in stages]
    W = [x - var[-1] + chi for x in var]
    ell = [-x / a if j % 2 else 1 - x * (2 / ((N - k) * w) + 1 / a) for j, (x, (k, a)) in enumerate(zip(var, stages))]
    return var, 4 * (comb(N, 2) + N) * theta(min(var[-1], v[6]) / 2) + sum(theta((W[j - 1] - W[j]) * W[j] / (ell[j] ** 2 * W[j - 1])) for j in range(1, 5))


if __name__ == "__main__":
    v, w = np.array([3.0] * 6 + [4.0] * N), 30.0
    best = worst(v, w, 0.5)
    near, blind = worst(v, w, 0.002, orders=[(0, 1)]), worst(v, w, 0.5, blind=True, orders=[(0, 1)])
    wider = worst(v * np.array([1, 1, 1, 1, 1, 3] + [1] * N), w, 0.5, orders=[(0, 1), (3, 2)], fixed=v)
    wide, narrow = np.array(GAPS).T
    print("total weight against the normal integral, four runs: largest gap %.0e; control, pieces up to 6: gaps %.1e to %.1e" % (wide.max(), narrow.min(), narrow.max()))
    (var, bound), loose = lemma(v, w, 0.5), lemma(v, w, 0.002)[1]
    same = max(abs(np.array(spreads(v, w, order)) / var - 1).max() for order in permutations(range(N), 2)) < 1e-12
    print("variances of the hidden sum by stage: %s; the closed form of Lemma 4 gives them in all 12 orders: %s" % (", ".join("%.3f" % x for x in var), same))
    print("largest ratio of true to sampled mass over 12 orders: 1 + %.0e; the bound of Lemma 5: 1 + %.0e" % (best - 1, np.expm1(bound)))
    print("controls: soft width 0.002: %.3f, under its bound of %.1f; parts that ignore the copy: %.1f; one piece with three times the variance: %.1f" % (near, np.exp(loose), blind, wider))
    good = wide.max() < 1e-9 < narrow.min() and same and abs(best - 1) <= np.expm1(bound) < 1e-4 and 1.01 < near < np.exp(loose) and min(blind, wider) > 1.3
    print("all checks and controls hold" if good else "failed")
    sys.exit(not good)
