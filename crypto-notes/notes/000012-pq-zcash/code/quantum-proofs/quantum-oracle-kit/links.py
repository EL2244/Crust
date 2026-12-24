#!/usr/bin/env python3
"""Computes the norms that (C), (W), (F) and (F*) bound, on small blocks, and fails if one exceeds its bound."""

import itertools
import random
from math import sqrt

import numpy as np

rng = random.Random(1)


def query(masses, signs, real=False):
    """U = S O S on a cell whose basis is the empty state and then sets of values with these densities and phases.
    With real set, the line through the uniform state is removed (K9)."""
    a, phi = np.r_[-1, np.sqrt(masses)], np.r_[0, np.sqrt(masses)]
    S = np.eye(len(a)) - np.outer(a, a)
    return S @ np.diag(np.r_[1, signs]) @ S - real * np.outer(phi, phi)


def named_cell(p, names, parts, sign, real):
    """A cell in which each named digest has the given number of full values. All other values of one phase merge."""
    signs = [sign or rng.choice((1, -1)) for _ in range(names * parts)]
    each = p / parts
    return query([each] * len(signs) + [0.5 - each * signs.count(s) for s in (1, -1)], signs + [1, -1], real)


def whole_cell(bits):
    phase = rng.randrange(1, 2**bits)
    return query([2.0**-bits] * 2**bits, [(-1) ** bin(y & phase).count("1") for y in range(2**bits)])


def apply(factors, x):
    x = x.reshape([len(U) for U in factors])
    for i, U in enumerate(factors):
        x = np.moveaxis(np.tensordot(U, x, axes=(1, i)), 0, i)
    return x.reshape(-1)


def norm(factors, target, source, steps=60):
    """The norm of target U source for two diagonal projectors, by power iteration. U is self-adjoint."""
    if not target.any() or not source.any():
        return 0.0
    x = np.random.default_rng(1).normal(size=len(source)) * source
    for _ in range(steps):
        x = apply(factors, apply(factors, x / np.linalg.norm(x)) * target) * source
    return sqrt(np.linalg.norm(x))


def states(factors):
    return np.indices([len(U) for U in factors]).reshape(len(factors), -1)


def slots(log_p, k, digest, eligible, parts, sign, real):
    """Slot b seeks digest[b] among the cells eligible[b]. Returns the worst ratios to the bounds of (W) and (F)."""
    p, names = 2.0**-log_p, max(digest) + 1
    Us = [named_cell(p, names, parts, sign, real) for _ in range(k)]
    value = states(Us)
    Q, cells, patterns = np.ones(value.shape[1], bool), [], []
    for v, group in zip(digest, eligible):
        hit = np.array([(value[i] - 1) // parts == v for i in group])
        Q &= hit.sum(0) <= 1
        cell = np.where(hit.any(0), 1 + np.array(group)[hit.argmax(0)], 0)
        cells.append(cell)
        patterns.append(cell * 100 + np.where(cell > 0, value[np.maximum(cell - 1, 0), np.arange(len(cell))], 0))
    cells, patterns = np.array(cells), np.array(patterns)
    label = lambda rows: np.unique(rows, axis=1, return_inverse=True)[1].reshape(-1)
    some = lambda ids: np.array([rng.random() < 0.5 for _ in range(ids.max() + 1)])[ids]
    filled = (cells > 0).sum(0)
    any_sets = [filled % 2 == 1, filled > 0, filled == 0] + [some(label(patterns)) for _ in range(6)]
    full_sets = [filled == len(digest)] + [(filled == len(digest)) & some(label(cells)) for _ in range(6)]
    link = 3 * (1 + sqrt(6 * k * p)) ** 2 if real else 13
    w = max(norm(Us, G & Q, ~G & Q) for G in any_sets) / sum(sqrt(link * len(g) * p) for g in eligible)
    sigma = (3 if real else 6) * p * sum(map(len, eligible))
    f = max(norm(Us, G & Q, ~G & Q) for G in full_sets) / (sqrt(sigma) + sigma)
    return w, f


def walks(Us, eligible, Q):
    """m* and the norm in (F*). The walk names state 1, and after cell i state 2 + i. Step t admits eligible[t]."""
    k, value = len(Us), states(Us)
    most = max(sum(i in group for group in eligible) for i in range(k))
    found = []
    for path in itertools.permutations(range(k), len(eligible)):
        if all(i in eligible[t] for t, i in enumerate(path)):
            names = [1] + [2 + i for i in path[:-1]]
            found.append(Q & np.all([value[i] == v for i, v in zip(path, names)], axis=0))
    sets = [found] + [[B for B in found if rng.random() < 0.5] for _ in range(3)]
    return most, max(norm(Us, G, ~G & Q) for G in (np.any(s, axis=0) for s in sets if s))


def distinct(value, upto):
    """No two cells hold the same state among 1 to upto."""
    pairs = itertools.combinations(range(len(value)), 2)
    return np.all([(value[i] != value[j]) | (value[i] < 1) | (value[i] > upto) for i, j in pairs], axis=0)


print("(W) and (F): the largest norm found, divided by the bound")
SHAPES = {
    "one slot": (4, [0], [[0, 1, 2, 3]]),
    "disjoint": (4, [0, 1], [[0, 1], [2, 3]]),
    "disjoint, one digest": (4, [0, 0], [[0, 1], [2, 3]]),
    "shared cells": (4, [0, 1], [[0, 1, 2, 3], [0, 1, 2, 3]]),
    "shared cells and digest": (4, [0, 0], [[0, 1, 2], [1, 2, 3]]),
    "three slots": (5, [0, 1, 0], [[0, 1], [1, 2, 3], [3, 4]]),
    "a cell for each slot": (5, [0, 0, 0, 0, 0], [[0], [1], [2], [3], [4]]),
}
for log_p in (11, 24):
    for name, (k, digest, eligible) in SHAPES.items():
        (w, f), (w9, f9) = (
            np.max([slots(log_p, k, digest, eligible, 2, sign, real) for sign in (-1, 1, None)], axis=0)
            for real in (False, True)
        )
        assert max(w, f, w9, f9) <= 1
        print(f"p = 2^-{log_p} {name:24} (W) {w:.3f} (F) {f:.3f} | K9: (W) {w9:.3f} (F) {f9:.3f}", flush=True)

print("(F*): the same, with collisions forbidden on the values that walks can name")
for log_p in (11, 24):
    p = 2.0**-log_p
    for k, eligible in (
        (4, [[0, 1], [2, 3]]),
        (4, [[0, 1, 2, 3]] * 2),
        (4, [[0, 1, 2, 3]] * 3),
        (5, [[0, 1], [2, 3], [4]]),
    ):
        worst = [0, 0]
        for sign, real in itertools.product((-1, 1, None), (False, True)):
            Us = [named_cell(p, k + 1, 1, sign, real) for _ in range(k)]
            most, found = walks(Us, eligible, distinct(states(Us), k + 1))
            sigma = (3 if real else 6) * most * k * p
            worst[real] = max(worst[real], found / (sqrt(sigma) + sqrt(len(eligible)) * sigma))
        assert max(worst) <= 1
        print(f"p = 2^-{log_p} k {k} L {len(eligible)} m* {most} (F*) {worst[0]:.3f} | K9: {worst[1]:.3f}", flush=True)

print("(C) and (F*) on whole cells, with all collisions forbidden")
for bits, k, eligible in ((8, 2, [[0, 1]] * 2), (6, 3, [[0, 1], [2]]), (6, 3, [[0, 1, 2]] * 2)):
    p, Us = 2.0**-bits, [whole_cell(bits) for _ in range(k)]
    value = states(Us)
    Q = distinct(value, 2**bits)
    most, found = walks(Us, eligible, Q)
    sigma = 6 * most * k * p
    star = found / (sqrt(sigma) + sqrt(len(eligible)) * sigma)
    clean = Q & np.all(value != 1, axis=0)  # one unqueried entry, so T = k + 1
    c = norm(Us, ~clean, clean) ** 2 / (6 * k * p * (2 * k - 1))
    assert star <= 1 and c <= 1
    print(f"p = 2^-{bits} k {k} L {len(eligible)} m* {most} (F*) {star:.3f} (C) {c:.3f}", flush=True)
