#!/usr/bin/env python3
"""Which noise covers the arcs of Graupel's maps by shifts and dilations (security/generator.md, Limits of the method).

Run: python3 code/calc/security/generator-cover.py   (standard library; seconds)
A cover of L places is a mixture of copies z + d e of the noise e, for starts z and steps d, that is uniform on these places.
Steps are integers, since a progression modulo 769 that stays in an arc of under 385 residues has equal steps over the integers.
The simplex method runs in fractions, so each verdict is exact. The maps are those of graupel/core/reference.
The last part plays the planting step of Theorem 2 with such covers on a small prime, by full enumeration.
"""
import runpy
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import exp
from pathlib import Path

par = runpy.run_path(str(Path(__file__).resolve().parents[2] / "graupel/core/reference/params.py"))
P, T = par["P"], par["TUNED"]
BELL = [F(1, 4), F(2, 4), F(1, 4)]


def mixture(dist, weights):
    out = Counter()
    for (z, d), w in weights.items():
        for e, m in enumerate(dist):
            out[z + d * e] += w * m
    return out


def cover(dist, L, dilate=True):
    """Weights on (start, step) of a cover of L places, or None if there is none. Negative steps mirror the noise."""
    steps = [d for d in range(1 - L, L) if d and (dilate or abs(d) == 1)]
    cols = [(z, d) for d in steps for z in range(L) if 0 <= z + d * (len(dist) - 1) < L]
    mass = [mixture(dist, {c: 1}) for c in cols]
    rows = [[m[x] for m in mass] + [F(1, L)] for x in range(L)]
    basis = [None] * L                                             # None stands for the row's artificial variable
    while True:
        gain = [sum(r[j] for r, b in zip(rows, basis) if b is None) for j in range(len(cols) + 1)]
        j = next((j for j in range(len(cols)) if gain[j] > 0), None)
        if j is None:
            return None if gain[-1] else {cols[b]: r[-1] for r, b in zip(rows, basis) if b is not None and r[-1]}
        i = min((i for i in range(L) if rows[i][j] > 0), key=lambda i: (rows[i][-1] / rows[i][j], -1 if basis[i] is None else basis[i]))
        rows[i] = [x / rows[i][j] for x in rows[i]]
        rows = [r if k == i or not r[j] else [x - r[j] * y for x, y in zip(r, rows[i])] for k, r in enumerate(rows)]
        basis[i] = j


uniform = lambda dist, weights, L: +mixture(dist, weights) == {x: F(1, L) for x in range(L)}
short = {L: cover(BELL, L) for L in range(3, 14)}
assert all(uniform(BELL, w, L) for L, w in short.items() if w)
print("(1, 2, 1)/4 covers the lengths", [L for L in short if short[L]], "and none of", [L for L in short if not short[L]])
for L in range(7, 14):
    print("  %d places, weights on (start, step):" % L, ", ".join("(%d, %d) %s" % (z, abs(d), w) for (z, d), w in sorted(((min(z, z + 2 * d), d), w) for (z, d), w in short[L].items())))


def joined(L):
    """A cover of L >= 7 places from pieces of 7 places and one piece of 7 to 13."""
    pieces, out = [7] * (L // 7 - 1) + [7 + L % 7], Counter()
    for k, n in enumerate(pieces):
        for (z, d), w in short[n].items():
            out[7 * k + z, d] += w * F(n, L)
    return out


def step(t):
    run = [0] * 17 + [v for w, v in zip(T["step%d_widths" % t], T["step%d_values" % t]) for _ in range(w)]
    return lambda y: run[abs(y)] * (1 if y > 0 else -1)


def arcs(f):
    """Lengths of the runs of equal values around the circle of residues."""
    v = [f(y) for y in range(-(P // 2), P // 2 + 1)]
    edges = [i for i in range(P) if v[i] != v[i - 1]]
    return [(b - a) % P for a, b in zip(edges, edges[1:] + edges[:1])]


numbered = lambda t: list(T["step%d_widths" % t]) * 2 + [33]
lengths = {"step_0": arcs(step(0)), "step_1": arcs(step(1)), "quarters": arcs(lambda y: max(abs(y) - 1, 0) // 96), "runs of step_0": numbered(0), "runs of step_1": numbered(1)}
for name, l in lengths.items():
    assert sum(l) == P and all(uniform(BELL, joined(L), L) for L in l)
    print("%s: %d arcs of %d to %d residues, each covered exactly" % (name, len(l), min(l), max(l)))
assert not any(cover(BELL, L, dilate=False) for L in range(3, 41))
assert all(m[1] >= 2 * m[0] for z in range(P) for m in [mixture(BELL, {(z, 1): 1})]) and BELL == BELL[::-1]
print("control, shifts and the mirror alone: the solver finds no cover of 3 to 40 places, as it must be at any length, since each shift puts twice the mass of the first place or more on the second")
ramp = [F(2 * (16 - i), 16 * 17) for i in range(16)]
assert all(uniform(ramp, cover(ramp, L, dilate=False), L) for L in range(16, 41))
print("the same solver on the ramp of Lemma 1, by shifts and the mirror: covers of 16 to 40 places")
print("uniform noise on 16 values, with dilations, covers among 16 to 48 places:", [L for L in range(16, 49) if cover([F(1, 16)] * 16, L)])
cut = lambda w: [x / sum(g) for g in [[F(exp(-(i - w // 2)**2 / (2 * 3.2**2))) for i in range(w)]] for x in g]
print("D_3.2 cut to 9 to 16 values, with dilations, covers 16 places at the widths:", [w for w in range(9, 17) if cover(cut(w), 16)])


def planted(q, parts, s, plant=False):
    """Distributions of (vector, arc) on LWE samples under s and on uniform samples, in dimension 1."""
    real, ideal = Counter(), Counter()
    for a, (j, (low, L)) in product(range(q), enumerate(parts)):
        for (z, d), w in joined(L).items():
            for out, samples in ((real, [(a * s + e, m) for e, m in enumerate(BELL)]), (ideal, [(b, F(1, q)) for b in range(q)])):
                for b, m in samples:
                    out[(low + z + (1 if plant else d) * b) % q, -(1 if plant else d) * a % q, j] += F(L, q * q) * w * m
    return +real, +ideal


def wanted(q, parts, s):
    arc = {(low + x) % q: j for j, (low, L) in enumerate(parts) for x in range(L)}
    return ({(t, a, arc[(t + a * s) % q]): F(1, q * q) for t in range(q) for a in range(q)},
            {(t, a, j): F(L, q**3) for t in range(q) for a in range(q) for j, (_, L) in enumerate(parts)})


parts = [(-3, 7), (4, 8), (12, 16)]
assert all(planted(31, parts, s) == wanted(31, parts, s) for s in range(31)) and planted(31, parts, 5, True)[0] != wanted(31, parts, 5)[0]
print("modulo 31, arcs of 7, 8 and 16: both distributions are exact for each secret; control, all steps read as 1: the first is off, as it must be")
