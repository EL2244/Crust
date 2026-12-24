#!/usr/bin/env python3
"""Obstacle O1 of security/adaptive-attacks-unaided.md: how often lifted shares wrap, and whether they can be explained after their sum has shown.

Run: python3 adaptive-moulin-unaided-wraps.py
Part 1 counts wraps at two signers, at the sizes of ML-DSA-65. Real: the matrix, step 2 of Lift, rd and the shares of z (specs/moulin-signing.md,
section 4). Ideal: uniform shares, and a nonce and dithers from normal draws. The challenge is drawn alone, and no attempt is rejected.
Part 2 is exact, on one coordinate modulo a small q, with no dither and no share of s1. Three parties hold shares, and two of them fall in a random order.
The public value is the sum over the integers of the shares lifted to [0, q). A simulator holds shares of its own, which are bound, and opens a sum
that meets a fresh target modulo q before it learns the order. The view holds the sum and, for each party that falls, its share and its edges
of the zero-share. The adversary checks that the sum less the two lifted shares lies in [0, q).
  padded  a zero-share is added before the lift; the simulator takes lifted shares from a pool and sets the edges (proofs/adaptive-moulin-unaided.md, section 5)
  moved   no pad; party 0 carries the offset, which moves to the survivor (a control, which must differ)
  best    no pad; the simulator opens the number of wraps that fits the most survivors (a control, which must differ)
"""
import importlib
import itertools
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

sys.path.insert(1, str(Path(__file__).resolve().parent.parent / "moulin"))
S, D, K = (importlib.import_module(m) for m in ("_moulin", "_mldsa", "_pick"))
P, Q, SET, rng, due = S.P, S.Q, S.SETS["small"], np.random.default_rng(1), []


def lift(x, dither=True):
    scale, width = np.repeat(SET["lift"], (1280, 1536)), np.repeat([float(S.chain_variance(*d)) ** .5 for d in SET["dither"]], (1280, 1536))
    e = [int(a) + int(b) for a, b in zip(rng.normal(0, width), rng.integers(-64, 64, 2816))] if dither else [0] * 2816
    return np.array([(2 * (Q * (int(l) * int(v) % P) + d) + P) // (2 * P) % Q for l, v, d in zip(scale, x, e)])


A, s1 = D.Matrix(D.expand_a(rng.bytes(32))), rng.integers(-4, 5, 1280)
first = rng.integers(0, Q, 1280)
key, on_w, on_z = (first, (s1 - first) % Q), [], []
for _ in range(4):
    x, shares, c = np.rint(rng.normal(0, S.VAR ** .5, 2816)).astype(np.int64), rng.integers(0, P, (2, 2816)), D.sample_in_ball(rng.bytes(48))
    y, public = [lift(v) for v in shares], lift((x - shares.sum(0)) % P, False)
    times = lambda v: np.concatenate([D.rotations(a) @ c for a in v.reshape(-1, 256)])
    z = [(a[:1280] + times(b)) % Q for a, b in zip(y, key)]
    image = lambda a: K.rd((A.times(a[:1280]) + a[1280:]) % Q)
    nonce, w = D.centre(y[0] + y[1] + public, Q), image(y[0]) + image(y[1])
    for part, g, e in zip((slice(1280), slice(1280, None)), SET["g"], S.dither_width("small")):
        due.append(abs((nonce[part] - x[part] / (2 * g)).std() / (2 ** .5 * e) - 1) < .1)   # the shares add up to x/2g and two dithers
    due.append(np.abs(D.centre(w + image(public) - image(nonce % Q), 2**14)).max() <= 2 and ((z[0] + z[1] + public[:1280] - nonce[:1280] - times(s1)) % Q == 0).all())
    on_w.append(w >= 2**14)
    on_z.append((z[0] + z[1] >= Q).mean())
print("two signers: a wrap at %.2f of the %d coefficients of w in four attempts, and at %.2f to %.2f in each z" % (np.mean(on_w), np.size(on_w), min(on_z), max(on_z)))
print("two uniform values modulo m wrap with chance (m - 1)/2m: %.5f at 2^14, %.5f at q" % ((2**14 - 1) / 2**15, (Q - 1) / (2 * Q)))
due.append(abs(np.mean(on_w) - .5) < .02 and .45 < min(on_z) and max(on_z) < .55)

grid = lambda q, n: np.indices((q,) * n, np.int32).reshape(n, -1)
sign = lambda i, j: 1 if j > i else -1


def real(q, pad, a, b, h):
    g = grid(q, 6 if pad else 3)
    edge = lambda i, j: g[2 + i + j] if pad else 0
    total = sum((g[i] + sum(sign(i, j) * edge(i, j) for j in range(3) if j != i)) % q for i in range(3))
    return [total, g[a], g[b]] + ([edge(a, b), edge(a, h), edge(b, h)] if pad else [])


def padded(q, a, b, h):
    ga, gb, target, u, v, free = grid(q, 6)
    total = u + v + (target - u - v) % q
    j, k = (i for i in range(3) if i != a)                                      # at the first fall, both others are still honest
    edge = {j: free, k: sign(a, k) * (u - ga - sign(a, j) * free) % q}
    return [total, ga, gb, edge[b], edge[h], sign(b, h) * (v - gb - sign(b, a) * edge[b]) % q]


def bare(q, best, a, b, h):
    *g, target = grid(q, 4)
    fit = [r + (target - r) % q for r in (sum(g) - x for x in g)]               # the one sum that fits, for each survivor
    wraps = np.argmax([sum(f == target + k * q for f in fit) for k in range(3)], 0)
    return [target + q * wraps if best else fit[0], g[a], g[b]]


def fails(q, view, a, b, h):
    total, ga, gb, *edge = view
    if edge:
        ga, gb = (ga + sign(a, b) * edge[0] + sign(a, h) * edge[1]) % q, (gb + sign(b, a) * edge[0] + sign(b, h) * edge[2]) % q
    rest = total - ga - gb
    return Fraction(int(((rest < 0) | (rest >= q)).sum()), len(total))


def distance(q, x, y):
    law = [np.bincount(np.ravel_multi_index(v, (3 * q,) + (q,) * (len(v) - 1)), minlength=3 * q ** len(v)) for v in (x, y)]
    return Fraction(int(np.abs(law[0] * len(y[0]) - law[1] * len(x[0])).sum()), 2 * len(x[0]) * len(y[0]))


for mode, q in (("padded", 11), ("moved", 11), ("best", 11), ("moved", 47), ("best", 47)):
    bad, far = {}, []
    for order in itertools.permutations(range(3)):
        true, made = real(q, mode == "padded", *order), padded(q, *order) if mode == "padded" else bare(q, mode == "best", *order)
        due.append(fails(q, true, *order) == 0)
        bad[order] = fails(q, made, *order)
        far.append(distance(q, true, made))
    by = [max(v for o, v in bad.items() if o[2] == h) for h in range(3)]
    third = Fraction(q * q - 1, 3 * q * q)
    due.append((max(far) == 0) == (mode == "padded") and sum(bad.values()) / 6 == dict(padded=0, moved=2 * third / 3, best=third / 2)[mode])
    due.append(mode != "moved" or by == [0, third, third])
    print("%-6s q = %d: the check fails with chance %.3f (%.3f, %.3f, %.3f if party 0, 1, 2 survives); distance from the real view %.3f"
          % (mode, q, sum(bad.values()) / 6, *by, sum(far) / 6))
print("with u = (q^2 - 1)/3q^2 these chances equal u whenever party 0 falls and 2u/3 over the orders for the move, and u/2 at best: near 1/3, 2/9 and 1/6")
print("pass" if all(due) else "FAIL")
sys.exit(not all(due))
