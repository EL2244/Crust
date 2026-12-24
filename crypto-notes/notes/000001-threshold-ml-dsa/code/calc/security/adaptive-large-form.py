"""The engine for large groups under falls: false points that pass the test of form on many coins (proofs/seed-engine-large-adaptive.md, sections 7 and 8).

Run: python3 adaptive-large-form.py        (a few seconds)
The test lists y = b + g x for a blind b, a wire x and a coin g, and a holder passes if the points of the holders that stay lie on one polynomial of degree d.
The adversary hands out the points of b and x before g shows. It picks sets of M - f - 1 holders on which both fit. Each further holder then fits for one value of g.
After g has shown it corrupts the f holders outside such a set. The gain is the count of coins on which M - f holders pass although x does not fit on them.
One prime field stands for the ring of the test, and there is one wire. Among 10 and 13 all sets of M - f holders are searched.
"""
import sys
from itertools import combinations
from math import log2

import numpy as np

import _mldsa65 as M

Q, rng, bad = M.Q, np.random.default_rng(1), []


def check(text, holds):
    print("ok  " if holds else "FAIL", text, flush=True)
    if not holds: bad.append(text)


def syndrome(J, d, n):
    """Rows that are zero on a vector exactly if its points at J have degree d at most."""
    dual = [pow(int(np.prod([a - b for b in J if b != a], dtype=object)), -1, Q) for a in J]
    out = np.zeros((len(J) - d - 1, n), np.int64)
    for i in range(len(out)): out[i, list(J)] = [w * pow(a + 1, i, Q) % Q for a, w in zip(J, dual)]
    return out


def times(A, v): return (A * v % Q).sum(1) % Q


def drawn(A):
    """A uniform vector in the kernel of A."""
    A, free, r = A.copy(), [], 0
    for c in range(A.shape[1]):
        rows = np.flatnonzero(A[r:, c])
        if not len(rows): free.append(c); continue
        A[[r, r + rows[0]]] = A[[r + rows[0], r]]; A[r] = A[r] * pow(int(A[r, c]), -1, Q) % Q
        t = A[:, c].copy(); t[r] = 0; A = (A - t[:, None] * A[r]) % Q; r += 1
    v = np.zeros(A.shape[1], np.int64); v[free] = rng.integers(0, Q, len(free))
    v[[c for c in range(len(v)) if c not in free]] = -times(A[:r], v) % Q
    return v


def coins(b, x, sets, d):
    """For each set of holders that stay, the coins on which it passes while x does not fit."""
    out = []
    for J in sets:
        S = syndrome(J, d, len(b)); u, v = times(S, b), times(S, x)
        if v.any():
            i = np.flatnonzero(v)[0]; g = -u[i] * pow(int(v[i]), -1, Q) % Q
            if not ((u + g * v) % Q).any(): out.append(int(g))
    return out


for n, f, d in ((10, 3, 4), (13, 4, 6), (25, 8, 12), (100, 33, 49)):
    count, best = (n - d - 3) // (n - f - d - 2), (0,)
    for turn in range(40 if n < 20 else 3):
        order = rng.permutation(n)      # each set leaves out the next f + 1 holders of a cycle
        picked = [tuple(sorted(map(int, np.roll(order, -i * (f + 1))[f + 1:]))) for i in range(count)]
        if turn > 2: picked = [tuple(sorted(map(int, rng.permutation(n)[f + 1:]))) for _ in range(count)]      # among 10 and 13 other choices are tried too
        A = np.concatenate([syndrome(K, d, n) for K in picked]); b, x = drawn(A), drawn(A)
        sets = list(combinations(range(n), n - f)) if n < 20 else [tuple(sorted(K + (v,))) for K in picked for v in range(n) if v not in K]
        best = max(best, (len(set(coins(b, x, sets, d))), b, x, sets), key=lambda t: t[0])
    check("%d holders, %d falls, degree %d: %d sets that fit give %d coins, %.1f bits" % (n, f, d, count, best[0], log2(best[0])), best[0] >= count * (f + 1))
    fixed = max(len(coins(best[1], best[2], [J], d)) for J in best[3])
    loose = len(set(coins(rng.integers(0, Q, n), rng.integers(0, Q, n), best[3], d)))
    check("control: holders that fall are fixed before the coin: %d coin; points at random: %d" % (fixed, loose), fixed == 1 and loose == 0)
sys.exit(bool(bad))
