"""Frazil for large groups with absent holders: turns of degree f' beside a low mu (proofs/tables-large-absent.md, section 2), on points modulo q.

Run:  python3 attacks-tables-absent-turns.py   (seconds)

Turns have degree f' and zeros in the slots that hold no value, as key generation with all holders gives them, while mu has the lower degree
f + kappa_z - 1. A release shows the points of mu + c s1 at all signers, and the f cheaters hold their points of mu. Then each empty slot gives one
equation on c s1 for each bundle, and the counts are those of linear algebra alone. The control has turns of the low degree. Key, batches and the test are ideal, and all releases are honest.
"""
import sys
from math import prod

import numpy as np

Q, rng = 8380417, np.random.default_rng(3)
through = lambda nodes, at: np.array([[prod((x - b) * pow(a - b, -1, Q) for b in nodes if b != a) % Q for a in nodes] for x in at], np.int64)
dot = lambda m, v: sum(m[:, i:i + 1] * v[i] % Q for i in range(len(v))) % Q      # m times the rows of v


def rotation(c):
    """The matrix of the product with c modulo X^256 + 1."""
    at = np.arange(256)[:, None] - np.arange(256)
    return np.where(at >= 0, 1, -1) * c[at % 256]


def solve(m, b):
    w, n, r = np.concatenate([m, b], 1) % Q, m.shape[1], 0
    for c in range(n):
        at = np.flatnonzero(w[r:, c])
        if not len(at):
            return None
        w[[r, r + at[0]]] = w[[r + at[0], r]]
        w[r] = w[r] * pow(int(w[r, c]), -1, Q) % Q
        col = w[:, c].copy()
        col[r] = 0
        w, r = (w - col[:, None] * w[r]) % Q, r + 1
        if r == len(w) < n:
            return None
    return w[:n, n:]


def play(f, T, slots, used, low, releases):
    """Whether these releases give all five polynomials of s1."""
    at, C, S, each = [-s % Q for s in range(slots)], list(range(1, f + 1)), list(range(1, T + 1)), 256 // used
    s = rng.integers(-4, 5, (256, 5))
    drawn = lambda rows: rng.integers(0, Q, (rows, each * 5))
    held = at[:used] if low else at
    deal = lambda x: dot(through(held + C, S), np.concatenate([x.reshape(each, used, 5).transpose(1, 0, 2).reshape(used, -1) % Q, 0 * drawn(len(held) - used), drawn(f)]))
    turns = [deal(rotation(np.eye(256, dtype=np.int64)[t]) @ s).reshape(T, each, 5) for t in range(used)]
    read, low_at, rows, sides = through(S[:f + slots], at), through(at[:used] + C, at[used:]), [], []
    for _ in range(releases):
        c = np.zeros(256, np.int64)
        c[rng.choice(256, 49, replace=False)] = rng.choice((-1, 1), 49)
        mu = dot(through(at[:used] + C, S), drawn(used + f))
        moved = lambda x, e: np.concatenate([-x[:, each - e:], x[:, :each - e]], 1)
        z = (mu + sum(c[e] * moved(turns[e % used], e // used) for e in np.flatnonzero(c)).reshape(T, -1)) % Q      # what the signers send
        values = dot(read, z[:f + slots])
        for i in range(slots - used):
            rows.append(dot(low_at[i:i + 1, :used], rotation(c).reshape(each, used, 256).transpose(1, 0, 2).reshape(used, -1) % Q).reshape(each, 256))
            sides.append((dot(low_at[i:i + 1], np.concatenate([values[:used], mu[:f]])) - values[used + i]).reshape(each, 5) % Q)
    got = solve(np.concatenate(rows), np.concatenate(sides))
    return got is not None and bool((got == s % Q).all())


bad = False
for N, f, T, slots, used in ((25, 8, 17, 5, 4), (50, 16, 34, 9, 8), (100, 33, 67, 17, 16)):
    n = used // (slots - used)
    x = [play(f, T, slots, used, False, n), play(f, T, slots, used, True, n + 1)]
    print(("ok   " if x == [True, False] else "FAIL ") + f"{T} of {N}: s1 from {n} releases {x[0]}; control, low turns, from {n + 1} {x[1]}", flush=True)
    bad |= x != [True, False]
sys.exit(1 if bad else 0)
