"""A run for proofs/lower-bounds/leak-picked.md, section 4: the polytope under the standard's hints shrinks to a segment.

Run:  python3 leak-segment.py              plays 2^21 attempts that pass the test on z, and checks the result
      python3 leak-segment.py --controls   plays 2^18 attempts; the check must then fail

The commitment is uniform and independent (the ideal distribution), at the sizes of ML-DSA-65. A signature is released exactly
when no coefficient changes its cell and at most 55 hints are set. The run draws only the inequalities of one polynomial that
lie within 30 of an edge at t0, since further ones only shrink the polytope. Points are written as t0 less an offset, so the
ends of the segment are the offsets 0 and s2. Two linear programs give the ends along a direction: first a random one, then
the difference of the last two ends. All arithmetic is floating point.
"""
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

CONTROLS = "--controls" in sys.argv
TAU, G2, NEAR, ATTEMPTS = 49, 261888, 30, 2 ** (18 if CONTROLS else 21)
rng = np.random.default_rng(1)


def times(polys):
    wide = np.concatenate([-polys, polys], axis=1)
    return np.stack([wide[:, 256 - e:512 - e].ravel() for e in range(256)]).astype(float)


s2, t0 = rng.integers(-4, 5, (6, 256)), rng.integers(-4095, 4097, (6, 256))
by_s2, by_t0, rows, room = times(s2), times(t0), [], []
events = rng.poisson(ATTEMPTS * 256 * (NEAR + 1) / G2)
for start in range(0, events, 5000):
    n = min(5000, events - start)
    c, each = np.zeros((n, 256)), np.arange(n)
    np.put_along_axis(c, np.argsort(rng.random((n, 256)), axis=1)[:, :TAU], rng.choice([-1.0, 1.0], (n, TAU)), axis=1)
    small, large = c @ by_s2, c @ by_t0
    place, side, depth = rng.integers(0, 256, n), rng.choice([-1, 1], n), rng.integers(0, NEAR + 1, n)
    u = rng.uniform(-G2, G2, (n, 1536)) - small
    moved, hint = np.abs(u) > G2, np.abs(u + large) > G2
    moved[each, place], hint[each, place] = depth < side * small[each, place], side * large[each, place] > depth
    for i in np.flatnonzero(~moved.any(axis=1) & (hint.sum(axis=1) <= 55)):
        back = place[i] - np.arange(256)
        rows.append(side[i] * np.where(back >= 0, 1, -1) * c[i][back % 256])
        room.append(depth[i])
rows, room = np.array(rows), np.array(room, float)


def end(direction):
    active = np.argsort(room, kind="stable")[:1500].tolist()
    while True:
        x = linprog(-direction, A_ub=csr_matrix(rows[active]), b_ub=room[active], bounds=(-9000, 9000), method="highs").x
        over, known = rows @ x - room, set(active)
        new = [i for i in np.argsort(-over)[:1500] if over[i] > 1e-4 and i not in known]
        if not new:
            return x
        active += new


direction = rng.normal(size=256)
for _ in range(3):
    ends = end(direction), end(-direction)
    direction = ends[0] - ends[1]
found = any(np.array_equal(np.rint(a), s2[0]) and not np.rint(b).any() for a, b in (ends, ends[::-1]))
print(f"{ATTEMPTS} attempts that pass the test on z, {len(room)} inequalities")
print(("ok   " if found else "FAIL ") + "the two rounded ends are t0 and t0 - s2, on one polynomial")
sys.exit(0 if found != CONTROLS else 1)
