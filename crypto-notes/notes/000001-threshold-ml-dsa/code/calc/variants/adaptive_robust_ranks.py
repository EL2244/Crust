"""Rank tests for proofs/adaptive-robust.md: the spans of hidden seeds in Theorem 1, and attack 1 of section 3.

Run: python3 adaptive_robust_ranks.py   (about two minutes)

Streams are ideal: each one that no fallen party reads is a free variable, so a list of messages is uniform if the map from these variables has full rank.
Part 1 takes Rand, Zero and Van of proofs/stateless.md, section 1, modulo q, on each set of fallen parties.
"""
import sys
from itertools import combinations
from math import comb

import numpy as np

Q, bad = 8380417, []


def check(text, ok):
    print("ok  " if ok else "FAIL", text, flush=True)
    bad.extend([] if ok else [text])


def rank(rows, p):
    m = np.array(rows, dtype=np.int64 if p < 2**31 else object)
    if m.size == 0:
        return 0
    m, r = (m.T if m.shape[0] > m.shape[1] else m) % p, 0
    for c in range(m.shape[1]):
        live = np.flatnonzero(m[r:, c])
        if len(live):
            m[[r, r + live[0]]] = m[[r + live[0], r]]
            m[r] = m[r] * pow(int(m[r, c]), -1, p) % p
            m[r + 1:] = (m[r + 1:] - np.outer(m[r + 1:, c], m[r])) % p
            r += 1
            if r == m.shape[0]:
                break
    return r


def basis(zeros, one, x, p):
    """At x, the polynomial that vanishes on zeros and is 1 at the point one."""
    top = low = 1
    for z in zeros:
        top, low = top * (x - z) % p, low * (one - z) % p
    return top * pow(low, -1, p) % p


print("1. Hidden seeds among N = 3f + 1, on each set C of c fallen parties. A seed is named by the f parties that lack it, and is hidden while these include C")


for f in (1, 2, 3, 4):
    N = 3 * f + 1
    points = range(N + 1)
    phi = {B: np.array([basis(B, 0, x, Q) for x in points]) for B in combinations(range(1, N + 1), f)}
    power = [np.array([pow(x, e, Q) for x in points]) for e in range(f + 1)]
    spans = lambda rows, zeros, dim: rank(rows, Q) == dim and not any(row[list(zeros)].any() for row in rows)
    for c in range(f + 1):
        good, new, van, fewer = np.zeros(4, int), set(), set(), 0
        for C in combinations(range(1, N + 1), c):
            hidden = [B for B in phi if set(C) <= set(B)]
            zero = lambda terms: [phi[B] * power[e] % Q for B in hidden for e in range(1, terms + 1)]
            vanish = lambda h: [phi[B] for B in hidden if h in B]
            good += [spans([phi[B] for B in hidden], C, f + 1 - c), spans(zero(f), (0, *C), 2 * f - c),
                     all(spans(vanish(h), (h, *C), f - c) for h in points[1:] if h not in C), all(spans(vanish(h), C, f + 1 - c) for h in C)]
            fewer += spans(zero(f - 1), (0, *C), 2 * f - c)
            for k in set(points[1:]) - set(C):      # the seeds that a fall of k shows, with a weight at k that is not zero
                new.add(sum(int(phi[B][k]) != 0 for B in hidden))
                van |= {sum(int(phi[B][k]) != 0 for B in hidden if h in B) for h in points[1:] if h != k and h not in C}
        text = f"f = {f}, c = {c}, {comb(N, c)} sets: ranks {f + 1 - c} for Rand, {2 * f - c} for Zero, {f - c} for Van_h with h outside C" + (f", {f + 1 - c} with h in C; " if c else "; ")
        if c < f:
            check(text + f"the next fall shows {new} new seeds, {van} of them in Van_h", all(good == comb(N, c)) and new == {comb(N - c - 1, f - c)} and min(van) > 0)
        else:
            check(text + f"one more read shows {new} of {len(hidden)} hidden seeds", all(good == comb(N, c)) and new == {len(hidden)})
        check(f"  control, Zero with f - 1 terms spans on {fewer} sets", fewer == 0)
sys.exit(1 if bad else 0)
