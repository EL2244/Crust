#!/usr/bin/env python3
"""What goes wrong without (B).  After seeing the sparse code, the adversary picks, among M rows that it knows, a set that fills
a set Z of slots.  A pass with these rows and one hidden row is then unsolvable exactly when the hidden row lies within Z.
We look for the least M at which a greedy search finds such a set in at least half of 20 codes, and test it by rank modulo 257."""

import random

p = 257


def rank(rows):
    rows, r = [x[:] for x in rows], 0
    for c in range(len(rows[0])):
        i = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if i is None:
            continue
        rows[r], rows[i] = rows[i], rows[r]
        inv = pow(rows[r][c], -1, p)
        for j in range(r + 1, len(rows)):
            f = rows[j][c] * inv % p
            if f:
                rows[j] = [(a - f * b) % p for a, b in zip(rows[j], rows[r])]
        r += 1
    return r


def row(G, rng):
    """One slot in each of eight bands, with a uniform unit: the code at one root of Y^16 - 2, for R much larger than the pass."""
    v = [0] * G
    for b in range(8):
        v[b * G // 8 + rng.randrange(G // 8)] = rng.randrange(1, p)
    return v


def search(known, G, g, rng):
    """Drop the slots used by the fewest rows, until g - 1 are left; succeed if the rows within them span all that they can."""
    for _ in range(30):
        Z, rows = set(range(G)), known
        while len(Z) > g - 1:
            use = {s: sum(1 for v in rows if v[s]) + rng.random() * 2 for s in Z}
            s = min(use, key=use.get)
            Z.discard(s)
            rows = [v for v in rows if not v[s]]
        if len(rows) >= g - 1 and rank(rows[: g - 1]) == g - 1:
            return Z, rows[: g - 1]
    return None


for G, g in (64, 56), (128, 120):
    for M in range(g, 400, 5):
        rng = random.Random(M)
        found = [f for f in (search([row(G, rng) for _ in range(M)], G, g, rng) for _ in range(20)) if f]
        if len(found) >= 10:
            break
    inside = wrong = 0
    for Z, rows in found:
        for _ in range(20):
            v = row(G, rng)
            a = all(s in Z for s in range(G) if v[s])
            inside += a
            wrong += a != (rank(rows + [v]) < g)
    print(
        'pass of %d in %d slots: %d known rows suffice in %d of 20 codes; the hidden row lies in Z in %d of %d trials, and unsolvability differs from that in %d'
        % (g, G, M, len(found), inside, 20 * len(found), wrong)
    )
