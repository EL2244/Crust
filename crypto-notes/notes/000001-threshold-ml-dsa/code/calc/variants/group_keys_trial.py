#!/usr/bin/env python3
"""Which lists of test sets show a lone author of false points (proofs/glaze-group-keys.md, limit 1; specs/glaze-keygen.md, version 3).
Run: python3 group_keys_trial.py   (under a minute)

By step 7 the T - 1 parties after a dealer derive their points, and it sends the other N - T. So an author has N - T free offsets,
and a set without it signs just when the offsets of its members cancel under their Lagrange weights. For a list of sets and each
author, the script counts the dimensions of offsets that pass all listed sets without the author, modulo q and modulo p'. At 0 each
false point shows. The lists: the N cyclic runs of T parties; the fewest sets that leave out N - T neighbours each and so leave out
each party; and 200 lists of N random sets, one without each party. A play on shares of one coefficient checks the count: an offset
from the kernel passes each listed set and stops another set. Control: with one cyclic run left out, N - T authors pass.
"""
import random
from math import sqrt

MODULI, LISTS, rng = (("q", 8380417), ("p'", 2 ** 20 - 3)), 200, random.Random(1)


def weights(s, p):
    """The Lagrange weights at 0 on the points j + 1 of the set."""
    out = {}
    for i in s:
        top = low = 1
        for j in s - {i}:
            top, low = top * (j + 1) % p, low * (j - i) % p
        out[i] = top * pow(low, -1, p) % p
    return out


def kernel(rows, width, p):
    """A basis of the vectors that all rows send to zero."""
    rows, pivots = [r[:] for r in rows], []
    for c in range(width):
        at = next((a for a in range(len(pivots), len(rows)) if rows[a][c]), None)
        if at is not None:
            r = len(pivots)
            rows[r], rows[at] = rows[at], rows[r]
            rows[r] = [x * pow(rows[r][c], -1, p) % p for x in rows[r]]
            rows = [x if a == r else [(u - x[c] * v) % p for u, v in zip(x, rows[r])] for a, x in enumerate(rows)]
            pivots.append(c)
    free = [c for c in range(width) if c not in pivots]
    return [[1 if c == f else -rows[pivots.index(c)][f] % p if c in pivots else 0 for c in range(width)] for f in free]


def passing(sets, t, n, p):
    """For each author, its receivers and the offsets that pass."""
    w, sent = [weights(s, p) for s in sets], lambda c: [(c + k) % n for k in range(t, n)]
    return [(sent(c), kernel([[x.get(j, 0) for j in sent(c)] for x in w if c not in x], n - t, p)) for c in range(n)]


def play(sets, author, sent, offsets, t, n, p):
    """Whether the false shares give the key on each listed set without the author, and on each of 300 random sets without it."""
    f = [rng.randrange(p) for _ in range(t)]
    share = [(sum(a * (j + 1) ** k for k, a in enumerate(f)) + dict(zip(sent, offsets)).get(j, 0)) % p for j in range(n)]
    signs = lambda s: sum(x * share[j] for j, x in weights(s, p).items()) % p == f[0]
    others = [set(rng.sample([j for j in range(n) if j != author], t)) for _ in range(300)]
    return all(signs(s) for s in sets if author not in s), all(map(signs, others))


ok = True
print("T of N, modulus | free dimensions over authors: cyclic runs | sets that leave out neighbours: count, least, most"
      " | 200 random lists: share of authors that pass, standard error | play: all listed sets sign, all of 300 other sets sign | control")
for t, n in ((7, 10), (13, 19), (17, 25)):
    cyclic = [{(i + k) % n for k in range(t)} for i in range(n)]
    few = [set(range(n)) - {(i + k) % n for k in range(n - t)} for i in range(0, n, n - t)]
    for name, p in MODULI:
        most = max(len(k) for _, k in passing(cyclic, t, n, p))
        blocks = passing(few, t, n, p)
        sizes, shares = [len(k) for _, k in blocks], []
        for _ in range(LISTS):
            sets = [set(rng.sample([j for j in range(n) if j != i], t)) for i in range(n)]
            shares.append(sum(len(k) > 0 for _, k in passing(sets, t, n, p)) / n)
        mean = sum(shares) / LISTS
        error = sqrt(sum((x - mean) ** 2 for x in shares) / LISTS / (LISTS - 1))
        played = [play(few, c, sent, k[0], t, n, p) for c, (sent, k) in enumerate(blocks)]
        control = sum(len(k) > 0 for _, k in passing(cyclic[1:], t, n, p))
        ok = ok and most == 0 and min(sizes) > 0 and mean > 0 and set(played) == {(True, False)} and control == n - t
        print("%d of %d, %s | %d | %d, %d, %d | %.3f, %.3f | %s, %s | %d" % (
            t, n, name, most, len(few), min(sizes), max(sizes), mean, error, all(x for x, _ in played), any(y for _, y in played), control))
print("all checks and controls hold" if ok else "A CHECK OR A CONTROL FAILS")
