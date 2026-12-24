"""Two checks behind Proposition 4' of proofs/seed-engine.md, on cores with the hash left alone.

Run:  python3 seed_plain_toy.py

1. A request that carries a joint mask m0 in the role of a nonce opens m0 + 8 c s1. Nine divides m0, so one opening gives s1.
2. Modulo 13, over all cases: the view of a spoiled batch on dealt values against its simulation, for one place, one trit with a spare
   and one exact sum whose reply is named before its dealer has entered.
"""
import sys
from collections import Counter
from fractions import Fraction
from itertools import product

import numpy as np

Q, rng, bad = 8380417, np.random.default_rng(5), []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def times(c):
    """The matrix of multiplication by c modulo X^256 + 1."""
    cols = [np.roll(c, i) * np.where(np.arange(256) < i, -1, 1) for i in range(256)]
    return np.array(cols).T


def solve3(m, b):
    a = np.concatenate([m % 3, b % 3], axis=1)
    for i in range(256):
        p = next((r for r in range(i, 256) if a[r, i]), None)
        if p is None:
            return None
        a[[i, p]] = a[[p, i]]
        a[i] = a[i] * a[i, i] % 3
        f = a[:, i].copy()
        f[i] = 0
        a = (a - np.outer(f, a[i])) % 3
    return a[:, 256:]


def recovered(draw, runs=10):
    got = 0
    for _ in range(runs):
        s, c = rng.integers(-4, 5, size=(256, 5)), np.zeros(256, dtype=np.int64)
        c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49)
        m = times(c)
        psi = (draw() + 8 * m @ s) % Q
        b = -np.where(psi > Q // 2, psi - Q, psi) % 9      # 8 is -1 modulo 9
        low = solve3(m, b)
        if low is not None:
            got += bool(((low + 3 * solve3(m, (b - m @ low) % 9 // 3) + 4) % 9 - 4 == s).all())
    return got


print("1. One opening on a wire in the role of a nonce: runs of 10 that give all of s1")
got = [recovered(lambda: W * rng.integers(0, I, size=(256, 5))) for W, I in ((72, 4), (63, 2), (36, 8))]
check("a joint mask at the priced widths (72, 4), (63, 2), (36, 8): %s" % got, min(got) >= 9)
check("with the rule the wire is a uniform residue: %d" % (got := recovered(lambda: rng.integers(0, Q, size=(256, 5)))), got == 0)

P, OMEGA, W, REPLY = 13, 3, 3, 5
root = lambda c: min(x for x in range(1, P) if pow(x, 3, P) == c)
digit = lambda a: [root(pow(a, 3, P)) * pow(OMEGA, k, P) % P for k in range(3)].index(a)


def real():
    views = Counter()
    for a, spare, v, xi, r in product(range(P), range(P), range(W), range(P), range(P)):
        joint = W * (digit(a) if a else digit(spare) if spare else 0)
        views[pow(a, 3, P), pow(spare, 3, P), (v + joint - 2 * (r + REPLY)) % P, a, spare, v, xi, r] += 1
    return views


def simulated(keep, spoil, ahead):
    views = Counter()
    for a, spare, v, xi, d, true in product(range(P), range(P), range(W), range(P), range(3), range(P)):
        cube, other, shown = pow(a, 3, P), pow(spare, 3, P), (v + W * d - 2 * xi) % P
        pick = lambda c: root(c) * pow(OMEGA, d, P) % P if c else 0
        pair = (pick(cube), spare if keep else pick(other)) if a else (0, pick(other))
        total = shown + 2 * (true - REPLY) * ahead - W * d * (spoil and not a and not spare)
        views[cube, other, total % P, *pair, v, xi, (xi - true) % P] += 1
    return views


def distance(x, y):
    a, b = sum(x.values()), sum(y.values())
    return sum(abs(Fraction(x[k], a) - Fraction(y[k], b)) for k in set(x) | set(y)) / 2


print("2. Statistical distance between the real and the simulated view")
views = real()
check("the simulator of the text: %s" % (d := distance(views, simulated(1, 1, 1))), d == 0)
for name, rules in (("the digit also picks an unused spare", (0, 1, 1)), ("no spoil when spares run out", (1, 0, 1)), ("the exact sum is not drawn ahead", (1, 1, 0))):
    check("control, %s: %s" % (name, d := distance(views, simulated(*rules))), d > 0)
sys.exit(1 if bad else 0)
