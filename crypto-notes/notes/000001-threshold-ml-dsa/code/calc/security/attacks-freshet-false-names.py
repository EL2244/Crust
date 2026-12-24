"""Freshet: liars have an honest dealer named with chance up to f/q^2 for each decoding, counted at small q.

Run: python3 attacks-freshet-false-names.py
Models: the decoding of the seeds of spares in round 6. Parties send shares at degree f. The coordinator folds each row
by a secret vector, keeps the rows on the polynomial that fits 2f + 1, does the same with a second vector, and reads the
seed off the first f + 1 rows that are left. It names the dealer if this seed is not the one behind the body, which an
ideal hash makes the same as a false seed. The f liars hold the lowest places and add errors to their shares.
Control: the test place by place of range keys, under which a dealer is named only if all kept rows fit the seed.
"""
from itertools import combinations
from math import log2, sqrt

import numpy as np

WIDTH, CHUNK = 4, 20000


def weights(xs, at, q):
    out = []
    for j, x in enumerate(xs):
        w = 1
        for k, y in enumerate(xs):
            if k != j:
                w = w * (at - y) * pow(x - y, -1, q) % q
        out.append(w)
    return out


def sift(values, listed, sets, maps, f, q):
    """The listed places on a polynomial of degree f that fits 2f + 1 of them, for each trial."""
    kept = np.zeros_like(listed)
    for chosen, carry in zip(sets, maps):
        fits = (values[:, chosen] @ carry % q == values) & listed
        good = listed[:, chosen].all(1) & (fits.sum(1) > 2 * f)
        kept[good] = fits[good]
    return kept


def play(n, q, trials, alike):
    f, rng, points = (n - 1) // 3, np.random.default_rng(n * q), list(range(1, n + 1))
    sets = [list(s) for s in combinations(range(n), f + 1)]
    maps = [np.array([weights([x + 1 for x in s], at, q) for at in points]).T for s in sets]
    zero = {tuple(s): np.array(weights([x + 1 for x in s], 0, q)) for s in sets}
    powers = np.array([[pow(x, e, q) for e in range(f + 1)] for x in points])
    named = named_after_test = 0
    for _ in range(trials // CHUNK):
        poly = rng.integers(0, q, (CHUNK, f + 1, WIDTH))
        rows = np.einsum("xe,tew->txw", powers, poly) % q
        for i in range(f):  # errors in other directions pass apart, and errors in one direction pass together
            rows[:, i, :] = (rows[:, i, :] + np.array([i + 1, 0 if alike else 1, 0, 0])) % q
        kept = np.ones((CHUNK, n), bool)
        for _ in range(2):
            fold = np.einsum("txw,tw->tx", rows, rng.integers(0, q, (CHUNK, WIDTH))) % q
            kept = sift(fold, kept, sets, maps, f, q)
        assert kept[:, f:].all()
        for t in np.flatnonzero(kept[:, :f].any(1)):
            first = tuple(np.flatnonzero(kept[t])[: f + 1])
            if (zero[first] @ rows[t, first, :] % q != poly[t, 0]).any():
                named += 1
                carry = maps[sets.index(list(first))]
                named_after_test += bool(((carry.T @ rows[t, first, :] % q == rows[t])[kept[t]]).all())
    return named, named_after_test


print("N, q, trials: honest dealer named (expected f/q^2) | liars with errors in one direction (1/q^2) | with the test place by place")
for n, q, trials in ((4, 17, 200000), (7, 17, 200000), (7, 37, 400000), (10, 17, 100000), (10, 37, 200000)):
    f = (n - 1) // 3
    (apart, tested), (together, _) = play(n, q, trials, False), play(n, q, trials, True)
    due = trials * f / q**2
    assert abs(apart - due) < 4 * sqrt(due) and abs(together - due / f) < 4 * sqrt(due / f) and tested == 0
    print(f"{n}, {q}, {trials}: {apart} ({due:.0f}) | {together} | {tested}")
Q = 8380417
print("log2 of f/q^2 at the true q:", {n: round(log2((n - 1) // 3 / Q**2), 1) for n in (4, 25, 100, 128)})
