"""Range keys: parties that fall after the weights of the scores are read (proofs/range-keys.md, section 2; specs/range-keys.md, section 2).

Run: python3 adaptive-range-keys-late-falls.py   (about two minutes)

A toy modulo a small prime, with few scores, under an honest coordinator. Party 1 is corrupt and deals f lots of f values at degree f, with one mask for each score.
A weight is the product of a value for the lot and a value for the place, read from a hash of the dealing. Then the adversary picks the parties that fall, and the dealer posts scores through the points of the others.
A dealing passes if each standing party finds its score on the posted polynomial. The move works if it passes and the points of the standing parties lie on no polynomial of degree f.
Spread: f parties get one false value each, in a lot and at a place of their own. Mirror, among ten parties: two values of one lot are false at the places 6 - 1, 6 + 1 and 6 - 2, 6 + 2.
"""
import hashlib
import itertools
import multiprocessing
import sys
from math import comb, log2, prod, sqrt

import numpy as np


def checks(places, f, p):
    """Rows that vanish on the values of each polynomial of degree f at these places."""
    return np.array([[pow(x, e, p) * pow(prod(x - y for y in places if y != x), -1, p) % p for x in places] for e in range(len(places) - f - 1)])


def errors(how, f, p):
    others, e = range(2, 3 * f + 2), np.zeros((3 * f, f, f), np.int64)
    if how == "mirror":
        for u in (1, 2):
            for x in (6 - u, 6 + u): e[x - 2, 0, u - 1] = prod(x - y for y in others if y != x) * (x - 6) // u % p
    else:
        for n in range(how): e[n, n, n] = 1
    return e


def served(how, p):
    """The pairs of falls at f = 3 after which the false values leave one direction, so that one linear form of the weights must vanish."""
    e, n = errors(how, 3, p).reshape(9, 9).astype(object), 0
    for gone in itertools.combinations(range(9), 2):
        stand = [x for x in range(9) if x not in gone]
        left = [v for v in (checks([x + 2 for x in stand], 3, p).astype(object) @ e[stand] % p).T.tolist() if any(v)]
        n += bool(left) and all((a * y - b * x) % p == 0 for v in left for (a, x), (b, y) in itertools.combinations(zip(left[0], v), 2))
    return n


def count(job):
    f, p, scores, falls, how, calls = job
    rng, others, passed, won = np.random.default_rng(0), range(2, 3 * f + 2), 0, 0
    powers, e = np.array([[pow(x, d, p) for d in range(f + 1)] for x in others]), errors(how, f, p)
    sets = [(stand := [n for n in range(3 * f) if n not in gone], checks([n + 2 for n in stand], f, p)) for gone in itertools.combinations(range(3 * f), falls)]
    for _ in range(calls):
        points, masks = (np.tensordot(powers, rng.integers(0, p, (f + 1, f, f)), 1) + e) % p, powers @ rng.integers(0, p, (f + 1, scores)) % p
        w = np.frombuffer(hashlib.shake_256(points.tobytes() + masks.tobytes()).digest(16 * f * scores), "<u8").reshape(scores, 2, f) % np.uint64(p)
        score = (masks + np.einsum("nak,ra,rk->nr", points, *w.astype(np.int64).transpose(1, 0, 2))) % p
        good = [(stand, h) for stand, h in sets if not (h @ score[stand] % p).any()]
        passed += bool(good)
        won += any((np.tensordot(h, points[stand], 1) % p).any() for stand, h in good)
    return passed, won


if __name__ == "__main__":
    bad, rows = False, ((2, 13, 2, 20000), (3, 31, 2, 20000), (3, 11, 4, 100000))
    with multiprocessing.get_context("fork").Pool(4) as pool:
        done = iter(pool.map(count, [(f, p, s, falls, how, n) for f, p, s, n in rows for falls, how in ((f - 1, f), (0, 1), (0, f), (0, 0))] + [(3, 11, 4, 2, "mirror", 100000)], 1))
    for f, p, scores, calls in rows:
        one, ((_, late), (_, single), (_, fixed), honest) = (2 / p - 1 / p ** 2) ** scores, [next(done) for _ in range(4)]
        due = calls * (1 - (1 - one) ** f)
        holds = abs(late - due) < 4 * sqrt(due) and abs(single - calls * one) < 4 * sqrt(calls * one) and fixed < single / 4 and honest == (calls, 0)
        bad |= not holds
        print("%s f = %d, p = %d, %d scores, %d dealings: spread with f - 1 late falls works %d times (due %.0f); controls with no fall: one victim %d (due %.0f), f victims %d; true dealings pass %d times and work %d"
              % ("ok  " if holds else "FAIL", f, p, scores, calls, late, due, single, calls * one, fixed, *honest))
    mirror = next(done)[1]
    q, due = 8380417, calls * (4 * one - 3 * (1 / p + (1 - 1 / p) / p ** 2) ** scores)
    bad |= (low := abs(mirror - due) > 3 * sqrt(due) or (served(3, q), served("mirror", q)) != (3, 4))
    print("%s mirror on the last row works %d times (due %.0f); sets of holders that one zero weight in each score serves among ten parties, modulo q: spread %d, mirror %d" % ("FAIL" if low else "ok  ", mirror, due, served(3, q), served("mirror", q)))
    for N, more in ((25, 9), (100, 12)):
        f = (N - 1) // 3
        union = log2(sum(comb(N - 1, j) for j in range(f)))
        print("N = %d, log2 of the chance for one hash at 8 scores: one set %.1f, spread %.1f, the union over sets of holders %.1f; the union at %d scores %.1f"
              % (N, 8 * log2(2 / q), log2(f) + 8 * log2(2 / q), union + 8 * log2(2 / q), more, union + more * log2(2 / q)))
    sys.exit(bad)
