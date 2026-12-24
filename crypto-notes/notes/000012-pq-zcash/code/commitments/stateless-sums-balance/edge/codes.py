"""The two digit codes of the sets with long payloads: a search for each, and the distances of the codes in use.
A code maps k digits modulo p to n numbers modulo p by a generator [I | A], and the result is scaled by q/p.
Its distance is the least Euclidean length, modulo q, of the image of a nonzero input."""
from itertools import product
from math import sqrt
import numpy as np

CODES = {64: [[1, 0, 0, 42, 48, 35, 50, 23], [0, 1, 0, 3, 6, 45, 18, 52], [0, 0, 1, 12, 31, 17, 57, 31]],
         87: [[1, 6, 9, 28]]}


def squares(x, p):
    """Squared distance of each entry to the nearest multiple of p."""
    x = x % p
    return np.minimum(x, p - x) ** 2


def inputs(k, p, radius2):
    """The nonzero inputs of squared length below radius2, one of each pair +-x."""
    r = min(p // 2, int(sqrt(radius2)))
    x = np.array([v for v in product(range(-r, r + 1), repeat=k) if v > (0,) * k])
    return x[(x * x).sum(1) < radius2]


def distance2(gen, p):
    """Squared distance in units of q/p, over all p^k - 1 nonzero inputs."""
    gen = np.array(gen)
    x = np.array(list(product(range(p), repeat=len(gen)))[1:])
    return int(squares(x @ gen, p).sum(1).min())


def lengths(gen, p):
    """count[i] is the number of vectors of squared length i, in units of q/p, that encode a nonzero input.
    Each coordinate takes either of its two shortest lifts, and vectors of length q/2 or more are left out."""
    gen = np.array(gen)
    x = np.array(list(product(range(p), repeat=len(gen)))[1:]) @ gen % p
    total = np.zeros(len(x), dtype=np.int64)
    rows = np.arange(len(x))
    for j in range(gen.shape[1]):
        c = x[rows, j]
        total, rows = np.concatenate([total + c * c, total + (p - c) ** 2]), np.concatenate([rows, rows])
        keep = total < p * p // 4
        total, rows = total[keep], rows[keep]
    return np.bincount(total)


def exhaustive(p, n):
    """The best code with one digit, over all generators (1, a, b, ...) with a <= b <= ... <= p/2."""
    x = np.arange(1, p // 2 + 1)
    table = squares(np.outer(np.arange(p // 2 + 1), x), p)
    best = (0, ())
    for tail in product(range(p // 2 + 1), repeat=n - 2):
        if list(tail) == sorted(tail):
            d = (x * x + table[list(tail)].sum(0) + table[tail[-1]:]).min(1)
            best = max(best, (int(d.max()), tail + (tail[-1] + int(d.argmax()),)))
    return best[0], [[1, *best[1]]]


def climb(p, k, n, radius2, starts, tries, seed):
    """Hill climbing: replace one column of A by the best of a random sample, and keep the change if the
    distance does not fall. Inputs longer than the radius cannot be the shortest, so they are left out."""
    rng, x = np.random.default_rng(seed), inputs(k, p, radius2)
    head, best = (x * x).sum(1), (0, None)
    for _ in range(starts):
        A = rng.integers(p, size=(k, n - k))
        for step in range(tries):
            j = step % (n - k)
            cand = np.column_stack([A[:, j], rng.integers(p, size=(k, 2000))])
            rest = head + squares(x @ np.delete(A, j, 1), p).sum(1)
            near = rest < radius2
            d = (rest[near, None] + squares(x[near] @ cand, p)).min(0)
            A[:, j] = cand[:, len(d) - 1 - d[::-1].argmax()]
        best = max(best, (int(min(d.max(), radius2)), np.hstack([np.eye(k, dtype=int), A]).tolist()))
    return best


if __name__ == '__main__':
    for p, (d2, gen) in ((87, exhaustive(87, 4)), (64, climb(64, 3, 8, 320, 60, 150, 0))):
        print('search, digits modulo %d: %s, distance %.3f q' % (p, gen, sqrt(d2) / p), flush=True)
    for p, gen in CODES.items():
        d2 = distance2(gen, p)
        print('in use, digits modulo %d: %s, squared distance %d (q/%d)^2, distance %.3f q, shortest vectors %d'
              % (p, gen, d2, p, sqrt(d2) / p, lengths(gen, p)[d2]))
