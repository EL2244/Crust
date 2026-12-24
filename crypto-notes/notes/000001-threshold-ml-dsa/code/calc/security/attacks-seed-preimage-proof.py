"""A seed whose votes are trapdoor preimages gives away the fixed noise of the public keys, then the shares.

Run: python3 attacks-seed-preimage-proof.py
The idea: N = 3f + 1 parties share a key k at degree T - 1 = 2f modulo Q. Party i has a matrix A_i with a gadget
trapdoor and the public key c_i = A_i^T k_i + e_i. Its vote on a view x is a short pi_i with A_i pi_i = H(x), which anyone
can check, and its part is <pi_i, c_i> = <H(x), k_i> + <pi_i, e_i>. A quorum joins parts by the integer weights N! L_i,
and the top bits of the sum are the value.
The move: the weights of two quorums differ by a short mu with sum of mu_i k_i = 0. So the sum of mu_i <pi_i, c_i>,
centred, is the sum of mu_i <pi_i, e_i> over the integers. Each view gives f such equations in the e_i. The f corrupt
parties know their own noise, solve for the rest modulo another prime, get each k_i from c_i - e_i, and compute the
value of a later view before any vote.
Small: k has 16 entries and e_i has 160, with Q = 2^61 - 1, so the instance has no security of its own. The move is
linear algebra, with no lattice reduction. The perturbation of the sampler is a plain wide normal vector. Ideal: the dealer, the hash.
Old votes serve on new public keys as long as the matrices stay, so the move applies all votes to the newest keys.
Control: new matrices with the new keys in each view, so that a noise meets the f equations of its own view only.
"""
import random
from fractions import Fraction
from math import factorial, prod

import numpy as np

from _mldsa65 import report, solve

Q, SMALL, DIM, EXTRA, DIGITS = 2 ** 61 - 1, 2 ** 31 - 1, 16, 32, 8
LENGTH = EXTRA + DIM * DIGITS
big = lambda x: np.array(x, dtype=object)
centre = lambda x: (x + Q // 2) % Q - Q // 2


class Party:
    def __init__(self, rng):
        self.rng = rng
        left, self.R = big([[int(v) for v in row] for row in rng.integers(0, Q, (DIM, EXTRA))]), rng.integers(-1, 2, (EXTRA, DIM * DIGITS))
        gadget = big(np.kron(np.eye(DIM, dtype=np.int64), 256 ** np.arange(DIGITS)))
        self.A = np.concatenate([left, (gadget - left.dot(big(self.R))) % Q], 1)

    def announce(self, share):
        self.share = share
        self.e = np.rint(self.rng.normal(0, 3.2, LENGTH)).astype(np.int64)
        self.c = (self.A.T.dot(self.share) + self.e) % Q

    def vote(self, target):
        p = np.rint(self.rng.normal(0, 4000, LENGTH)).astype(np.int64)
        rest, digits = centre(target - self.A.dot(big(p))), []
        for _ in range(DIGITS):
            digits.append((rest + 128) % 256 - 128)
            rest = (rest - digits[-1]) // 256
        z = np.array(digits, dtype=np.int64).T.ravel()
        return p + np.concatenate([self.R @ z, z])


def weights(n, S):
    """N! times the Lagrange weights at zero, as integers, with zeros outside S."""
    return [int(factorial(n) * prod(Fraction(j, j - i) for j in S if j != i)) if i in S else 0 for i in range(1, n + 1)]


def hashed(view):
    r = random.Random(f"view {view}")
    return big([r.randrange(Q) for _ in range(DIM)])


def solve_big(M, y):
    """The solution modulo Q, from the first rows that fix it."""
    M = [list(row) + [v] for row, v in zip(M, y)]
    for c in range(len(M[0]) - 1):
        at = next(i for i in range(c, len(M)) if M[i][c])
        M[c], M[at] = M[at], M[c]
        M[c] = [v * pow(M[c][c], -1, Q) % Q for v in M[c]]
        M = [row if i == c else [(u - row[c] * v) % Q for u, v in zip(row, M[c])] for i, row in enumerate(M)]
    return big([row[-1] for row in M[:len(M[0]) - 1]])


def play(seed, f, renew):
    """renew is 0 (nothing), 1 (key, shares and noise in each view) or 2 (the matrices too)."""
    rng, n, t = np.random.default_rng(seed), 3 * f + 1, 2 * f + 1
    parties = [Party(rng) for _ in range(n)]  # the last f are corrupt

    def deal():
        if renew == 2:
            parties[:] = [Party(rng) for _ in range(n)]
        poly = [big([int(v) for v in rng.integers(0, Q, DIM)]) for _ in range(t)]
        for i, p in enumerate(parties, 1):
            p.announce(sum(a * i ** e for e, a in enumerate(poly)) % Q)
        return poly[0]

    key, first = deal(), weights(n, range(1, t + 1))
    duals = [[a - b for a, b in zip(first, weights(n, [*range(2, t + 1), t + j]))] for j in range(1, f + 1)]
    value = lambda x: int(x % Q * 256 // Q)
    kept, views = [], t * LENGTH // f + 4
    for view in range(views):
        votes = [p.vote(hashed(view)) for p in parties]
        assert all((p.A.dot(big(v)) % Q == hashed(view)).all() and np.abs(v).max() < 2 ** 15 for p, v in zip(parties, votes))
        parts = [big(v).dot(p.c) % Q for p, v in zip(parties, votes)]
        assert value(big(first).dot(parts)) == value(big(weights(n, range(f + 1, n + 1))).dot(parts)) == value(factorial(n) * hashed(view).dot(key))
        kept.append(votes)
        key = deal() if renew else key
    rows, sides = [], []
    for votes in kept:  # the adversary, on the keys of the next view
        parts = [big(v).dot(p.c) % Q for p, v in zip(parties, votes)]
        for mu in duals:
            rows.append(np.concatenate([m * v % SMALL for m, v in zip(mu[:t], votes)]))
            sides.append((centre(big(mu).dot(parts)) - sum(m * int(v @ p.e) for m, v, p in zip(mu[t:], votes[t:], parties[t:]))) % SMALL)
    e = (solve(np.array(rows), np.array(sides), SMALL)[0].reshape(t, LENGTH) + SMALL // 2) % SMALL - SMALL // 2
    shares = [solve_big(p.A.T[:DIM + 2], (p.c - big(x))[:DIM + 2] % Q) for p, x in zip(parties, e)]
    guess = sum(w * k for w, k in zip(first, shares)).dot(hashed(views))
    got = all((k == p.share).all() for k, p in zip(shares, parties)) and value(guess) == value(factorial(n) * hashed(views).dot(key))
    return got, f"N = {n}: {t * LENGTH} unknowns, {views} views, in each of which two quorums gave the value of the key"


for kind, name, renew in (("event", "lasting keys", 0), ("event", "new keys in each view on the old matrices", 1), ("control", "new keys and matrices in each view", 2)):
    for f in (1, 2):
        got, text = play(1, f, renew)
        report(kind, f"{name}, {text}; shares and the value of the next view", got)
