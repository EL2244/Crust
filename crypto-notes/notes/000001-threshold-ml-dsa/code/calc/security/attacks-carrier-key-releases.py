"""One carrier key for all far timelock keys: releases give the carrier, and rotations end the keys.

Run: python3 attacks-carrier-key-releases.py   (about three minutes)
Models: the carrier key of ideas/chain/obstacles.md. The ring is ML-KEM's, q = 3329.
A committee keeps one uniform secret k of four polynomials, the carrier, in place of the secrets of all far keys.
  Make: the secret s of far key r has three polynomials with entries in [-2, 2], as in ML-KEM-768. The committee
  publishes C = A k + e + 665 s, with A expanded from r, and erases s and e.
  Release: it publishes M = C - A k + e', and anyone reads s as M / 665 rounded.
  Rotate: it draws a new carrier k' and replaces each C that waits by C - A k + A' k' + e''.
Each entry of e, e' and e'' is half a sum of eight signs, so it lies in [-4, 4]. These sizes are the design's, and
all counts below depend on them.
Move 1. A release shows h = M - 665 s = e + e', so each entry of C - 665 s is an equation on k with the noise e given
h. Where h is 8 or -8, all sixteen signs agree and e = h / 2. This has chance 2^-15, and 1,024 such equations give k by
elimination. Then C - A k opens each key that waits. The released keys are made under the running carrier, as keys
with a short lead are. The count is an upper end, since the move drops all other equations. Control: a new carrier
after each 256 releases. It shows that this move then ends, and it is no sign that such a period is safe.
Move 2 needs no attacker. Each rotation adds a noise, and a key is misread once an entry of the sum passes 332.
Both moves together bound the wait of a key by the period of rotation times the count of rotations.
Ideal: the committee's joint computation, and the expansion of A. The attacker reads the pairs (C, M) alone.
"""
import bisect
from fractions import Fraction
from math import comb, log2

import numpy as np

from _mldsa65 import centre, report, solve

P, N, ROWS, COLS, STEP = 3329, 256, 3, 4, 665
TURN = (np.arange(N)[None, :] - np.arange(N)[:, None]) % N       # (i, j): the index j - i
SIGN = np.where(np.arange(N)[None, :] >= np.arange(N)[:, None], 1, -1)


def matrix(label):
    """A for one far key and one carrier, as rows of 1,024 coefficients."""
    return np.random.default_rng([7, *label]).integers(0, P, (ROWS, COLS * N))


def times(A, k):
    """A k in the ring, for a stack of matrices. All sums stay under 2^53."""
    by_k = (k[:, TURN] * SIGN).reshape(COLS * N, N).astype(np.float64)
    return (A.astype(np.float64) @ by_k).astype(np.int64) % P


def signs(rng, count, shape):
    """Half a sum of count signs."""
    return rng.binomial(count, 0.5, shape) - count // 2


class Committee:
    def __init__(self, seed):
        self.rng, self.turn = np.random.default_rng(seed), 0
        self.k = self.rng.integers(0, P, (COLS, N))

    def make(self, names):
        """The secrets, which only the judge keeps, and the published C."""
        s = signs(self.rng, 4, (len(names), ROWS, N))
        return s, (self.mask(names) + signs(self.rng, 8, s.shape) + STEP * s) % P

    def mask(self, names):
        return times(np.stack([matrix((self.turn, r)) for r in names]), self.k)

    def release(self, names, C):
        return (C - self.mask(names) + signs(self.rng, 8, C.shape)) % P

    def rotate(self, names, C):
        """Returns the new C of the keys that wait."""
        old = self.mask(names) if names else 0
        self.k, self.turn = self.rng.integers(0, P, (COLS, N)), self.turn + 1
        return (C - old + self.mask(names) + signs(self.rng, 8, C.shape)) % P if names else C


def read(M):
    return (2 * centre(M, P) + STEP) // (2 * STEP)


def exact_equations(turn, names, C, M):
    """The attacker's rows and values. Entry j of a k is the sum over i of a_(j - i) k_i, with a sign at the wrap."""
    s = read(M)
    h = centre(M - STEP * s, P)
    for at, row, j in np.argwhere(np.abs(h) == 8):
        a = matrix((turn, names[at]))[row].reshape(COLS, N)
        yield at, (a[:, TURN[:, j]] * SIGN[:, j]).reshape(-1), C[at, row, j] - STEP * s[at, row, j] - h[at, row, j] // 2


def play(seed, period, most):
    """Releases keys until 1,024 exact equations on the running carrier have full rank, or most keys are out."""
    committee, rows, values, peak = Committee(seed), [], [], 0
    waiting = list(range(10**6, 10**6 + 8))
    secrets, C_waiting = committee.make(waiting)
    for start in range(0, most, 256):
        if period and start % period == 0 and start:
            C_waiting, rows, values = committee.rotate(waiting, C_waiting), [], []
        names = list(range(start, start + 256))
        C = committee.make(names)[1]
        for at, row, value in exact_equations(committee.turn, names, C, committee.release(names, C)):
            rows.append(row)
            values.append(value)
            peak = max(peak, len(rows))
            if len(rows) >= COLS * N:
                k = solve(np.array(rows), np.array(values), P)[0]
                if k is not None:
                    A = np.stack([matrix((committee.turn, r)) for r in waiting])
                    opened = read(C_waiting - times(A, k.reshape(COLS, N)))
                    return start + at + 1, peak, bool((k.reshape(COLS, N) == committee.k).all() and (opened == secrets).all())
    return most, peak, False


def misread(rotations):
    """The chance that one entry is misread: |half a sum of 8 (rotations + 2) signs| > 332."""
    n = 8 * (rotations + 2)
    term, total = comb(n, n // 2 + 333), 0
    for i in range(n // 2 + 333, n + 1):
        total, term = total + term, term * (n - i) // (i + 1)
    return Fraction(2 * total, 2**n)


print(f"rule: an exact equation has chance 2^-15, so 1,024 of them take {1024 * 2**15 / (ROWS * N):,.0f} releases in the mean")
for seed in range(2):
    count, peak, won = play(seed, None, 60000)
    report("event", f"move 1, seed {seed}: after {count:,} releases, the carrier and eight keys that wait", won)
count, peak, won = play(0, 256, 60000)
report("control", f"move 1, a new carrier each 256 releases: {count:,} releases, at most {peak} exact equations on one carrier", won)

committee, names = Committee(5), list(range(8))
secrets, C = committee.make(names)
for done in range(8001):
    if done in (0, 81, 500, 2000, 4000, 6000, 8000):
        wrong = read(committee.release(names, C)) != secrets
        print(f"move 2: after {done:,} rotations {wrong.sum()} of {wrong.size:,} entries are misread, in {wrong.any((1, 2)).sum()} of 8 keys;",
              f"the count expects {float(misread(done)) * wrong.size:.1f}")
    C = committee.rotate(names, C)
print("move 2: no key can be misread up to", max(j for j in range(200) if 4 * (j + 2) <= 332), "rotations")
for bits in (128, 64, 32):
    most = bisect.bisect(range(2000), False, key=lambda j: ROWS * N * misread(j) > Fraction(1, 2**bits)) - 1
    print(f"move 2: a key is misread with chance under 2^-{bits} up to {most} rotations, so with move 1 it waits under 2^{log2(most * 43691):.1f} releases")
