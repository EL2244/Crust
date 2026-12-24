"""Time in step 4 of an account (proofs/exact-robust.md, limit 7): what refused strings show if the prover picks the reading of a stream.

Run:  python3 names_refusal_time.py   (under a minute)
The play is on values, for one polynomial of s1 of ML-DSA-65. All leaders are corrupt, so y is a known vector plus one hidden residue of their set, modulo q.
For each released signature the prover has the low ten bits of each hidden residue read as a string modulo 1,021. The clock is ideal: it tells whether this string was refused, and nothing else.
"""
import sys

import numpy as np

Q, P, N, TAU, ETA, G1, BETA = 8380417, 1021, 256, 49, 4, 2**19, 196


def matrix(c):
    """The rows of the product by c modulo X^256 + 1."""
    i, k = np.indices((N, N))
    return np.where(k <= i, 1, -1) * c[(i - k) % N]


def released(rng, s):
    """A signature as far as this polynomial goes: c, z and the known part of y, beside the hidden residues."""
    while True:
        c = np.zeros(N, np.int64); c[rng.choice(N, TAU, replace=False)] = rng.choice([-1, 1], TAU)
        y = rng.integers(-G1 + 1, G1 + 1, N); M = matrix(c); z = y + M @ s
        if abs(z).max() < G1 - BETA:
            hidden = rng.integers(0, Q, N)
            return M, z, (y - hidden) % Q, hidden


def solve(seen):
    """The adversary reads c, z, the known part and the list of refused places. There the hidden residue ends in 1021, 1022 or 1023, which gives c s1 within one."""
    rows = np.concatenate([M[at] for M, z, known, at in seen])
    ends = np.concatenate([((z - known) % Q - 1022 + 512)[at] % 1024 - 512 for M, z, known, at in seen])
    return len(rows), np.rint(np.linalg.lstsq(rows.astype(float), ends.astype(float), rcond=None)[0]).astype(np.int64)


def play(seed, count, timed):
    rng = np.random.default_rng(seed); s = rng.integers(-ETA, ETA + 1, N); seen = []
    for _ in range(count):
        M, z, known, hidden = released(rng, s)
        other = rng.integers(0, 1024, N)      # with no timing, places are picked at the same rate by chance
        seen.append((M, z, known, np.nonzero((hidden % 1024 if timed else other) >= P)[0]))
    n, guess = solve(seen)
    return n, int((guess == s).sum())


good = True
for count in (300, 400, 500, 1000):
    timed, blind = ([play(seed, count, t) for seed in range(5)] for t in (True, False))
    whole = sum(right == N for _, right in timed)
    print("%d signatures, %d timed strings: %d to %d refusals; the whole polynomial in %d of 5 plays; control with no timing: at most %d of 256 coefficients right"
          % (count, N * count, min(n for n, _ in timed), max(n for n, _ in timed), whole, max(right for _, right in blind)))
    good &= max(right for _, right in blind) < 64 and (count < 1000 or whole == 5)
print("ok   1,000 signatures give the polynomial in each play, and no control does" if good else "FAIL a play or a control")
sys.exit(0 if good else 1)
