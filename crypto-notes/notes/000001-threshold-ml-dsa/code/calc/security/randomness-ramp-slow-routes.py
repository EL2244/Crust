"""Rime on a ramp: how long the slow routes take to the key, from accept bits, from reused nonces and from second noises.

Run: python3 randomness-ramp-slow-routes.py   (about a minute)
The key is real: 210 pieces on the grid at 7 of 10, with the weights and variances of specs/rime-wider.md, in the ring of
ML-DSA-65. Parties 1 to 3 are corrupt. Each route ends in an estimate of the second part of the key, which is rounded. Five
rows of t then give s1, and the verifier judges a forgery. What many accept bits or releases show is ideal: it is their mean,
with normal errors of the variance that randomness-ramp-copy.py derives in its part 1. tests/ramp_sessions_leaks.rs of
experiments/attacks-earned checks both variances on the crate, each at two sizes or more. All counts are for least squares.
"""
import re
from itertools import combinations
from math import comb, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.stats import norm

from _mldsa65 import Q, Key, centre, forges, intt, inverse, ntt, report

# T, N, f, V, bits, and the variances of pieces and noises in the second part
ROWS = [(7, 10, 3, 66.5e6, 10, 347056, 1136706), (9, 13, 4, 55.5e6, 10, 132044, 2805182),
        (13, 19, 6, 41.6e6, 11, 14279, 9653884), (17, 25, 8, 33.2e6, 11, 1186, 23069550)]
T, N, V, B, K, RHO = 7, 10, 66.5e6, 0.0414, 6, 1.403
PIECE, NOISE, BETA = (8738330, 347056), (28620558, 1136706), (231694, 112516, 77813)
WIDE = V + 4**13 / 12  # the variance of a nonce and its cell in the second part
SRC = (Path(__file__).resolve().parents[2] / "rime-wider/src/tables.rs").read_text()
TABLE = np.array([int(x, 16) / 2**64 for x in re.findall(r"0x[0-9a-f]{16}", SRC.split("FOUR_7_10")[1].split("];")[0])])
EDGE = np.concatenate([[-np.inf], np.linspace(-10, 10, len(TABLE) - 1), [np.inf]])
PASS, SLOPE = TABLE @ np.diff(norm.cdf(EDGE)), TABLE @ -np.diff(norm.pdf(EDGE)) / B
CORRUPT, HONEST, S0 = {0, 1, 2}, (3, 4, 5, 6), tuple(range(7))
HOLDERS, GROUPS, SETS = (list(combinations(range(N), x)) for x in (4, 3, T))
PIECES = np.arange(330) < 210
HIDDEN = np.array([not set(X) & CORRUPT for X in HOLDERS + GROUPS])
SUMS = np.array([[set(G) <= set(U) for U in HOLDERS] + [G == X for X in GROUPS] for G in GROUPS], float)  # the estimates
VAR = np.array([np.where(PIECES, PIECE[l > 4], NOISE[l > 4]) for l in range(11)]) / 2**20
SIGMA = np.sqrt(np.repeat([32 * V, V], [5, 6]))
rng = np.random.default_rng(11)
TW = np.exp(-1j * np.pi * np.arange(256) / 256)
fft = lambda x: np.fft.fft(x * TW)[..., :128]
ifft = lambda x: (np.fft.ifft(np.concatenate([x, x[..., ::-1].conj()], -1)) / TW).real
cn = lambda *shape: (rng.standard_normal(shape) + 1j * rng.standard_normal(shape)) * sqrt(128)  # roots of standard normal coefficients

share = lambda i, S: np.array([1 / len(set(U) & set(S)) if i in U else 0 for U in HOLDERS] + [0] * len(GROUPS))
predicted = lambda i, S: np.array([BETA[len(set(G) & set(S)) - 1] / 2**20 if i in G else 0 for G in GROUPS])
rest = lambda i, S: share(i, S) - predicted(i, S) @ SUMS

GRID = np.rint(rng.standard_normal((11, 330, 256)) * np.sqrt(VAR)[:, :, None] * 1024).astype(np.int64)
DRAWS, TOTAL = GRID / 1024, GRID[:, PIECES].sum(1)
KEY = Key(rng, TOTAL[:5] >> 10, TOTAL[5:] >> 10)
value = lambda weights: np.einsum("d,ldz->lz", weights, DRAWS[5:])  # a sum of draws, in the second part
KNOWN = value(PIECES & ~HIDDEN) - (TOTAL[5:] & 1023) / 1024  # the pieces of the corrupt parties, less the fraction


def solve(A, y):
    """The solutions of 256 systems of five equations mod q."""
    M = np.concatenate([A, y[:, None]], 1)
    for c in range(5):
        M[c] = M[c] * inverse(M[c, c]) % Q
        for r in set(range(5)) - {c}:
            M[r] = (M[r] - M[r, c] * M[c]) % Q
    return M[:, 5]


def ends(s2):
    """The error of an estimate of s2, and whether its rounding gives a forgery."""
    image = ntt(KEY.t - np.rint(s2).astype(np.int64))
    rows = (np.arange(6) != out for out in range(6))
    return sqrt(((s2 - KEY.s2)**2).mean()), any(forges(KEY.pk, centre(intt(solve(KEY.A[x], image[x]))), rng) for x in rows)


def line(event, text, estimate):
    """Five trials with new errors. An event forges in most of them, and a control in none."""
    errors, forged = zip(*(ends(estimate()) for _ in range(5)))
    report("event" if event else "control", f"{text}: error {np.mean(errors):.3f}, forgeries in {sum(forged)} of 5", sum(forged) > 2 * event, ("key", "no key"))
    return np.mean(errors)


def from_bits(total, given):
    """Four snapshots of each honest signer, resumed total times over its 84 sets. Given the estimates only its pieces are
    unknown, and else its noises too. It gives the sum of the four rests in S0, and the sum of the hidden pieces."""
    roots, unknown, rests, pieces = fft(DRAWS), HIDDEN & PIECES if given else HIDDEN, 0, 0
    for i in HONEST:
        sets = [S for S in SETS if i in S]
        A = np.array([(share if given else rest)(i, S)[unknown] for S in sets])
        truth = np.einsum("sd,ldz->zsl", np.array([rest(i, S) for S in sets]), roots) / SIGMA
        known = truth - np.einsum("sd,ldz->zsl", A, roots[:, unknown]) / SIGMA
        U, rank = np.linalg.svd(A)[0], np.linalg.matrix_rank(A)
        free, span = U[:, rank:], U[:, :rank]
        noise = 256 * PASS * (1 - PASS) / SLOPE**2 / (49 * total / (4 * 84))
        read = truth @ cn(128, 11, 4 * K) + cn(128, 84, 4 * K) * sqrt(noise)  # rests times nonces
        nonces = np.linalg.pinv(free.T @ known) @ (free.T @ read)
        part = span @ span.T @ (read - known @ nonces) @ np.linalg.pinv(nonces)
        rests += (known + part)[:, sets.index(S0), 5:] * sqrt(V)
        pieces += share(i, S0)[unknown] @ np.linalg.pinv(A) @ part[:, :, 5:] * sqrt(V)
    return ifft(rests.T), ifft(pieces.T)


SHOWN = KEY.s2 - value(sum(rest(i, S0) for i in HONEST))  # what the sums of ordinary sessions of S0 show
BASE = 4 * 84 * 2**23
print("1. accept bits: resumptions of each of four honest signers, in units of 2^31.4")
for given, first in ((True, 0), (False, 7)):
    errors = [line(x > first, f"{'with' if given else 'without'} the estimates, 2^{x}", lambda: from_bits(BASE * 2**x, given)[1] + KNOWN) for x in (first, first + 1, first + 2)]
    assert 1.8 < errors[0] / errors[2] < 2.2
for x, releases in ((0, 31), (2, 27), (2, 31)):
    line((x, releases) == (2, 31), f"without the estimates, 2^{x}, beside 2^{releases} ordinary releases",
         lambda: from_bits(BASE * 2**x, False)[0] + SHOWN + rng.standard_normal((6, 256)) * sqrt(4 * WIDE / (49 * 2**releases)))

print("2. reused nonces: log2 of releases until the error in s2 is 0.1 and 0.14, at one reused nonce a time and at all but one")
count = lambda h, one, wide, e: ((h * sqrt(h - 1) + (h - 1) * sqrt(h) if one else (h + sqrt(h)) / (h - 1)) / e)**2 * wide / 49
for T_, N_, f, V_, bits, *_ in ROWS:
    print(f"   {T_} of {N_}: " + "; ".join(", ".join(f"{log2(count(T_ - f, one, V_ + 4**(23 - bits) / 12, e)):.1f}" for e in (0.1, 0.14)) for one in (1, 0)))


def from_sums(total, one):
    """Each of four kinds of sessions shows SHOWN plus the rests of its reused signers, and ordinary ones show SHOWN."""
    good, weight = (3, 3) if one else (1, 1)
    parts = np.array([sqrt(good)] * 4 + [weight * 2])
    read = lambda mean, h, n: mean + rng.standard_normal((6, 256)) * sqrt(h * WIDE / (49 * n))
    n = total * parts / parts.sum()
    hit = [read(SHOWN + sum(value(rest(j, S0)) for j in HONEST if (j == i) == one), good, n[0]) for i in HONEST]
    return (sum(hit) - weight * read(SHOWN, 4, n[4])) / (1 if one else 3)


for one in (True, False):
    for e in (0.28, 0.14, 0.1):
        got = line(e < 0.2, f"7 of 10, {'one' if one else 'three'} reused, 2^{log2(count(4, one, WIDE, e)):.1f} releases, rule {e}", lambda: from_sums(count(4, one, WIDE, e), one))
        assert 0.93 < got / e < 1.07

print("3. second noises: deviation of the hidden sum over that of a hard key, given all that ordinary releases show")
hidden_pieces, hidden_groups = np.flatnonzero(HIDDEN & PIECES), np.flatnonzero(HIDDEN[210:])


def shown(second):
    """The weights of the hidden pieces and of two noises for each hidden group in the released sums of all sets. second lists
    the pairs of a party and a group in which the party takes the second noise."""
    rows = np.zeros((len(SETS), 105))
    for r, S in enumerate(SETS):
        for i in set(S) - CORRUPT:
            w = predicted(i, S)[hidden_groups]
            rows[r, :35] += w @ SUMS[hidden_groups][:, hidden_pieces]
            rows[r, 35 + np.arange(35) + 35 * np.array([(i, GROUPS[g]) in second for g in hidden_groups])] += w
    return rows


def posterior(rows, noise, errors):
    """The weights of the mean of the hidden sum, and its deviation."""
    prior = np.where(np.arange(rows.shape[1]) < 35, VAR[5, 0], noise)
    cross = rows[:, :35].sum(1) * VAR[5, 0]
    weights = np.linalg.pinv(rows * prior @ rows.T + np.diag(errors), rcond=1e-11) @ cross
    return weights, sqrt(35 * VAR[5, 0] - weights @ cross)


builds = lambda *parties: {(i, G) for i in parties for G in GROUPS}
for words, second in (("one build", set()), ("one party takes a second noise on one group", {(3, (3, 4, 5))}),
                      ("one party on a second build", builds(3)), ("three parties on a second build", builds(3, 4, 5))):
    rows = shown(second)
    print(f"   7 of 10, {words}: rank {np.linalg.matrix_rank(rows)}, {posterior(rows, VAR[5, -1], np.zeros(120))[1] / RHO:.3f}")
wide = lambda T_, N_, f, piece, noise, m: (1 / (comb(N_ - f, N_ - T_ + 1) * piece) + m * comb(N_ - T_ + 1, 3)**2 / (comb(N_ - f, 3) * noise))**-0.5 / 1024
print("   all parties load under m builds in turn: m = 1, 2, 10; the least m for a deviation of 0.14")
for T_, N_, f, _, _, piece, noise in ROWS:
    least = next(m for m in range(1, 999) if wide(T_, N_, f, piece, noise, m) < 0.14)
    print(f"   {T_} of {N_}: " + ", ".join(f"{wide(T_, N_, f, piece, noise, m) / RHO:.3f}" for m in (1, 2, 10)) + f"; {least}")
ONE = shown(set())[:, :70]
assert all(abs(posterior(ONE, VAR[5, -1] / m, np.zeros(120))[1] / wide(7, 10, 3, PIECE[1], NOISE[1], m) - 1) < 1e-6 for m in (1, 2, 10))
for m, total in ((1, 2**64), (300, 2**26), (300, 2**30), (300, 2**32)):
    errors = np.array([len(set(S) - CORRUPT) * WIDE / (49 * total / 120) for S in SETS])
    weights, rule = posterior(ONE, VAR[5, -1] / m, errors)
    noises = lambda: rng.standard_normal((6, 35, 256)) * sqrt(VAR[5, -1] / m)  # the mean of m noises
    sums = lambda: (np.einsum("sd,ldz->lsz", ONE, np.concatenate([DRAWS[5:, hidden_pieces], noises()], 1))
                    + rng.standard_normal((6, 120, 256)) * np.sqrt(errors)[:, None])
    line(rule < 0.14, f"7 of 10, m = {m}, 2^{log2(total):.0f} releases, rule {rule:.3f}", lambda: np.einsum("s,lsz->lz", weights, sums()) + KNOWN)
