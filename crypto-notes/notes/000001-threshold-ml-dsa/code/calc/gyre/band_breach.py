#!/usr/bin/env python3
"""What false bands would give away, if parties computed the band from unchecked values.

Run: python3 band_breach.py
Part 1 runs attempts in the clear at true size. Each of eleven honest parties is shown false values of psi and psi',
whose band is a block of 120 coefficients of m, and one honest share beside the corrupt ones opens a mask. With all of m, trial of the wraps
gives z and the low part less c s2, on rejected attempts too. In the control only the true band opens.
Part 2 takes such low parts near the ends of their range, sampled from their distribution. Each gives an inequality on
one polynomial of s2, and a linear program looks for the point that meets them all with the most room.
"""
import itertools
import sys
import numpy as np
import scipy.sparse as sparse
from scipy.optimize import linprog

Q, GAMMA2, BETA, TAU, CENTRE, SHIFT, W, W2, CAP = 8380417, 261888, 196, 49, 8380417 // 16, 261880, 2**15, 2**13, 120
rng = np.random.default_rng(3)
place = np.arange(256)[:, None] - np.arange(256)[None, :]
ring = lambda p: p[place % 256] * np.where(place < 0, -1, 1)
centred = lambda v: (v + Q // 2) % Q - Q // 2
A = np.block([[ring(rng.integers(0, Q, 256)) % Q for _ in range(5)] for _ in range(6)])
high, low = (A >> 12).astype(float), (A & 4095).astype(float)
apply = lambda v: ((high @ (v % Q).astype(float)).astype(np.int64) % Q * 4096 + (low @ (v % Q).astype(float)).astype(np.int64)) % Q
scale = lambda c, v: (v.reshape(-1, 256) @ ring(c).T).ravel()
s1, s2 = rng.integers(-4, 5, 1280), rng.integers(-4, 5, 1536)
t = (apply(s1) + s2) % Q
band = lambda psi: (psi < 8 * BETA + 8 * (W - 1)) | (psi >= Q - 8 * BETA)


def attempt(false_bands):
    """Gives whether the attempt is rejected, hints aside, and whether an observer reads z and the low part."""
    c = np.zeros(256, dtype=np.int64)
    c[rng.choice(256, TAU, replace=False)] = rng.choice([-1, 1], TAU)
    xi, m, m2, u = rng.integers(0, Q, 1280), rng.integers(0, W, 1280), rng.integers(0, W2, 1536), rng.integers(0, 16, 1536)
    y, offset = xi // 8 - CENTRE, -rng.integers(0, 256, 1536)
    x = (16 * (apply(y) + SHIFT) + u) % Q
    lift = offset + (x - offset) % Q
    w1, cs1, cs2 = (u - lift) % 16, scale(c, s1), scale(c, s2)
    psi, psi2 = (xi + 8 * cs1 + 8 * m) % Q, (x - 16 * cs2 + 16 * m2) % Q
    seen = np.where(band(psi), m, W // 2)
    for start in range(0, 1280, CAP) if false_bands else ():
        shown = np.full(1280, Q // 2)
        shown[start:start + CAP] = 0
        assert band(shown).sum() <= CAP                       # psi' is shown as q/2, far from all bounds, so none of m' is in the band
        seen[band(shown)] = m[band(shown)]
    bare, r = (psi - 8 * seen) % Q, (lift + w1 - u) // 16 - SHIFT - cs2
    wrapped = ((lift - 16 * cs2 < offset + 16 * BETA) | (lift - 16 * cs2 >= offset + Q - 16 * BETA)).any()
    rejected = wrapped or np.abs(r).max() >= GAMMA2 - BETA or not ((8 * BETA <= xi + 8 * cs1) & (xi + 8 * cs1 < Q - 8 * BETA)).all()
    near = np.nonzero((bare < 8 * BETA) | (bare >= Q - 8 * BETA))[0]
    for guess in itertools.product([0, 1], repeat=len(near)):
        z = bare.copy()
        z[near] += np.array(guess, dtype=np.int64) * np.where(bare[near] < Q // 2, Q, -Q)
        z = z // 8 - CENTRE
        v = apply(z) - scale(c, centred(t)) - 2 * GAMMA2 * w1
        gap = centred(v - (psi2 + w1) // 16 + SHIFT)
        if np.mean((gap <= 1) & (gap > -W2 - 1)) > 0.9:
            return rejected, bool((z == y + cs1).all() and (centred(v) == r).all())
    return rejected, False


def recover(log_attempts, wraps=True):
    """Gives the wrong coefficients of one polynomial of s2. Without wraps, only values inside the range show."""
    s, reach = rng.integers(-4, 5, 256), 70
    n = rng.poisson(2**log_attempts * 256 * 2 * (reach + 13) / (2 * GAMMA2))
    columns, signs = np.argsort(rng.random((n, 256)), axis=1)[:, :TAU], rng.choice([-1, 1], (n, TAU))
    depth = rng.integers(-reach, 13, n)                       # the value less the end of its range
    keep = depth + (signs * s[columns]).sum(1) >= 0 if wraps else depth >= 0
    columns, signs, b = columns[keep], signs[keep], depth[keep] + 0.5
    M = sparse.csr_matrix((-signs.ravel().astype(float), (np.repeat(np.arange(len(b)), TAU), columns.ravel())), shape=(len(b), 256))
    x = linprog(np.r_[np.zeros(256), -1], A_ub=sparse.hstack([M, np.ones((len(b), 1))]).tocsr(), b_ub=b,
                bounds=[(-4.4, 4.4)] * 256 + [(None, None)], method="highs-ipm").x[:256]
    return int(np.count_nonzero(np.rint(x) != s))


breach, control = [attempt(True) for _ in range(200)], [attempt(False) for _ in range(200)]
for name, runs in (("eleven false bands", breach), ("control, the true band alone, before the last step", control)):
    print(f"{name}: read in {sum(r for _, r in runs)} of {len(runs)} attempts, of which {sum(a for a, _ in runs)} are rejected")
found, few, hidden = [recover(20) for _ in range(3)], recover(16), recover(20, wraps=False)
print("2^20 attempts, wrong coefficients in three runs:", *found)
print("controls, over 64 wrong: at 2^16 attempts", few > 64, "| with the wraps hidden", hidden > 64)
sys.exit(0 if all(r for _, r in breach) and not any(r for _, r in control) and not any(found) and min(few, hidden) > 64 else 1)
