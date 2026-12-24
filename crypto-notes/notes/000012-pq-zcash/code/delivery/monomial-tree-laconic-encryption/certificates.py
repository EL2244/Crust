"""Norm certificates of Lemma 13 for one dealt part, and the size of a proof of them (Section G).

The first half draws one part at the widths of batch set 5, builds every kind of certificate, and checks the
identities in exact integer arithmetic. As a control it tries a vector of the same Euclidean length that lies in one
embedding. The second half sizes a proof by the formulas of Lyubashevsky, Nguyen and Plancon (ePrint 2022/284,
Theorem 5.3 and Section 6.1), with one masking width per block of the witness."""

import os, sys
from math import ceil, isqrt, log, log2, sqrt
import numpy as np
from bounds import BATCH, LB, LN2, PHI, fr, modulus, size, u

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared'))
from lattice_size import delta, lwe_block

rng = np.random.default_rng(1)
# one embedding per conjugate pair
ROOTS = np.exp(1j * np.pi * np.outer(np.arange(1, 256, 2), np.arange(PHI)) / PHI)
# bits per packed coefficient
SHIFT = 160


def pack(a):
    return sum(int(x) << (SHIFT * i) for i, x in enumerate(a))


def gram(w):
    """Coefficients of sum_i w_i^* w_i in Z[X]/(X^256 + 1), exactly."""
    total, full = sum(pack(a) * pack(a[::-1]) for a in w), []
    for _ in range(2 * PHI - 1):
        c = total & ((1 << SHIFT) - 1)
        c -= (c >> (SHIFT - 1)) << SHIFT
        full.append(c)
        total = (total - c) >> SHIFT
    return [full[PHI - 1 + i] - (full[i - 1] if i else 0) for i in range(PHI)]


def embed(g):
    return (ROOTS @ np.array(g, dtype=float)).real


def root(y):
    return [int(x) for x in np.rint((ROOTS.conj().T @ np.sqrt(np.maximum(y, 0))).real / 128)]


def norm(a):
    return sqrt(sum(x * x for x in a))


def spectral(w, M):
    """Returns the length of delta in gamma + alpha^* alpha + delta = M, over its allowance."""
    g = gram(w)
    a = gram([root(M - embed(g))])
    return norm([(M if i == 0 else 0) - g[i] - a[i] for i in range(PHI)]) / (16 * sqrt(M) + 725)


def sharp(w, M):
    """The same for 7 gamma + 7 alpha^* alpha + delta = 7 M - 64 |alpha'|^2 + 7 alpha'^* alpha'."""
    g = gram(w)
    x = embed(g)
    top = np.sort(x)[-14:]
    over = np.maximum(x - top[0], 0)
    a, b = gram([root(top[0] + M - top.mean() + over - x)]), gram([root(over)])
    d = [7 * (b[i] - g[i] - a[i]) + (7 * M - 64 * b[0] if i == 0 else 0) for i in range(PHI)]
    return norm(d) / (875 * sqrt(M) + 14280)


def draw(a, s):
    return np.rint(rng.normal(0, s, (a, PHI))).astype(np.int64)


def peak(w):
    """A vector of the same shape and about the same Euclidean length that lies in the first embedding."""
    row = np.cos(np.pi * np.arange(PHI) / PHI)
    return np.rint(np.outer(np.sqrt((w.astype(float) ** 2).sum(axis=1)), row / np.linalg.norm(row))).astype(np.int64)


def tail(d, mean, bound):
    """-log2 of the bound of Lemma 3(b) on exceeding bound^2, in d dimensions with this mean."""
    r = bound**2 / mean
    return d / 2 * (r - 1 - log(r)) / LN2


n, _, _, _, _, _, _, _, sK, tau, tau2, _, _, _ = BATCH[4]
q, m, m1, w, Q = modulus(n), 2 * n, 2 * (n + 1), 2, 1024
x = 130 * LN2
xQ = x + log(Q)
CK = sK * fr((2 * n + 1) * m, x)
Cp = sqrt((tau * fr(2 * n * w, xQ)) ** 2 + (tau2 * fr(m1 * w, xQ)) ** 2)
blocks = ((n, tau), (n, tau), (m1, tau2))
Ci = [s * sqrt(u(28 * a, xQ + LB) * a * PHI) for a, s in blocks]
print('bounds for one part: C_K %.0f, C_p %.4g, C_i %.4g %.4g %.4g' % (CK, Cp, *Ci))

# The dealer certifies the key at twice its size, so that the slack of Lemma 13 is halved.
MK, Mp, Mi = int(2 * CK - 91) ** 2, int(Cp - 91) ** 2, [int(c - 189) ** 2 for c in Ci]
low = sqrt(Mp) / Cp
miss = [tail(4 * n * m, 2 * n * m * PHI * sK**2, sqrt(MK) / 2) - 7]
miss += [tail(2 * a, a * PHI, low * fr(a, xQ)) - 7 - 10 for a in (2 * n * w, m1 * w)]
miss += [tail(28 * a, a * PHI * s**2, sqrt(M)) - LB / LN2 - 10 for (a, s), M in zip(blocks, Mi)]
print('an honest part misses a certified bound with probability below 2^%.1f' % log2(sum(2**-t for t in miss)))

key = 2 * draw(2 * n * m, sK)
masks = [[draw(a, s) for a, s in blocks] for _ in range(w)]
window = np.concatenate([b for p in masks for b in p])
cases = [('key', spectral, key, MK), ('window', spectral, window, Mp)]
cases += [('mask block %d' % i, sharp, masks[0][i], Mi[i]) for i in range(3)]
for name, cert, v, M in cases:
    print(
        '%s: |delta| / allowance %.3f for an honest part, %.3g for a peaked vector of the same length'
        % (name, cert(v, M), cert(peak(v), M))
    )

# Challenges: c = c^*, ternary, degree 256; eta is the 99th percentile of the spectral norm.
half = rng.integers(-1, 2, (20000, 128))
eta = ceil(np.quantile(np.abs((half[:, :1] + 2 * half[:, 1:] @ ROOTS[:, 1:128].real.T)).max(axis=1), 0.99))


# Witness blocks as (ring elements, bound on the Euclidean length of one element). The first block of each vector is
# not committed: it is linear in the rest and in the quotient k of A p / q. Windows overlap, so each slot adds one
# mask and one window certificate.
def eu(s):
    return 1.5 * s * sqrt(PHI)


# alpha, delta, bits
spec = lambda M: [(1, sqrt(M) + 8), (1, 16 * sqrt(M) + 725), (1, 16)]
shp = lambda M: [(1, sqrt(M) + 8), (1, sqrt(7 * M / 64) + 8), (1, 875 * sqrt(M) + 14280), (1, 16)]
once = [(n * m, eu(sK)), (n * m, eu(sK * sqrt(n * PHI / 12)))] + spec(MK)
slot = [(n, eu(tau)), (m1, eu(tau2)), (n, eu(sqrt((n * tau**2 + m1 * tau2**2) * PHI / 12)))] + spec(Mp)
for M in Mi:
    slot += shp(M)
wit = once + [(Q * a, b) for a, b in slot]
m_1 = sum(a for a, _ in wit)
g1, g2, ge = 19, 1, 6
ranged = wit + [(n * m, eu(sK)), (Q * n, eu(tau))]
alpha = sqrt(sum(a * b**2 for a, b in ranged))
Be = 189 * ge * alpha
lq = ceil(log2(max(41 * PHI * sum(a for a, _ in ranged) * Be, 2 * 86 * Be**2, 2 * q * sqrt((n + m1) * PHI) * Be)))
width = [(a, g1 * eta * sqrt(m_1) * b) for a, b in wit]
lam, lo, rank = 2, 8, 40
while lo < rank:  # least rank with block size 624 for a ternary secret
    r = (lo + rank) // 2
    lo, rank = (lo, r) if lwe_block(PHI * r, PHI * r, 2.0**lq, sqrt(2 / 3)) >= 624 else (r + 1, rank)
for rows in range(1, 99):
    m_2 = rank + rows + lam + 3
    s2 = g2 * eta * sqrt(m_2 * PHI)
    beta = 8 * eta * sqrt(sum(8 * a * PHI * s**2 for a, s in width) + 8 * m_2 * PHI * s2**2)
    if rows * PHI * lq >= log2(beta) ** 2 / (4 * log2(delta(638))):
        break
assert log2(beta) < lq
z1 = sum(a * PHI * (2.57 + ceil(log2(s))) for a, s in width) / 8
rest = (
    (rows + 1 + lam + 2) * PHI * lq
    + 2 * PHI
    + m_2 * PHI * (2.57 + ceil(log2(s2)))
    + 256 * (2.57 + ceil(log2(ge * sqrt(337) * alpha)))
) / 8
print(
    'proof: eta %d, modulus of %d bits, %d ring elements in the witness (%d per slot), commitment of %d rows, '
    'Module-LWE rank %d' % (eta, lq, m_1, sum(a for a, _ in slot), rows, rank)
)
print(
    'bytes: masked witness %.1f MB, the rest %.0f kB, per slot %.0f kB' % (z1 / 1e6, rest / 1e3, (z1 + rest) / Q / 1e3)
)
print('shares that a dealer sends to ten members: %.0f MB' % (10 * (n * m + Q * (n + m1)) * size(q, 1) / 1e6))
