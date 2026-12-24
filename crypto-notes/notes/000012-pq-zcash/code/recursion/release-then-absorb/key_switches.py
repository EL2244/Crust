#!/usr/bin/env python3
"""The two modulus switches under Lemma 45, built at full size. The output is in key_switches.out.

Both relate the node's key, of rank 4 modulo p, to a published instance through an integer matrix G that
acts on the rows of the key. So both respect the ring, and a kernel vector of A is one of G A. The random
mixing of the key's rows, and the rejection step that evens out the fibers, are not built."""

import random
from fractions import Fraction
from itertools import product
import numpy as np
from mpmath import floor, matrix, mp, mpf, nint, sqrtm

p = 2**254 + 45560315531419706090280762371685220353
random.seed(1)


def rounded(x, y):
    """The integer nearest to x / y."""
    return (2 * x + y) // (2 * y)


# First route: 4 rows modulo p give 21 rows modulo q. Each row gives five digits as in Lemma M+, which leave
# 2^14 or 2^14 + 1 values open. The last row reads those four leftovers as one number of 56 bits.
q, K = 2**48 - 59, 2**14
LAST = [(p >> 56) * K ** (3 - j) for j in range(4)]


def switch_down(a):
    """The 21 entries modulo q, and q G a / p minus its rounding."""
    rows = [q**i * x for x in a for i in range(5)] + [sum(c * x for c, x in zip(LAST, a))]
    near = [rounded(q * x, p) for x in rows]
    return [n % q for n in near], [float(Fraction(q * x, p) - n) for x, n in zip(rows, near)]


def fiber(entries):
    """All inputs modulo p that give these 21 entries. The reduction lifts an entry of the instance to one of them."""
    spans = []
    for j in range(4):
        n = 0
        for digit in entries[5 * j : 5 * j + 5]:  # each rounding refines the one before by a balanced digit
            n = q * n + (digit + q // 2) % q - q // 2
        lo, hi = -((-(2 * n - 1) * p) // (2 * q**5)), ((2 * n + 1) * p - 1) // (2 * q**5)
        spans.append((lo, hi - lo + 1))
    base, n = sum(c * lo for c, (lo, _) in zip(LAST, spans)), entries[20]

    def offsets(j, lo, hi):
        """Offsets k_j, ..., k_3 within their spans whose weighted sum lies in [lo, hi]."""
        if j == 4:
            return [[]] if lo <= 0 <= hi else []
        rest = sum(c * (size - 1) for c, (_, size) in zip(LAST[j + 1 :], spans[j + 1 :]))
        first, last = max(0, -((rest - lo) // LAST[j])), min(spans[j][1] - 1, hi // LAST[j])
        return [
            [k] + more for k in range(first, last + 1) for more in offsets(j + 1, lo - k * LAST[j], hi - k * LAST[j])
        ]

    lo, hi = -((-(2 * n - 1) * p) // (2 * q)), ((2 * n + 1) * p - 1) // (2 * q)
    shift = (lo - base) // p * p
    found = [ks for m in (-1, 0, 1) for ks in offsets(0, lo - base - shift + m * p, hi - base - shift + m * p)]
    return [[(start + k) % p for (start, _), k in zip(spans, ks)] for ks in found]


targets = [[random.randrange(q) for _ in range(21)] for _ in range(2000)]
fibers = [fiber(t) for t in targets]
lifts = [switch_down(random.choice(f)) for f in fibers]
errors = np.array([e for _, e in lifts])
print('21 rows modulo 2^48 - 59, lifted to 4 rows modulo p')
print('  fiber sizes of 2,000 uniform targets:', sorted({len(f) for f in fibers}))
print('  lifts that map back to their targets: %d' % sum(t == back for t, (back, _) in zip(targets, lifts)))
print('  share of rows that leave 2^14 + 1 values: 2^%.1f' % np.log2(float(Fraction(p, q**5) - K)))
print(
    '  12 times the variance of the error: %.3f in the digit rows, %.3f in the last'
    % (12 * (errors[:, :20] ** 2).mean(), 12 * (errors[:, 20] ** 2).mean())
)

# Second route: 32 rows modulo Q go to 4 rows modulo p. Coefficients c and c + 32 of a ring element form a
# Gaussian integer, with X^32 as i, so four rows give a block of eight integers. E8 has rank 4 over Z[i].
# Let S be the square root of its Gram matrix. Both S and its inverse are bases of one copy of E8.
Q = 55473438037
mp.prec = 600
BASIS = (1, 1, 1, 1), (0, 1 + 1j, 0, 1 + 1j), (0, 0, 1 + 1j, 1 + 1j), (0, 0, 0, 2)  # sqrt(2) E8
T = np.array([[f(u * z) for z in v for f in (np.real, np.imag)] for v in BASIS for u in (1, 1j)]).T
GENERATORS = np.array([[1] * 8, [0] * 4 + [1] * 4, [0, 0, 1, 1] * 2, [0, 1] * 4])
CODE = np.array([np.dot(c, GENERATORS) % 2 for c in product((0, 1), repeat=4)])
GRAM = np.rint(T.T @ T / 2).astype(int)
assert round(np.linalg.det(GRAM)) == 1
S = sqrtm(matrix(GRAM.tolist())).apply(mp.re)
b = mpf(p) ** (mpf(1) / 8)
# block i + 1 of G is B[i] times block i
B = [(b * (S**-1 if i % 2 else S)).apply(nint) for i in range(7)]
G = [mp.eye(8)]
for step in B:
    G.append(step * G[-1])
B_INV = [step**-1 for step in B]
J = np.kron(np.eye(4), [[0, -1], [1, 0]])
assert all(step * matrix(J.tolist()) == matrix(J.tolist()) * step for step in B)  # linear over Z[i]
# S^k in the coordinates of the code, up to a rotation and sqrt(2)
TO_E8 = {1: T, -1: T @ np.linalg.inv(GRAM)}


def nearest(w, k):
    """The integer vector u that makes S^k (u - w) shortest."""
    whole = w.apply(floor)
    x = TO_E8[k] @ np.array([float(v) for v in w - whole])
    points = CODE + 2 * np.rint((x - CODE) / 2)
    point = points[((points - x) ** 2).sum(axis=1).argmin()]
    return whole + matrix(np.rint(np.linalg.solve(TO_E8[k], point)).tolist())


def switch_up(blocks):
    """An a modulo p with G a / p near the eight blocks over Q. A uniform offset makes a uniform."""
    target = [matrix([(x + mpf(random.random()) - 0.5) / Q for x in block]) for block in blocks]
    y = target[7]
    for i in reversed(range(7)):
        y = B_INV[i] * (y + nearest(B[i] * target[i] - y, 1 if i % 2 else -1))
    return nearest(p * y, 1)


errors = []
for _ in range(1500):
    blocks = [[random.randrange(Q) for _ in range(8)] for _ in range(8)]
    a = switch_up(blocks)
    diff = [G[i] * a / p - matrix(blocks[i]) / Q for i in range(8)]
    errors.append([float((x - nint(x)) * b) for block in diff for x in block])
errors = np.array(errors)
cov = errors.T @ errors / len(errors)
print('32 rows modulo %d, by E8' % Q)
print(
    '  variance of the error in units of p^(-1/4): %.4f, expected %.4f, against %.4f for coordinates'
    % (cov.trace() / 64, 929 / 12960 + float(b / Q) ** 2 / 12, (1 + float(b / Q) ** 2) / 12)
)
print('  by block:', ' '.join('%.4f' % cov.diagonal()[8 * i : 8 * i + 8].mean() for i in range(8)))
print(
    '  largest covariance of two coordinates: %.4f, sampling deviation %.4f'
    % (abs(cov - np.diag(cov.diagonal())).max(), cov.trace() / 64 / len(errors) ** 0.5)
)
