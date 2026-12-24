# Section B of notes/signing/signature-redraw-floors-anytime.md: the finite form of Theorem B against the trees of
# Proposition B'.
# For a perfectly complete scheme at level lam for Q signatures, with q, v <= d, Theorem B's forger
# contradicts the level when its hypothesis holds at 2^gamma = p^2 2^lam/(16 J q) and J v <= p 2^lam/4.
# 'lower' is the least d for which no J <= min(Q, 4 isqrt(lam)) gives that contradiction, taking q = v = d.
# The last line is the number of signatures that Theorem A's forger asks of shape (ii), at its least over delta < 1/3.
from math import log, log2, comb, isqrt


def broken(lam, Q, d):
    v = d
    for J in range(1, min(Q, 4 * isqrt(lam)) + 1):
        xi = comb(J, 2) * log(v + 1) + J * log(4 * J)
        lnp = -xi - log(2 * J)
        lng = 2 * lnp + lam * log(2) - log(16 * J * d)  # gamma ln 2, with q = d
        if lng <= 0 or log(J * v) >= lnp + lam * log(2) - log(4):
            continue
        if J * (lng - 1 - log((d + 1) * J)) >= d * log(J + 1) + xi + log(4):
            return True
    return False


def lower(lam, Q):
    d = 1
    while broken(lam, Q, d):
        d += 1
    return d


def tree(lam, a, L, r0):
    k = lam
    while k < lam + 2 + log2(L * (k + 1) + 1):
        k += 1
    return k, L * (k + 1), 4 * a * k * (L - 1 + r0) + L + 2


def ceil_sqrt(n):
    r = isqrt(n)
    return r if r * r == n else r + 1


print('lam log2Q  lower  d of (i)  d of (ii)  k of (ii)')
for lam in [128, 256, 4096, 65536]:
    for lq in [0, 1, 2, 3, 4, 8, 64]:
        Q = 2**lq
        k1, _, d1 = tree(lam, 1, 1, Q)
        r0 = ceil_sqrt(2 * lam + 1)
        k2, _, d2 = tree(lam, 2, lq + r0, r0)
        # the second term of Proposition B' in shape (ii), exactly
        assert comb(Q, r0 + 1) * 2 ** (lam + 1) <= 2 ** ((lq + r0) * r0)
        lo = lower(lam, Q)
        assert lo <= min(d1, d2)
        print(lam, lq, lo, d1 if lq <= 16 else '-', d2, k2)

lam, lq = 128, 64
r0 = ceil_sqrt(2 * lam + 1)
k, v, d = tree(lam, 2, lq + r0, r0)
c = 8 * k  # key generation reads the root's two slots
q = d - c  # a run reads at least the other cells
n = 1.0
for _ in range(50):  # the least n at delta = 1/3; it grows as delta falls
    n = 24 * q * q * c * log(n * q * c + 2)
low = (log2(n) - 0.05, log2(c * (n * v) ** 2) - 0.05)  # rounded down
print('Theorem A on shape (ii), lam 128, log2Q 64: log2 n > %.1f, log2 N > %.1f' % low)
