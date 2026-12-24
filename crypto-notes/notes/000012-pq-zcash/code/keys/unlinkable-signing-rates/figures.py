# The linking advantages of Section 1, the bound on replies in Section 8, and the forger's constants in Theorem 13
from math import log, log2, comb, ceil, e, sqrt

B = lambda a, j: sum(comb(a, i) for i in range(j + 1))
lam, Q, v, z, d = 128, 2**20, 2**10, 2**18, 1 / 32
for r in (4, 5):
    BQ = B(Q, r - 1)
    K = ceil(2 * BQ / d)
    T2 = z + Q * z / d * (1 + log(1 / d)) + 2 + B(v, r - 1) * (K * z + 2 * Q * z * (1 + log(BQ / d)) + 2)
    print('r', r, 'T2<=d 2^lam', T2 <= d * 2.0**lam, 'log link', log2((1 - 6 * d) ** 2 * r / Q))
# the pool of keys: values of lam0 bits, w secrets a key, w+2 queries a key
lam0 = lam + ceil(log2(v + 1)) + 3
w = 2
while comb(w, w // 2) < 2**lam0:
    w += 2
print('key pool: lam0', lam0, 'w', w, 'keys', Q // (w + 2), 'log collision', -log2(Q // (w + 2)))


def least(lam, q, Q0, qs, z):
    cap = min(qs, 2.0**lam / (200 * lam * z * z * log(120 * lam)))
    for s in range(1, 500):
        if all(
            s * log2(16 * q * J / s) ** 2 >= 2 * J * (lam - log2(160 * lam * z))
            for J in range(1, 200)
            if ceil(max(1, 1.4 * Q0 * J / s)) * 2**J <= cap
        ):
            return s


print('least s', least(128, 2**17, 2**20, 2**64, 2**18))
w = 0
u = 1
for lam in (16, 32, 128, 512):
    for z in (1, 2, 16, 1024):
        N = 1 / (200 * lam * z * z * log(120 * lam))
        if N * 2.0**lam < 1:
            continue
        K = 8 * e / (160 * lam * z)
        y = log(40 * lam)
        w = max(w, ((2 * N + K) * z + 2 * z * N * (1 + 2 * z * (y + 1)) + 2 / 2.0**lam) * lam)
        u = min(u, 0.25 - 0.025 - (N + K) * N * lam)
print('plain-game forger: calls', w, 'success', u)

# overlap test without references, and the number of references at which v/(nu+1) equals p^2 r/Q
import math

# (Theorem 6(a) and (c) at N=2^40; the other account's N*z=2^58 queries are small against T2)
p = 1 - 6 * 2**-5
print(
    'no references',
    math.log2(p * p * 16 / 2**30 - 1 / (2**40 - 1)),
    'references',
    math.log2(2**10 / (p * p * 4 / 2**20)),
)
