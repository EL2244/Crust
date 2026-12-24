# Sizes quoted beside Theorems 1 to 3, Lemma 7, Corollary 1 and Proposition 4. Upper bounds are rounded up, bits down.
import os, sys
from math import ceil, floor, log2, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../short-proof-tower-recording'))
from table_counts import ROWS, S

p, eps = 2.0**-256, 2.0**-132
up = lambda x, k=1: '%.*f' % (k, ceil(x * 10**k) / 10**k)
dn = lambda x, k=1: '%.*f' % (k, floor(x * 10**k) / 10**k)


def root(f, lo, hi):
    for _ in range(200):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if f(2.0**m) < 1 else (lo, m)
    return lo


print('the table and its index, 6 Q (sqrt(rho) + sqrt(eta)): log2 Q, log2 rho, log2 distance')
for Q, r in ((66, 146), (66, 170)):
    print(' ', Q, -r, up(log2(6 * 2.0**Q * (2.0 ** (-r / 2) + sqrt(2.0**Q * p)))))
print('tables under G with rho = 2^-170')
for name, a in ROWS[:4]:
    print(' ', name, S(a[0], a[1], (66, 241, 12, 18, 10, 161, 12), *a[3:]))
print('log2 gates for 2^80 calls under G', dn(80 + 17.47))

dh = lambda q, c, m=2.0**31, l=16: 2 * (l + 4) * m * sqrt(q * p) + 4 * q * sqrt(m * p) + sqrt((l + 7) * m * c * p)


def phi(q, c, n=2.0**40):  # Phi' and 2 delta_2, with delta_h in place of delta_0
    eta, v, d0 = (q + c) * p, n * p, dh(q, c)
    d1 = 4 * q * sqrt(eta) + 4.3 * sqrt((q + 1) * c * eta)
    d2 = 4 * q * sqrt(v) + 2.9 * sqrt((q + 1) * c * v)
    return d0 + d1 + (1 + 2 * (d0 + d1 + sqrt(eta)) + 4 * d2 + 4 * sqrt(v)) * (2 * q + sqrt(c)) * sqrt(eps), 2 * d2


def guess(q, c):  # the bound of Theorem 2 on P_A when P_B = 1/2
    f, d = phi(q, c)
    return (dh(q, c) + d + sqrt(0.5 + f * f)) ** 2


c = 2.0**80
print("guessing a bit at q = 2^64, c = 2^80: Phi'^2", up(phi(2.0**64, c)[0] ** 2, 4), 'bound', up(guess(2.0**64, c), 3))
print(
    '  log2 q at 1/2 + 2^-20 and at 1:',
    dn(root(lambda q: (guess(q, c) - 0.5) * 2**20, 1, 90)),
    dn(root(lambda q: guess(q, c), 1, 90)),
    ' log2 c at 1, q = 0:',
    dn(root(lambda c: 0.5 + c * eps + c * c * p / 2 + dh(0, c) ** 2, 1, 140)),
)
m, q = 2.0**31, 2.0**64
print('the tests of hop 4 left out, m = 2^31, q = 2^64: log2', up(log2((2 + sqrt(2)) * m * sqrt(q * p))))
print(
    'log2 c at which 8 q^3 p / 3 reaches 1, 2^17.3 gates a call, BLAKE3 at g0 and g0/4:',
    [up(root(lambda c: 8 / 3 * (c * 2.0 ** (17.3 - g)) ** 3 * p, 1, 140)) for g in (15.85, 13.85)],
)
print('Corollary 1 with the mask terms, ab = 2^-32.4, n_m = 2^31: attempts, log2 h, log2 d')
for a in (4, 1):
    h = m * (2.0 ** (-32.4 * a) + (2**13 + 2) * a * c * p)
    print(' ', a, '%.1f' % log2(h), up(log2((2**6.5 + 4) * a * m * sqrt(q * p))))
print('Proposition 4: round error, digest bits, grinding bits over GF(2^128), fixed bits and free bytes of K,')
print('  bytes of G left by two digests and a tag of 8, log2 prefix bits of Lemma Q at 256 bits and at the width')
for e, n in ((170, 256), (180, 288), (196, 400)):
    print(' ', e, n, e - 128, n + 8, (1600 - n - 8) // 8, 128 - 2 * n // 8 - 8, 218 - e, n - 38 - e)
