#!/usr/bin/env python3
# The computed figures of the page's security bounds. Needs mpmath.
from mpmath import mp, mpf, log, sqrt, e
from math import comb
from os.path import abspath, dirname, join
mp.dps = 60
lg = lambda x: float(log(x, 2))
two = lambda k: mpf(2) ** k
q, n, k, l, tau, beta, g = 8380417, 256, 8, 7, 60, 120, 2 ** 18
gamma2 = (q - 1) // 32
Z, U, B = 507783, 392960, 4096
zeta, zeta2 = 2 * gamma2 + 1 + 2 ** 12 * tau, 2 * (2 ** 19 - beta)

print('One message per key')
x1, x2 = Z + tau * B + beta, U + tau * (5120 + 1024) + beta
print(' extracted norms', x1, x2, 'against', zeta, '(%.1f%%)' % (100 * max(x1, x2) / zeta))
chi = ((mpf(2) * g) ** -l + (mpf(4 * gamma2 + 1) / q) ** k) ** n
print(' lg chi %.1f' % lg(chi))
N = two(30)
print(' factors: 2e = %.2f, lg 4eN = %.1f, 16.01e = %.2f' % (2 * e, lg(4 * e * N), 16.01 * e))
Q, qt = two(127), two(94)
print(' lg eps_0 at Q = R_0 = 2^127, q_t = 2^94: %.1f' % lg(10 * Q * Q * chi ** 0.25 + Q * Q * sqrt(chi) + 73 * Q * Q * qt * two(-512)))
seed = lambda Q: 44 * 9 * Q * Q * N * two(-256)
print(' seed term, k = 3: lg %.1f at Q = 2^64, 1 at lg Q = %.1f; search for one of N seeds %.1f' % (lg(seed(two(64))), 64 - lg(seed(two(64))) / 2, (256 - lg(N)) / 2))
bits = 8 * (64 + k * n // 2)
print(' LWE term, time 4Q^2 times %d bits over 2^229: 1 at lg Q = %.1f' % (bits, (229 - lg(4 * e * N * 4 * bits)) / 2))
print(' first term, eps_ST = Q^2/2^257: 1 at lg Q = %.1f (j = 256), %.1f (j = N)' % tuple((257 - lg(2 * e * (j + 2))) / 2 for j in (256, N)))
print(' seeded hiding, one row, 2^127 queries: lg %.1f' % lg(24 * two(127) * two(-256)))
# The distance of one row from a dummy, at 2^100 keys: Theorem S(b) of notes/signing/device-shift-signer.md.
table = open(join(dirname(abspath(__file__)), '../../signing/device-shift-signer/distance.out')).read().splitlines()
at = next(i for i, s in enumerate(table) if s.startswith('adv1, by number of keys'))
row = dict(zip(table[at].split()[-7:], table[at + 1].split()[-7:]))['100.00']
print(' hiding, 2^64 rows: lg %.1f with true randomness (2^%.1f per row), %.1f for seeds' % (64 + float(row), float(row), lg(24 * two(127) * two(32) * two(-256))))
pr2 = (two(-13 * l) + (two(14) / q) ** k) ** n
print(' one reply per key: lg E p_r^2 %.0f, after the union bound %.0f' % (lg(pr2), 512 + 1056 + lg(pr2) / 2))
zh, uh = g - beta - 1 + tau * B, gamma2 - beta - 1 + tau * B
print(' second row: honest z', zh, 'u', uh, '; difference', max(Z + zh, U + uh), 'against', zeta2)
print(' collisions of 256-bit digests: lg Q = %.1f classical (Q^2/2^257), %.1f quantum (Q^3/2^256)' % (257 / 2, 256 / 3))

print('Many messages per key')
print(' a repeat of 32 random bytes among 2^64 signatures: lg %.0f in each world, %.0f in all' % (lg(two(128) / 2 * two(-256)), lg(two(128) * two(-256))))

print('The link')
reach = lambda w: (sum(x for x in w if x < 0), sum(x for x in w if x > 0), len({sum(x for i, x in enumerate(w) if m >> i & 1) for m in range(2 ** len(w))}))
pw = lambda m: [2 ** i for i in range(m)]
for name, w in ('r', pw(12) + [-4096]), ("e'", pw(12) + [1024, -5120]), ('capped r', pw(7) + [65, -192]), ("capped e'", pw(8) + [32, -287]):
    lo, hi, cnt = reach(w)
    print(' weights of', name, 'reach', lo, 'to', hi, 'with no gap' if cnt == hi - lo + 1 else 'with gaps', '; sum', sum(w))
# Theorem C.5 of notes/short-proofs/graded-tower-seal.md: N proofs, T quantum queries at depth T, C classical calls, n columns.
Np, T, C, cols, p = two(40), two(64), two(107), 51200, two(-256)
d = 2 * sqrt(T * T * Np * p) + C * Np * p + Np ** 2 * p + sqrt(2 * Np * cols * two(-384)) + Np * (2 * sqrt(T * two(-384)) + C * two(-384))
print(' hiding of wallet proofs: lg %.1f; collision term (C^2 + C T^2 + T^3)/2^256: lg %.1f' % (lg(d), lg((C * C + C * T * T + T ** 3) * p)))

print('The signature lane')
print(' weights of z and u:', 2 * Z + 1 - 2 ** 19, 2 * U - 2 ** 19)
print(' lg of the coefficients of Phi: %.1f; of qV\': %.1f; of the honest V\': %.1f' % (15 + 11 + 12 + 28 + 51, lg(q * two(100)), 117 - lg(q)))
print(' under a top: Phi/2^123 = %.0f; lg(Phi + qV\') %.2f' % (two(13 + 11) * 16 ** 4 * two(35) * 7 * two(48) / two(123), lg(7 * two(123) + q * two(103))))
ground = [(4 - 1).bit_length() + 4] + [d.bit_length() + 5 for d in (60, 2, 3)] + [(d - 1).bit_length() + 5 for d in (7, 2, 1, 3)]
ground += [(128 * ((380 + 126 * L) // 128) - 1).bit_length() + 4 for L in range(15)]
print(' grinding bits', min(ground), 'to', max(ground))

print('Supply integrity: c classical calls')
# OneY's three levels (top, batch, value proof), then the history proof and collisions of the ledger's two hashes.
a = (mpf(1) / 2 + mpf(5) / 6 + mpf(3) / 4 + mpf(1) / 2 + 1) * p
b = 3 * two(-132) + two(-215) + two(-140)
print(' the sum reaches 1 at lg c = %.1f' % lg((-b + sqrt(b * b + 4 * a)) / (2 * a)))

print('Rows for quorums, k of n:', {(kk, nn): comb(nn, kk - 1) for kk, nn in ((2, 3), (2, 16), (3, 5))})
