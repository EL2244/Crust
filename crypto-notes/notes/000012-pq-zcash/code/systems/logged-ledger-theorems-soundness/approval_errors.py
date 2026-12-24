# The approval proof of S3: rows, the three errors of Theorem S3.2 (exact fractions) and bytes in wire form.
from fractions import Fraction as Fr
from math import comb, floor, log2

n, strata, width, l, k0, eta, s = 669 + 1443, 64, 16, 37, 32, 26, 4
ell, q = strata * width, 2**128
n1, d = n + 8 * s, k0 + l - 1
A = d + k0 + 1

lg = lambda x: log2(x.numerator) - log2(x.denominator)
bits = lambda x: floor(-10 * lg(x)) / 10          # rounded down
up = lambda a, b: -(-a // b)

rows = dict(variables=up(n + 64, 2 * k0), pads=up(34 * 8 * s, k0), Q=up(n1, k0), M0_M1=16, masks=eta)
print('rows', rows, 'total', sum(rows.values()), 'degree', d, 'A', A)

eps_gamma = Fr((d + 2) * comb(ell, d + 2), 2**(16 * eta) * comb(A, d + 1))
L = Fr(comb(ell, d + 1), comb(A, d + 1))
roots = Fr(8 * (2 * n1 + 6), q)**s
print('bad Gamma', bits(eps_gamma), 'bits; log2 L %.1f;' % lg(L), 'all r_i roots, for one tuple', bits(roots), 'bits')

# cov(A-1): the A-1 columns spread evenly, m in each stratum and one more in 'more' of them.
# The factor 1 + 2^-20 bounds the bias of drawing the strata from 32-bit numbers.
m, more = divmod(A - 1, strata)
ways = sum(comb(more, i) * comb(strata - more, l - i) * (m + 1)**i * m**(l - i) for i in range(l + 1))
cov = Fr(ways, comb(strata, l) * width**l) * (1 + Fr(1, 2**20))
print('errors in bits', bits(eps_gamma + L * roots), bits(Fr(2 * s - 2, q)), bits(cov))
print('last error by ((A-1)/ell)^l', bits(Fr(A - 1, ell)**l))

# T4 determines the entries of M0 and of the masks, the brackets one part for each r_i, and T3 one coefficient of V.
size = dict(salted_columns=l * (32 + 2 * (sum(rows.values()) - 8 - eta)),
            paths=64 * (l * int(log2(width)) + strata - l),
            R=2 * eta * (d + 1), parts=16 * 33 * s, V=16 * (A - 1), rk=112, digest_key=32)
print('bytes', size, 'total', sum(size.values()))
