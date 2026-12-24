#!/usr/bin/env python3
"""A bound on the error eta_0 of the table kernel in integer_core.c, in ball arithmetic.

The bound holds for every witness S = (1, ...) with b_0 < 5 and every starting point of norm at most 2^10.
Let lam be the least eigenvalue of the Gram matrix of the vectors X^i g / s_0, and beta their least Gram-Schmidt
norm. The first entry of S is 1, so these bound from below the same quantities for the basis X^i g S.

The start. Each inner product t_m has size at most 2^10 b_0, and is rounded with at most 7 floors to 44 bits.
Row i of R is pi_i / b_i^2, where pi_i is the monic polynomial of the i-th orthogonal vector, so that
lam |pi_i|^2 <= b_i^2. Its entries are within 2^-52.

The steps. While all chosen weights are positive, the chosen coordinates have b |xi + j| < 17, so the multiples
k added so far have sqrt(lam) |k| <= 2^10 + 17 sqrt(d). The entries of L are within 2^-56.

The weight. The exponent is b^2 u^2 log2(e) / 2 for u = xi + j. It is computed from u cut to 40 bits, u^2 cut to
48 bits and c within 2^-56, and is then cut to 16 bits. Two tables give the power of 2."""
from fractions import Fraction

from flint import acb, arb, ctx

from core import conj, ints, mul
from kernel import L_BITS, R_BITS, T_BITS, TABLES, factor
from sets import SETS

ctx.prec = 128
two = arb(2)


def table_error():
    """The largest |ln(m / 2^(31 - f / 2^16))| over all 2^16 fractions f."""
    coarse, fine = ([int(x) for x in t] for t in TABLES)
    worst = arb(0)
    for f in range(1 << 16):
        m = coarse[f >> 8] * fine[f & 255] >> 31
        worst = worst.max(abs((m / two ** (31 - arb(f) / 65536)).log()).upper())
    return worst


def spectrum(s):
    d = s['d']
    roots = [acb(arb(2 * i + 1) / d).exp_pi_i() for i in range(d // 2)]
    return [abs(sum(c * x ** e for e, c in s['g'].items())) ** 2 for x in roots]


def certify(s, tables):
    d, b0, start, reach = s['d'], 5, two ** 10, 17
    g = ints([s['g'].get(i, 0) for i in range(d)])
    gram = [Fraction(256 * int(x), s['s0']) for x in mul(g[None], conj(g))[0]]
    lam = min(x.lower() for x in spectrum(s)) * 256 / s['s0']
    beta = min(b2.lower() for b2, _, _ in factor(gram)).sqrt()
    t = b0 * start + 1
    k = (start + reach * arb(d).sqrt()) / lam.sqrt()
    # b times the error in u
    drift = b0 * (d * t * two ** -R_BITS + two ** -L_BITS * (1 + arb(d).sqrt() * k) + two ** -40) \
        + (d / lam).sqrt() * 7 * two ** -T_BITS
    half_log2e = 1 / (2 * arb.const_log2())
    bits = half_log2e * (2 * reach * drift + drift ** 2 + b0 ** 2 * two ** -48) + 65 ** 2 * two ** -L_BITS
    # the last cut lowers the exponent by 0 to 2^-16, which is 2^-17 on either side of a common factor
    eta = arb.const_log2() * (two ** -17 + bits) + tables
    far = ((d / lam).sqrt() * t + reach * arb(d).sqrt()) / lam.sqrt()  # |k| from any start that the kernel takes
    R = 1 / (lam.sqrt() * beta) + 1
    ok = dict(
        positive=half_log2e * 16 ** 2 + bits < 185 and 16 / beta + drift / beta < 62,
        zero=half_log2e * reach ** 2 - bits - two ** -16 > 185,
        R=R * two ** R_BITS < two ** 63 and t * two ** T_BITS < two ** 63
        and R * arb(d).sqrt() * t * two ** (R_BITS + T_BITS) < two ** 127,
        L=(b0 / beta + 1) * two ** L_BITS < two ** 63 and (R * d * t + d * far * (b0 / beta + 1)) < two ** 62,
        c=(half_log2e * b0 ** 2 + 1) * 65 ** 2 * two ** (L_BITS + 48) < two ** 127,
        products=t * max(y[2] for y in s['types'].values()) ** 2 < two ** 63,
        total=half_log2e * b0 ** 2 / 4 + 1 < 30)
    return lam, beta, drift, eta, all(ok.values())


if __name__ == '__main__':
    lg = lambda x: float((x.log() / arb.const_log2() * 100).upper().ceil().mid()) / 100
    tables = table_error()
    print('tables: relative error at most 2^%.2f over 65536 fractions' % lg(tables))
    for name, s in SETS.items():
        lam, beta, drift, eta, ok = certify(s, tables)
        print('set %s: lam > %.3f, beta > %.3f, error of a coordinate times b at most 2^%.2f, eta_0 at most 2^%.2f;'
              % (name, float(lam) - 5e-4, float(beta) - 5e-4, lg(drift), lg(eta)),
              'support and ranges hold:', ok)
