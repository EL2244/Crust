#!/usr/bin/env python3
"""The probability that a sampler or the signing loop reaches its bound, for uniform XOF output, in rational arithmetic.
bounds.txt is the output. The limits of the standards are those of FIPS 204, Table 3, and FIPS 203, Table 4.
The figures for signing are for generated keys."""
from fractions import Fraction as F
from math import ceil, comb, log2

Q = 8380417
SETS = {44: (39, 2**17, (Q - 1) // 88, 4, 4, 2, F('4.25')),    # tau, gamma1, gamma2, k, l, eta, repetitions in Table 1
        65: (49, 2**19, (Q - 1) // 32, 6, 5, 4, F('5.1')),
        87: (60, 2**19, (Q - 1) // 32, 8, 7, 2, F('3.85'))}
MATRIX, SHORT, BALL, ATTEMPTS = 1008, 544, 272, 1024


def bits(x):
    shift = x.denominator.bit_length() - x.numerator.bit_length()
    return log2(x * 2**shift) - shift


def short_of(n, p):
    """Fewer than 256 of n candidates are accepted."""
    a, b = p.numerator, p.denominator
    return F(sum(comb(n, i) * a**i * (b - a)**(n - i) for i in range(256)), b**n)


def matrix(n): return short_of(n // 3, F(Q, 2**23))
def short(eta, n): return short_of(2 * n, F({2: 15, 4: 9}[eta], 16))
def kem(n): return short_of(n // 3 * 2, F(3329, 4096))


def ball(tau, n):
    """The n - 8 bytes after the signs do not place all tau coefficients; a byte is accepted at i with probability (i + 1) / 256."""
    ways = {256 - tau: 1}
    for _ in range(n - 8):
        ways = {i: ways.get(i, 0) * (255 - i) + ways.get(i - 1, 0) * i for i in range(256 - tau, 256)}
    return F(sum(ways.values()), 256**(n - 8))


def passing(tau, g1, g2, k, l, eta, _):
    """The probability that z and r0 pass line 23 of Algorithm 7, for uniform w."""
    b = tau * eta
    return F(2 * (g1 - b) - 1, 2 * g1)**(256 * l) * F((Q - 1) // (2 * g2) * (2 * (g2 - b) - 1), Q)**(256 * k)


print('what\tcase\tbound\tlog2 probability\tlimit of the standard\tlog2 probability')
rows = [('RejNTTPoly', 'bytes', matrix, MATRIX, 894)]
rows += [('RejBoundedPoly', f'bytes, eta = {e}', lambda n, e=e: short(e, n), SHORT, 481) for e in (2, 4)]
rows += [('SampleInBall', f'bytes, tau = {p[0]}', lambda n, p=p: ball(p[0], n), BALL, 221) for p in SETS.values()]
rows += [('Sign_internal', f'attempts, ML-DSA-{s}', lambda n, p=p: (1 - 1 / p[6])**n, ATTEMPTS, 814) for s, p in SETS.items()]
for what, case, f, bound, limit in rows:
    assert bound >= limit and f(bound) < F(1, 2**256)
    print(f'{what}\t{case}\t{bound}\t{bits(f(bound)):.1f}\t{limit}\t{bits(f(limit)):.1f}')
print(f'SampleNTT\tbytes\tnone\t\t840\t{bits(kem(840)):.1f}')

# A call reaches some bound: sums over its samplers, with the repetitions from line 23, rounded up.
print('\nset\trepetitions in Table 1\tfrom line 23\tkey generation\tsigning\tverification')
for s, p in SETS.items():
    tau, _, _, k, l, eta, r = p
    a, c = k * l * matrix(MATRIX), ball(tau, BALL)
    more = F(ceil(1000 / passing(*p)), 1000)
    calls = a + (k + l) * short(eta, SHORT), a + more * c + (1 - 1 / more)**ATTEMPTS, a + c
    print(f'ML-DSA-{s}\t{float(r)}\t{float(more)}\t' + '\t'.join(f'{bits(x):.1f}' for x in calls))

print('\nblocks of SHAKE128\tlog2 probability that SampleNTT needs more')
for n in range(3, 7):
    print(f'{n}\t{bits(kem(168 * n)):.1f}')
