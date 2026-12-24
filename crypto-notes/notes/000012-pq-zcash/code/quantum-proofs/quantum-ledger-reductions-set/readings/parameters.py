#!/usr/bin/env python3
# The parameters of set W's wallet proof (Sections S13 and S14): round errors, what an opening is worth, operation counts,
# bytes on chain, and how many sets of challenges one tape withstands. Bits of error are rounded down.
import os, sys
from fractions import Fraction as Fr
from math import ceil, comb, floor, log, log2, sqrt
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/ledger-readings'))
import classical, flat_bound

K0, MU, Q = 1664, 8, 2**128
k, t, width, m, A, d, masks = MU * K0, 62, 1024, 1679, 18366, 37, 16
ell = t * width
GRIND = [18] * 6 + [20]

def bits(x):
    x = Fr(x)
    shift = x.denominator.bit_length() - x.numerator.bit_length() + 64
    return shift - log2((x.numerator << shift) // x.denominator)
down = lambda x, n=1: floor(x * 10**n) / 10**n

def first_error(A=A, d=d):
    return Fr(d + 1, 2**32)**(m + 1) * comb(ell, k + 2 * m + 1) / comb(A - m - 1, k + m)

def errors(m3=128, degree=8):
    "The errors of Theorem S14.1, for a third sumcheck domain of m3 points and weights of the given degree."
    sumcheck = [Fr(5 * (n - 1), Q - n) for n in (64, 32, m3)]
    return [first_error(), Fr(degree, Q), *sumcheck, Fr(K0 + 16 * m - 1, Q - 2**64) + Fr(1, Q), Fr(A - 1, ell)**t]

def polynomials(blocks):
    "M: 64 for each row block, those for 17 wide rows in phases above 0, f' and f_M."
    return blocks * 8192 // (16 * MU) + ceil((17 * 128 - 1) / (16 * (MU - 1))) + 2

eps = errors()
print('round errors, bits:', [down(bits(e), 2) for e in eps])
print('with grinding:', [down(bits(e) + b, 2) for e, b in zip(eps, GRIND)])
for name in ('base', 'middle'):
    S = flat_bound.SETS[name]
    print('largest error with grinding,', name, down(min(b - log2(e) for e, b in zip(S['ep'], S['b'])), 2),
          '; expected grinding tries', sum(2**b for b in S['b']))
print('expected grinding tries, W', sum(2**b for b in GRIND))
print('round 2 with weights of degree 16:', bits(errors(degree=16)[1]))
print('first error: one column less in A costs %.1f bits, d = 38 costs %.1f' % (bits(eps[0]) - bits(first_error(A=A - 1)), bits(eps[0]) - bits(first_error(d=38))))

half = lambda l: log2(l / ((l + k + 1) // 2 - 1))
johnson = lambda l: log2(l / k) / 2
print('bits for one opening: base %.2f, base at the Johnson radius %.2f, W %.2f' % (half(2**16), johnson(2**16), bits(eps[6]) / t))
print("W's 62 openings: %.1f bits at half the distance, %.1f at the Johnson radius" % (down(t * half(ell)), down(t * johnson(ell))))

def eps_bar(x, slack, read):
    return max(2.0**-b * ((sqrt(e) + sqrt((1 + slack) / x))**2 + (i == read) / x) for i, (e, b) in enumerate(zip(map(float, eps), GRIND)))
for lx in (116, 112):
    print('read at round 6 in place of round 1, x = 2^%d, l = 1/2: eps-bar grows by %.2f bits' % (lx, log2(eps_bar(2.0**lx, .5, 5) / eps_bar(2.0**lx, .5, 0))))

n = k + 2 * m
decoder = lambda M: log2(M * (n * n + 2 * m * n + m * m + k * m))   # interpolation, m steps of Euclid, cofactors, division
blocks = lambda K, inputs=2: 13 + ceil(inputs * K / 64) + (inputs >= 8)  # row blocks, from Section S1 of notes/systems/flat-ledger-theorems-details.md
print('polynomials M at K = 128, 256, 512, 576:', [polynomials(blocks(K)) for K in (128, 256, 512, 576)])
print('oracle bytes for the multipliers:', (m + 1) * 4 * 4)
print('products for the multipliers at K = 256: Check %.2g, validator %.2g' % (t * polynomials(blocks(256)) * (m + 1), (m + 1) * (t + 8 + 2 * 11)))
print('decoder, log2 products, at M = 2^11: %.1f' % decoder(2**11))
big = blocks(1022, 16)
print('largest type, 16 inputs and K = 1,022: M = %d, round 5 %.1f bits, decoder %.1f'
      % (polynomials(big), down(bits(errors(m3=4 * big + 1)[4])), decoder(polynomials(big))))
gamma = lambda e: [1 + sqrt(2.0**116 * float(x) / 1.5) for x in e]
weights = lambda e: (sum(gamma(e)), sum(i * g for i, g in enumerate(gamma(e))))
print('its round 5 at x = 2^116, l = 1/2: the weights of the entry games grow by %.2f and %.2f bits; round 5 and round 6 in eps-bar: %.1f, %.1f'
      % (*(log2(a / b) for a, b in zip(weights(errors(m3=4 * big + 1)), weights(eps))),
         *(log2(2.0**-18 * (sqrt(e) + sqrt(1.5 / 2**116))**2) for e in errors(m3=4 * big + 1)[4:6])))

chain = lambda rounds, digest, cm: classical.form(dict(om=8 * cm, nm=254)) + rounds * digest
print('bytes of transaction and stub: base %.0f, W %.0f, middle at the widths of W %.0f, W with 57-byte digests %.0f'
      % (chain(6, 52, 57), chain(7, 59, 60), chain(6, 59, 60), chain(7, 57, 60)))

rows = blocks(256) * 8192
print('rows at K = 256: %d, of which %d are filled at I*' % (rows, rows - 256))
print('sets of challenges until v fixes the entry I*: %d unfilled, %d filled' % (ceil((256 + 128) / 128), ceil((rows + 128) / 128)))
print('columns that fix a polynomial whose rows are otherwise known: %d up to I*, %d up to entry 61' % (MU * (masks + 1), MU * 62))
distinct = lambda s: ell * (1 - (1 - 1 / width)**s)
print('expected distinct columns after 2, 3, 8, 9 sets:', [round(distinct(s), 1) for s in (2, 3, 8, 9)])
print('sets until k columns are expected: %d' % ceil(log(1 - k / ell) / log(1 - 1 / width)))
