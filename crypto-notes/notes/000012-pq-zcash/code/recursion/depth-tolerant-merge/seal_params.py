#!/usr/bin/env python3
# The parameters of the final proof, as in seal.h, and every round error of Theorem 4.
import os, re, sys
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
from math import comb, isqrt
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '../../short-proofs/johnson-correlated-agreement'))
from budget import cert, lg

source = open(os.path.join(here, 'seal.h')).read()
trees = [tuple(map(int, t)) for t in re.findall(r'\{(\d+), (\d+), (\d+)\}', source)]
g = {k: int(v) for k, v in re.findall(r'G_([A-Z]+) = (\d+)', source)}
slack = [Fr(105, 100), Fr(108, 100)]  # A_l is the least integer above slack * sqrt(n_l k_l)
K, F, PP = (2**48 - 3663)**3, 2**128, 2**110 - 21

planes = [(1296, 6), (1296, 8)] + 5 * [(1296, 7)] + 3 * [(1296, 6)] + [(1634, 1), (240, 6)]
places = sum(r * p for r, p in planes)
weight = sum(r * (2**p - 1) for r, p in planes)
columns = -(-places // 2**trees[0][0])
omega = (columns - 1).bit_length()
print('places %d in %d columns; sum of 2^d = 2^%.2f; Theta below 2^%.2f; N p\' = 2^%.2f'
      % (places, columns, -lg(weight), -lg(6 * 2**52 * 128 * weight), -lg(places * PP)))
print('work bits: ' + ', '.join('%s %d' % (k.lower(), v) for k, v in g.items()))

errors, size, bad = [], [], []
print('tree      n_l    k_l      A_l  t_l  list  log2 b_l  certificate (m, B, H)')
for l, (mu, depth, t) in enumerate(trees):
    n, k = 2**depth, 2**mu
    square = slack[l]**2 * n * k
    A = isqrt(square.numerator // square.denominator)
    A += A * A < square
    b, *c = cert(n, k - 1, A)
    b += 1  # cert rounds down
    size.append(n * (A - k + 1) // (A * A - n * (k - 1)))
    bad.append(b)
    print('%4d %8d %6d %8d %4d %5d %9.2f  %s' % (l, n, k, A, t, size[l], -lg(b), tuple(c)))
    errors.append(('positions in tree %d' % l, Fr(A, n)**t / 2**g['QUERY']))

first = [('rho', Fr(2**13 * size[0], K)), ('a cubic round', Fr(3 * size[0], K)),
         ('vartheta', Fr(130 * size[0], K)), ('a round over lanes', Fr(2 * size[0], K)),
         ('upsilon', Fr(6 * size[0], PP * 2**g['UPSILON'])), ("r' or theta", Fr(7 * size[0], F)),
         ('a round of steps 3 and 5', Fr(2 * size[0], F)), ('a point on a line', Fr(size[0], F)),
         ('chi', Fr(omega * (bad[0] + size[0]), F * 2**g['COLUMNS']))]
for l in range(1, len(trees)):
    first += [('zeta at level %d' % l, Fr(comb(size[l], 2) * trees[l - 1][0], F * 2**g['SAMPLE'])),
              ('iota at level %d' % l, Fr((trees[l - 1][2] + 1) * size[l], F)),
              ('a fold at level %d' % l, Fr(bad[l] + 2 * size[l], F * 2**g['FOLD']))]
print('round errors')
for name, e in first + errors:
    print('  %-26s 2^-%.2f' % (name, lg(e)))
assert all(e <= Fr(1, 2**108) for _, e in first + errors)
print('all at most 2^-108')
