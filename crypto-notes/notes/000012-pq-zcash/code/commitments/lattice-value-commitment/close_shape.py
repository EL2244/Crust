#!/usr/bin/env python3
"""Chooses the shape of the four-round proof for a close: the fewest bytes, among shapes that bind and hide.
It also sizes the blinding and the norm bound of the leaf's two shapes."""
import sys
from itertools import product
from math import ceil, e, exp, log2, pi, sqrt
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'shared'))
from lattice_size import sis_block_l2

Q, D, WORD = 67694954581, 64, 36
WEIGHT, NORM = 88, 17    # squared norm and operator norm of a challenge
TAIL, SLACK = 13.06, 1.05  # the Gaussian tail at 2^-128; beta^2 over the mean squared norm
TARGET, TRIES = 638, 8   # block size for Module-SIS; mean number of tries
GAUSS = log2(2 * pi * e) / 2


def surplus(cols, s, k, rows, drop, drop0, masks, sr, sb):
    """Collision entropy of the blinding entries of s columns given z, less the bits that the proof shows of them."""
    ratio = lambda floor, unit: log2((floor + k * WEIGHT * unit) / (floor + (k - s) * WEIGHT * unit))
    have = cols * (s * log2(2 * sqrt(pi) * sr) - ratio(sb * sb, sr * sr) / 2)
    shown = s * (rows * (log2(Q) - drop) + (4 + masks / 2) * log2(Q)) + rows * ratio(4**drop0, 4**drop)
    return D * (have - shown)


def least_columns(k, *rest):
    return next(c for c in range(1, 999) if all(surplus(c, s, k, *rest) >= 256 for s in range(1, k + 1)))


def block(rows, log_beta):
    """Two openings with different views give a kernel vector of norm 8 NORM beta."""
    return sis_block_l2(rows * D, 2**15, Q, 8 * NORM * 2**log_beta)


def least_rows(beta, cache={}):
    key = ceil(100 * log2(beta))
    if key not in cache:
        cache[key] = next(n for n in range(12, 40) if block(n, key / 100) >= TARGET)
    return cache[key], key / 100


def shape(k, h1, h2, drop, log_sr, ratio):
    d2, d3, half, drop0 = 9 * (h1 - 1) + 1, 9 * h2, 4 * k, drop + 1
    masks = ceil(d2 / half) + ceil(d3 / half)
    # T bounds |v| for every witness and challenge, since a closer's inputs come from parties it does not trust.
    bound = NORM * k * 3.5 * sqrt(D * h1 * h2)
    alpha = next(a / 100 for a in range(100, 3000) if exp(TAIL * 100 / a + 5000 / a**2) <= TRIES)
    sw, sr = alpha * bound, 2**log_sr
    sb = ratio * sr
    var_b, var_e = sb * sb + k * WEIGHT * sr * sr, (k * WEIGHT * 4**drop + 4**drop0) / 12
    rows = 12
    while True:
        cols = least_columns(k, rows, drop, drop0, masks, sr, sb)
        need, log_beta = least_rows(sqrt(SLACK * D * (h1 * h2 * sw * sw + cols * var_b + rows * var_e)))
        if need <= rows:
            break
        rows = need
    bits = (k * rows * D * (WORD - drop) + (d2 + d3 - 1) * 4 * WORD + k * 4.5 * D * WORD + 8 * (4 * 48 + 40)
            + D * (h1 * h2 * (log2(sw) + GAUSS) + cols * (log2(var_b) / 2 + GAUSS)
                   + rows * (log2(var_e / 4**drop0 + 1 / 12) / 2 + GAUSS)))
    return bits / 8000, k, h1, h2, rows, cols, drop, drop0, log_beta, round(sw, -2), sr, sb


# Ring elements: 173 for S and one for the carries and limbs, and 58 for the bits of a fresh r.
for name, elements in ('root close', 174), ('transfer close', 232):
    found = []
    for k, h1 in product(range(1, 5), range(5, 14)):
        h2 = ceil(elements / k / h1)
        if h2 <= 2 * h1 and k * h1 * h2 < elements + 14:
            found += [shape(k, h1, h2, *rest) for rest in product(range(12, 17), range(10, 16), (4, 8))]
    print(name)
    for k in range(1, 5):
        best = min(f for f in found if f[1] == k)
        print('  %.1f kB: k %d, h1 %d, h2 %d, rows %d, blinding %d, dropped bits %d and %d, log2 beta %.2f, '
              'widths %d, %d, %d; block size %d' % (*best, block(best[4], best[8])))

print('log2 of the left side of (W), with limbs of nine digits and carries of four: %.1f' % log2(8 * 2**26 + 65537 * 2**11))

# The leaf keeps the wallet proof's 8 columns, 24 rows, dropped bits, blinding widths and slack of 1.03.
for h2, sw in (15, 55000), (18, 50200):
    cols = least_columns(8, 24, 13, 15, ceil(172 / 32) + ceil(9 * h2 / 32), 512, 5000)
    mean = D * (20 * h2 * sw**2 + cols * (5000**2 + 8 * WEIGHT * 512**2) + 24 * (8 * WEIGHT * 4**13 + 4**15) / 12)
    print('leaf, h2 %d, width %d: blinding %d, log2 beta %.2f; block size %d at log2 beta 22.97'
          % (h2, sw, cols, log2(1.03 * mean) / 2, block(24, 22.97)))
