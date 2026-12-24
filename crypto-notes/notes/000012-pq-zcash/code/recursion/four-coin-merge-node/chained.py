#!/usr/bin/env python3
"""Size of a typical body with two digits per response and with chained digits (Section H)."""
import sys
from math import e, log2, pi, sqrt
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'shared'))
from lattice_size import sis_block_l2

q, n, outputs, D1, D2 = 2**40 + 141, 390, 353, 213, 134
N = 128 * n
gauss = lambda count, variance: count * log2(2 * pi * e * variance) / 16


def body(k, digits, rank=6):
    """k columns, where digits(v) gives the mean squares of the digit columns for responses of mean square v."""
    masked, blocks = rank * k + 5 + 2 * k, k + 2
    cells = 8 * masked + 8 + 36 + 4 * blocks + 2  # with the copy and the low cells
    bits = [128 * 26 * slices for slices in (3, 10, 15)]
    var_z = 0
    for _ in range(500):
        var_z = 36 * (sum(digits(var_z)) + (2 * 128 * cells * 85.5 + sum(bits) / 2) / N)
    var_y = 2.5 * D1 * D2 / 4 * (var_z * N / 36) / (4 * outputs)  # a coordinate sums 2.5 coefficients on average
    h = [(N, v) for v in digits(var_z)] + 4 * [(64 * cells, 85.5)] + [(m, 1) for m in bits]
    return 640 * masked, gauss(N, var_z), gauss(4 * outputs, var_y), sum(gauss(64, m * v * v) for m, v in h)


def chained(b):
    def digits(v):
        last = (b**4 - 1) / 12
        middle = (v + last) / b**2
        return (v + middle) / b**2, middle, last
    return digits


def radius(b, rank):
    """8 Omega beta at the caps. The blocks of cells shrink with the number of masked cells, and S_t is kept."""
    cells = 128 * (1.05 * 85.5 * 8 * (9 * rank + 23) + 17**2 * 8 + 16**2 * 82)
    rest, beta_h, last = 2 * cells + 87632 + 128 * 26 * 28, 0, sqrt(N) * (b * b // 2)
    for _ in range(500):
        middle = (beta_h + last) / b
        first = (beta_h + middle) / b
        beta_h = sqrt(45 * (first**2 + middle**2 + last**2 + rest))
    return 8 * 14 * max(b * first + middle, b * middle + last)


show = lambda parts: 'masked %d, z %.0f, y %.0f, h %.0f, total %.0f' % (*parts, sum(parts))
print('Two digits, b = 21:', show(body(10, lambda v: 2 * [(21**2 - 1) / 12, v / 21**2])))
print('Chained digits. (W2) needs log2 of 32 beta^2 below 40, and the cells of a child have 780 rows.')
for rank in 6, 7, 8:
    for b in range(11, 15):
        r = radius(b, rank)
        print('  rank %d, b = %d: %s; log2 radius %.2f, block size %d, log2 32 beta^2 %.2f, rows %d'
              % (rank, b, show(body(9, chained(b), rank)), log2(r), sis_block_l2(128 * rank, N, q, r),
                 log2(32 * (r / 112)**2), 8 * (9 * rank + 23) + 90))
