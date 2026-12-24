#!/usr/bin/env python3
"""Draws the page's figure from the saved runs of the tower and the seal. Needs matplotlib."""

import os
import re
import sys

import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
SEAL = os.path.join(HERE, '../../recursion/masked-wallet-aggregation/prototype')
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(HERE, '../../shared/tachyon-sizes'))
import tachyon_sizes as tachyon

LAST = 8190
GREEN, BLUE, PINK = '#009E73', '#0072B2', '#CC79A7'


def rows(path, stop=None):
    """The lines of a table that start with a number, up to a line that starts with stop."""
    for line in open(path):
        if stop and line.startswith(stop):
            return
        if re.match(r' *\d', line):
            yield [float(x) for x in line.split()]


def steps(formats):
    """The size of the least format with room for n payments."""
    return [next(size for room, size in formats if n <= room) / 1e3 for n in range(1, LAST + 1)]


one_core = {int(r[0]): r for r in rows(HERE + '/proofs/costs1.out', 'short')}
tower = steps([(n, one_core[n][1]) for n in (512, 1536, 3072, 6144, 12288)])
seal = steps(
    [
        tuple(map(int, re.match(r'slots (\d+) .* bytes (\d+)', line).groups()))
        for line in open(SEAL + '/formats.out')
        if line.startswith('slots')
    ]
)
recursive = steps([(4095, 59_800), (8190, 2 * 59_800)])  # Appendix F of its specification
merged = [(tachyon.block(n, 4) - n * tachyon.body(4)) / 1e3 for n in range(1, LAST + 1)]
eight = list(rows(HERE + '/proofs/costs8.out'))
seal_delay = {int(r[0]): r[5] for r in rows(SEAL + '/summary.out')}

plt.rcParams.update({'svg.fonttype': 'none', 'svg.hashsalt': 'figure', 'font.family': 'sans-serif', 'font.size': 10})
figure, (left, right) = plt.subplots(1, 2, figsize=(8.6, 3.9))
n = range(1, LAST + 1)
left.loglog(n, seal, color=GREEN, label='Seal, three levels')
left.loglog(n, tower, color=BLUE, label='Tower, four levels')
left.loglog(n, recursive, '--', color=PINK, label='Recursive design, 81 kB variant')
left.loglog(n, merged, '--', color='black', label='Tachyon (estimate), with transaction identifiers')
left.set_title('Proof data in the block, kB', loc='left', fontweight='bold')
sizes = [int(r[0]) for r in eight]
right.loglog(sizes, [seal_delay[x] for x in sizes], 'o-', color=GREEN)
right.loglog(sizes, [r[5] for r in eight], 'o-', color=BLUE)
right.loglog(sizes, [r[4] for r in eight], 'o--', color=BLUE, label='Top alone, batches kept')
right.set_title('Proving delay on eight cores, seconds', loc='left', fontweight='bold')
for axis, xs, ys in (
    (left, (1, 10, 100, 1000, 10000), (10, 30, 100, 300)),
    (right, (10, 100, 1000, 10000), (0.1, 0.3, 1, 3, 10)),
):
    axis.set_xticks(xs, ['{:,}'.format(x) for x in xs])
    axis.set_yticks(ys, [str(y) for y in ys])
    axis.minorticks_off()
    axis.grid(color='#dde1e6')
    axis.set_xlabel('Payments in the block')
    axis.spines[['top', 'right']].set_visible(False)
figure.legend(loc='lower center', ncol=3, frameon=False, fontsize=9)
figure.tight_layout(rect=(0, 0.13, 1, 1))
figure.savefig(
    HERE + '/../../../notes/short-proofs/figures/graded-tower-seal-2.svg', metadata={'Date': None, 'Creator': None}
)
print('the tower is the smaller from', next(x for x in n if tower[x - 1] < seal[x - 1]), 'payments')
