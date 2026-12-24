#!/usr/bin/env python3
# Round errors of the polynomial-multiplier test at the 27 sizes of notes/systems/trusting-proximity-bound.md.
# The parameters are read from the Lean tables, so the output describes the rows that Lean checks.
# Bits are -log2 of an error, computed in exact arithmetic and rounded down to a hundredth.
import re
from fractions import Fraction as Fr
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE / '../../../lean/systems/trusting-proximity-bound'


def table(file, name, width):
    "The rows of the Lean list called name, each with the given number of integers."
    body = (LEAN / file).read_text(encoding='utf8').split('def ' + name, 1)[1].split(':=', 1)[1].split('\n\n', 1)[0]
    numbers = [int(x) for x in re.findall(r'\d+', body)]
    assert len(numbers) % width == 0
    return [numbers[i:i + width] for i in range(0, len(numbers), width)]


def bits(error):
    "The largest multiple of 1/100 that is at most -log2(error)."
    num, den = error.numerator ** 100, error.denominator ** 100
    n = den.bit_length() - num.bit_length()
    while num << n > den:
        n -= 1
    while num << (n + 1) <= den:
        n += 1
    return Fr(n, 100)


def show(x):
    return '%.2f' % x


def seeds(n, k, w, r, A, Q):
    "The error of the round of seeds, from plain_power_bound."
    assert w >= 1 and A >= k + 2 * r + 1 and A >= k + 3 * r and A <= n
    return Fr(w, Q) ** (r + 1) * Fr(comb(n, k + 2 * r + 1), comb(A - r - 1, k + r))


points = []      # bits of the round of query points, before grinding

print('Wallet and recursive proofs, Q = 2^64 (digitRows in StatedBits.lean)')
print('proof | n k w r A | seeds | zeta, grinding | points t, before grinding, grinding, after | target')
names = ['wallet, tower V', 'wallet, tower S', 'wallet, bounded-depth V', 'wallet, bounded-depth S',
         'recursive, Pool', 'recursive, Seal', 'recursive, Big', 'recursive, Mid']
targets = [132, 132, 136, 136, 132, 132, 132, 132]
for name, target, row in zip(names, targets, table('StatedBits.lean', 'digitRows', 14), strict=True):
    n, k, w, r, A, t, k2, H, lgF, gz, gp = row[:11]
    s = bits(seeds(n, k, w, r, A, 2 ** 64))
    z = bits(Fr(H + r - 1, 2 ** lgF))
    p = bits(Fr(max(A, k2 + r) - 1, n) ** t + Fr(t, 2 ** lgF))   # one point a stratum, and the merging challenge
    assert min(s, z + gz, p + gp) >= target
    points.append(p)
    print(name, '|', n, k, w, r, A, '|', show(s), '|', show(z), gz, '|', t, show(p), gp, show(p + gp), '|', target)

print()
print('Block proof, Q = 2^128, 8 bits of grinding at the seeds, target 132 (sealRows in SealLastLevel.lean)')
print('slots | n k w r A | seeds before grinding | points t, before grinding, grinding, after')
rows, least = table('SealLastLevel.lean', 'sealRows', 8), []
for slots, R, n, k, t, g, A, r in rows:
    n *= 1024
    s = bits(seeds(n, k, 2 ** R, r, A, 2 ** 128))
    p = bits(((A - 1) * (Fr(1, n) + Fr(1, 2 ** 64))) ** t)       # 64-bit numbers reduced modulo n
    assert s + 8 >= 132 and p + g >= 132
    points.append(p)
    least.append((s, slots))
    print(slots, '|', n, k, 2 ** R, r, A, '|', show(s), '|', t, show(p), g, show(p + g))

print()
print('sizes', len(points))
print('block proof, seeds before grinding: least', show(min(least)[0]), 'at', min(least)[1], 'slots; greatest',
      show(max(least)[0]), 'at', max(least)[1])
print('points before grinding, all sizes:', show(min(points)), 'to', show(max(points)))

# The rows of the block proof are the last levels in the table of formats.
formats = (HERE / '../../recursion/masked-wallet-aggregation-layouts/formats.md').read_text(encoding='utf8')
listed = []
for line in formats.splitlines():
    cells = [c.strip().replace(',', '') for c in line.strip('|').split('|')]
    if len(cells) == 8 and cells[0].isdigit():
        slots = int(cells[0])
    if len(cells) == 8 and cells[1] == 'last':
        R, n, k, t = map(int, cells[2:6])
        g = int(cells[6].split(';')[1])
        A, r = map(int, cells[7].split(';'))
        listed.append([slots, R, n, k, t, g, A, r])
print('sealRows equals the last levels of formats.md:', listed == rows)
assert listed == rows
