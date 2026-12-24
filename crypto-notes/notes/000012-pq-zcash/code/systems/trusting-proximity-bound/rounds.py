#!/usr/bin/env python3
# Further figures of notes/systems/trusting-proximity-bound.md: the rounds with a constant error,
# the size of the extractor's linear system, and the domains that divide 2^64.
# The sizes are read from bits.out and from the table of formats.
from math import floor, log2
from pathlib import Path

HERE = Path(__file__).resolve().parent


def bits(count, field_bits):
    "-log2(count / 2^field_bits), rounded down to a hundredth."
    return floor(100 * (field_bits - log2(count))) / 100


print('round | error | before grinding, grinding, after | target')
for name, count, field_bits, grinding, target in [
    ('wallet, tower, last five rounds', 6, 128, 7, 132),
    ('wallet, bounded-depth, last five rounds', 6, 128, 11, 136),
    ('block proof, sum rounds of the last level', 2, 128, 6, 132),
    ('recursive proofs, sum rounds', 2, 192, 0, 132),
]:
    b = bits(count, field_bits)
    assert b + grinding >= target
    print(f'{name} | {count}/2^{field_bits} | {b:.2f} {grinding} {b + grinding:.2f} | {target}')

sizes = []
for line in (HERE / 'bits.out').read_text(encoding='utf8').splitlines():
    cells = line.split('|')
    if len(cells) > 2 and cells[1].split()[0].isdigit():
        n, k, w, r, A = map(int, cells[1].split())
        sizes.append((r + 1 + w * (k + r), cells[0].strip()))
print('sizes', len(sizes), '- most unknowns r + 1 + w(k + r):', max(sizes)[0], 'at', max(sizes)[1])

formats = (HERE / '../../recursion/masked-wallet-aggregation-layouts/formats.md').read_text(encoding='utf8')
before_last, previous = [], None
for line in formats.splitlines():
    cells = [c.strip().replace(',', '') for c in line.strip('|').split('|')]
    if len(cells) != 8 or not cells[3].isdigit():
        continue
    if cells[0].isdigit():
        slots = int(cells[0])
    if cells[1] == 'last':
        before_last.append((slots, previous))
    previous = 1024 * int(cells[3])
divide = [slots for slots, N in before_last if 2**64 % N == 0]
print('levels before a last level', len(before_last), '- N divides 2^64 at', len(divide), 'of them, slots', *divide)
