# Hash calls and log bytes of the merge proofs with 32-byte evaluations (Section 10 and Part III),
# counted from the layouts and formats of merging-cutting-proofs-instance.md.
import os, sys
from math import ceil

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/merge-bound'))
from merge_bound import eight, k1, node, six

calls = lambda n: ceil((n + 8) / 136)  # a string of n bytes
third = lambda slots, parts: 16 * slots * (5 * (k1 - 1) + 1 + parts * k1)  # P_1 and the parts of P'
extra = lambda slots: calls(third(slots, 2)) - calls(third(slots, 1))

print(f"the second part of P': {16 * k1} bytes per slot, {16 * k1 / 136:.1f} calls")
check = {n['nm']: (n['cb'], n['calls'], n['room']) for n in six()}
check['any four'] = (4, 1736, 1776)  # Part 5
for nm, (slots, old, room) in check.items():
    print(
        f'  {nm}: Check takes {old} calls, with 32-byte evaluations {old + extra(slots)} (+{100 * extra(slots) / old:.1f}%); room {room}'
    )
wider = node('two nodes', 2, 25, 2, 40, 9, 32, 136, 15)
print(f"  two nodes with 25 blocks: Check takes {wider['calls'] + extra(2)} calls; room {wider['room']}")


def log_bytes(n, evaluation, header):
    return 62 * n['r'] + evaluation * n['cb'] + header + sum((b + 13) // 8 for b in n['b'])


base = {n['nm']: log_bytes(n, 16, 3) for n in six() + eight()}
new = {n['nm']: log_bytes(n, 32, 2) for n in six(20) + eight(20)}  # b_2 = 20 and no byte for the height
print(
    'log bytes of a node, base and variant:',
    ', '.join(f'{nm} {base[nm]} {new[nm]}' for nm in ('any one', 'any two', 'any four')),
)

# Final proofs from the table of Part 9: the first line with room for the top's calls and vectors.
FINAL = [(896, 1, 23739), (1536, 2, 28013), (1792, 1, 29507), (1792, 2, 29587)]
final = lambda J, m: min(size for room, vectors, size in FINAL if J <= room and m <= vectors)
# A payment leaves its transaction, a type byte and four digests for each of its proofs; a block adds 5 bytes.
# In fours, 910 payments take 303 merges of four and one of two.
print('bytes on chain per payment, 910 per block')
for shape, merges, m, J0, J1 in (
    ('pairs', {'any two': 909}, 2, 1509, 1591 + extra(2)),
    ('fours', {'any four': 303, 'any two': 1}, 1, 1736, 1736 + extra(4)),
):
    cell = lambda seats, log, J: round(
        524 + 1 + 248 * (1 + seats) + (sum(c * log[nm] for nm, c in merges.items()) + final(J, m) + 5) / 910
    )
    print(
        f'  {shape}: one seat {cell(1, new, J1)}, two seats {cell(2, new, J1)};'
        f' base, one seat {cell(1, base, J0)}, two seats {cell(2, base, J0)}'
    )
