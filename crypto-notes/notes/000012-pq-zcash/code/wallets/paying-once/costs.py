"""Counts behind the page on paying a debt once: room in the circuits, and the reads of a host that validates.

Sizes come from the saved outputs of the recursive design's programs.
"""

import os
import re

CODE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../..')
BLOCK_SECONDS, EPOCH, WORD_BITS = 75, 4096, 256
PER_DAY = 86400 // BLOCK_SECONDS
FLOOR, TREE = 2 * 32 + 1, 4 * (74 - 57)  # hash calls that each edit adds to a group
FRAMING = 13 + 32 + 1  # bytes around a block proof, as in the specification's options.py
LOAD = 10  # payments per second


def read(path, pattern):
    with open(os.path.join(CODE, path)) as f:
        return [int(x) for x in re.search(pattern, f.read(), re.M).groups()]


print(f'Collision of words: 2^{WORD_BITS / 2:.0f} classical, 2^{WORD_BITS / 3:.1f} quantum queries')
print(f'Two epochs: {2 * EPOCH} blocks, {2 * EPOCH / PER_DAY:.1f} days')

print(f'Hash calls in the circuits that check the action statement; the edits add {FLOOR} and {TREE}')
for variant, name in (('81 kB', 'seeded'), ('128 kB', 'cube-root')):
    path = f'shared/recursive-proof/circuits-{name}.out'
    (history,) = read(path, r'^ *pay: file \d+, calls (\d+)')
    print(f'  {variant}: history proof {history}')
    for circuit in ('pay', 'val'):
        room, frame, relation = read(path, rf'^ *{circuit} +\d+: \[(\d+), (\d+), (\d+)')
        used = frame + relation
        print(f'    {circuit}: {used} of {room}, {room - used - FLOOR - TREE} left after both edits')

print(f'A host that validates, 128 kB variant, {LOAD} payments per second')
(proof,) = read('short-proofs/self-verifying-proof-coding/search.out', r'^cube root 12,.* accumulator (\d+)')
proof += FRAMING
(most,) = read('systems/recursive-design-specification/options/options.out', r'^  128 kB: (\d+)')
(scan,) = read('systems/daily-reads/reads.out', r'^scanning wallet: MB a day at 10 and 6.7 a second (\d+)')
sets = read('systems/recursive-design-specification/limits/limits.out', r'^Stored words .*\n +(\d+) (\d+)')
print(f'  block proofs of {proof} bytes, GB a day: {proof * PER_DAY / 1e9:.2f} at one a block, ', end='')
print(f'{most * proof * PER_DAY / 1e9:.2f} at {most}')
print(f'  scan and proofs, TB for each year of chain: {(scan * 1e6 + proof * PER_DAY) * 365.25 / 1e12:.2f}')
print(f'  validators\' sets, GB: {sets[0] * LOAD / 1e3:.1f} to {sets[1] * LOAD / 1e3:.1f}')
