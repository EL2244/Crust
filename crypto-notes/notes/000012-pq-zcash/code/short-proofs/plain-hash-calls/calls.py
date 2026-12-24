#!/usr/bin/env python3
"""Calls to verify each proof on keyed and on plain calls, the room in the sixteen circuits, and the reach of a cache step."""

from circuits import *

for variant in SHAPES:
    print(variant, 'variant: calls to verify, keyed and plain')
    for child in list(SHAPES[variant]) + list(INNER[variant]):
        keyed, plain = child_calls(variant, child)
        print('  %-8s %6d %6d  %+.1f%%' % (child, keyed, plain, 100 * (plain / keyed - 1)))
print('fold (children, hiding, variables): keyed and plain')
for a in ((1, 1, 42), (2, 1, 42), (1, 1, 54), (2, 1, 54), (1, 0, 54), (8, 0, 54), (64, 0, 54)):
    print('  ', a, *fold_calls(*a))
print('81 kB variant: blocks of each circuit, keyed and plain, and the room of its shape')
for c, (used, shape, child, n, _) in CIRCUITS.items():
    s = parse(SHAPES['81 kB'][shape])
    room = ((s['k'] << sum(v[0] for v in s['levels'][1:])) >> 8 - s['levels'][0][0]) - (ZONE if s['zk'] else 1)
    plain = rest(c) + (n * fixed('81 kB', child) if n else 0) + LIFT * LIFTS.get(c, 0)
    print(
        '  %-5s %6d %6d  room %6d %s' % (c, used, plain, room, '' if plain <= room else 'over, at %d lifts' % LIFTS[c])
    )
EPOCHS = 1030  # ten years
for variant, room in (('81 kB', 3903), ('128 kB', 6527)):
    reach = {c: (room - rest(c) - fixed(variant, CIRCUITS[c][2])) // LIFT for c in LIFTS}
    print(variant, 'lifts that fit on plain calls:', reach)
    if variant == '81 kB':
        for label, r in (('keyed', LIFTS), ('plain', reach)):
            print(
                '  %s: %d epochs take %d cache steps, or one cache step and %d service steps, %d in all'
                % (
                    label,
                    EPOCHS,
                    ceil_div(EPOCHS, r['hs']),
                    ceil_div(EPOCHS - r['hs'], r['hv']),
                    1 + ceil_div(EPOCHS - r['hs'], r['hv']),
                )
            )
print('128 kB variant: Pool needs', room_needed('128 kB', fixed('128 kB', 'Pool')), 'of 6592 blocks')
print('81 kB variant: Pool needs', room_needed('81 kB', fixed('81 kB', 'Pool'), 65), 'blocks to keep 65 and 98 lifts')

# the share of modeled proving time that ../proof-codecs-split-merge/search.py charges to blocks
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../proof-codecs-split-merge'))
from search import WORD, NONCE, BLOCK

for variant, blocks in (('128 kB', 6592), ('81 kB', 3968)):
    s = parse(SHAPES[variant]['Pool'])
    code = WORD * sum((v[2] << v[1]) * ((s['R'] + 51 if l == 0 else 3 << v[0]) + 16) for l, v in enumerate(s['levels']))
    grind = NONCE * sum(2 ** v[3] for v in s['levels'])
    print(
        variant,
        'variant: blocks are %.0f%% of the modeled time of Pool'
        % (100 * BLOCK * blocks / (code + grind + BLOCK * blocks)),
    )
