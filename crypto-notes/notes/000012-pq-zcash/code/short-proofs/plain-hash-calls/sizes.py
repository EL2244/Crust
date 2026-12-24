#!/usr/bin/env python3
"""sizes.py < shapes.out : bytes, calls, room and model time of each shape.

The long form sends all that a circuit reads. The short encoding is padded to a length that 99% of proofs fit.
Both come from ../../shared/row-tails/wire.py, with the elements that the short switch and the cubic front change.
"""

import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, '../../shared/row-tails'), os.path.join(HERE, '../proof-codecs-split-merge')]
import wire
from search import WORD, NONCE, BLOCK
from circuits import *

blocks = lambda s: (s['k'] << sum(v[0] for v in s['levels'][1:])) >> 8 - s['levels'][0][0]


def time(s, block, trim):
    code = sum(
        (n << v[1]) * ((s['R'] + 51 * s['zk'] if l == 0 else (3 << v[0]) - trim) + 16)
        for l, (v, n) in enumerate(zip(s['levels'], s['strata']))
    )
    return WORD * code + NONCE * sum(2 ** v[3] for v in s['levels']) + block * BLOCK * blocks(s)


for line in sys.stdin:
    name, text = line.split()
    variant, label = name.split('-')[0] + ' kB', name.split('-', 1)[1]
    s = parse(text.removeprefix('3:'))
    short, cubic = not label.startswith('plain'), label.startswith('cubic')
    block = float(label.split('-')[1][:4]) if cubic else 1.0
    change = 24 * (-46 * short + cubic * (63 + s['b'] + 8 + 2 + s['zk']))
    m = wire.model(text).split()
    calls = proof_calls_plain(s, short, cubic)
    out = '%s long %d mean %d padded %d time x%.2f' % (
        name,
        int(m[1]) + change,
        float(m[3]) + change,
        -(-(int(m[7]) + change) // 50) * 50,
        time(s, block, 3.5) / time(parse(SHAPES[variant]['Pool' if s['zk'] else 'Seal']), 1.0, 0),
    )
    if s['zk']:
        out += ' calls %d blocks %d of %d lifts %d %d' % (
            calls,
            room_needed(variant, calls, 65 if 'reach' in name else None),
            blocks(s),
            *((blocks(s) - ZONE - rest(c) - fixed(variant, CIRCUITS[c][2])) // LIFT for c in LIFTS),
        )
    print(out)
