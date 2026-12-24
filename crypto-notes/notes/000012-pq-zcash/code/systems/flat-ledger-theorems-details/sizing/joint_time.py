#!/usr/bin/env python3
# The block prover's work on a joint type (S5): a wallet proof without the signature, and the two-round approval proof, at K = 256.
# Each phase of the prover is fitted, as a line in the count that drives it, to the operations counted on four programs for 16 slots.
# The ratios are then applied to the count for 128 slots.
import os, sys
sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '../../../quantum-proofs/quantum-ledger-reductions-set/honest-work'))
from device_proof import two
from honest_work import BLOCK_COUNT, figures

DRIVER = {'witness': 'calls', '2: products': 'products', '2: words': 'products', '3': 'views', '5: first pass': 'calls', '5: second pass': 'calls', '5: third pass': 'calls', '5: rest': 'calls'}
runs = [BLOCK_COUNT['base', rows, 16] for rows in (9, 15, 17, 21)]; signed = runs[-1]
def fit(phase, measure, x):
    xs, ys = [r[DRIVER[phase]] for r in runs], [r[measure][phase] for r in runs]; mx, my = sum(xs) / 4, sum(ys) / 4
    return my + (x - mx) * sum((a - mx) * (b - my) for a, b in zip(xs, ys)) / sum((a - mx)**2 for a in xs)

a = two(144); t, coefficients = 144, a['k'] + a['kp']
calls = runs[0]['calls'] - 17088 // 136 + a['calls']                              # the calls on the encrypted signature go, and the approval proof's Check comes
views = runs[0]['views'] + t * (2 * 150 + 5) + coefficients + 512 + 8 * a['nodes']
column = t * (150 + 150 + 4 + 3 * 150) + 512 + 4 * a['nodes']
# The weights a_i, b_i, c_i at the opened points: 450 transforms to 9 cosets of 256 points, at 8 words or 2 x 16 x 128 gates a butterfly.
weights = {'words': 128 * 450 * 9 * 1024 * 8, 'gates': 128 * 450 * 9 * 1024 * 4096}
print('signature: calls %d, views %d, products %d' % (signed['calls'], signed['views'], signed['products']))
for label, products in (('one test a column', runs[0]['products'] + column + t * coefficients), ('the columns joined by a challenge', runs[0]['products'] + column + coefficients)):
    print('joint type, %s: calls %d, views %d, products %d' % (label, calls, views, products))
    for measure in ('words', 'gates'):
        size = dict(calls=calls, views=views, products=products); old = BLOCK_COUNT['base', 21, 128][measure]
        new = sum(old[p] * fit(p, measure, size[DRIVER[p]]) / signed[measure][p] for p in DRIVER) + weights[measure]
        rest = sum(v for p, v in old.items() if p in ('0: commit', '6', '7, 8: open'))      # the same format holds both types
        before = sum(old[p] for p in DRIVER) + rest
        print(' %s: %+.0f%%' % (measure, 100 * ((new + rest) / before - 1)), end='')
        if measure == 'words': print(', or %.0f ms a payment in place of %.0f at 910 a block' % (figures.block('base', 910)['prover_ms'] * (new + rest) / before, figures.block('base', 910)['prover_ms']), end='')
        print()
