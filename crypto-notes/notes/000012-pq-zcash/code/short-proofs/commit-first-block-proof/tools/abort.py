# abort.py shapes.txt.. : the chance that an honest attempt aborts, for uniform challenges, and the cost of the searches.
# A line of a shape file is: name, shape, rows. Shapes with 26 fields are commit-first, those with 15 are four-layer.
# An attempt aborts if
#   - a search for positions finds no nonce below NONCES;
#   - a round ground by g bits finds no nonce below 32 * 2^g;
#   - the symbols that the decoder solves from the test rows are not determined: one 32-bit value is zero at an opened column;
#   - a sample or zeta lies in L, two samples are equal, or a challenge is zero or a non-unit.
import sys
from math import exp, log2, log1p
from positions import passing

NONCES = 0xFFF00000
ROUNDS = 128  # more than the number of ground rounds of any shape

print('shape: bits of work in each search for positions; -log2 of the chance of abort by cause; in all')
for path in sys.argv[1:]:
    for line in open(path):
        name, shape, _ = line.split()
        v = [int(x) for x in shape.split(':')[0].split(',')]
        q, tx, d, samples, g, log_kappa = v[1], v[2], v[3], v[4], v[6], v[8]
        searches = [passing(q, tx % 32, d, log_kappa, tx // 32, g)]
        if len(v) == 15:
            name, solved = 'four-layer-' + name, 0
        elif v[15] == 0:
            solved = q
        else:
            q2, tx2, d2, sa, sb, g2 = v[17], v[18], v[19], v[20], v[21], v[23]
            searches.append(passing(q2, tx2 % 32, d2, 0, tx2 // 32, g2))  # positions of the second table only have to differ
            solved, samples = q2, samples + sa + sb
        causes = {
            'positions': sum(exp(NONCES * log1p(-p)) for p in searches),
            'grinding': ROUNDS * exp(-32),
            'solved symbols': solved * 2.0**-32,
            'refused challenges': (samples + 2) * 2.0**-64 + (samples**2 + 1024) * 2.0**-128,
        }
        bits = lambda x: '%.1f' % -log2(x) if x else 'none'
        print('%s: %s; %s; %s' % (name, ', '.join(bits(p) for p in searches),
                                  ', '.join('%s %s' % (k, bits(x)) for k, x in causes.items()), bits(sum(causes.values()))))
