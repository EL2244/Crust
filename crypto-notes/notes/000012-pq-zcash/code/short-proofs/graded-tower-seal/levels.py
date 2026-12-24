"""The commitment levels of the graded batch (Appendix B), and what published bounds give them and the seal (Appendix F).

Bits are rounded down. The bounds are those of ../folded-tower-openings/level_bits.py, in exact arithmetic.
"""

import os
import re
import sys
from fractions import Fraction

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../folded-tower-openings'))
from level_bits import bits, cited_bits, lemma5_alone, points_bits, way_unique, way_values

q = 2**128


def down(x, places=2):
    return '%.*f' % (places, int(x * 10**places + 1e-7) / 10**places)


print(
    'batch: level; agreement a, slack j; bits at samples, folds, points; points with the constants of the Lean check,'
    ' and with one column fewer; published count, and tuned'
)
for line in open(os.path.join(HERE, 'levels.tsv')):
    if line[0] == '#':
        continue
    level, R, l, n, k, t, g_points, g_folds, samples, margin = map(int, line.split()[1:])
    budget, target = 2 ** (g_folds - margin), Fraction(1, 2 ** (128 + margin))
    if samples:
        ours, lean = (way_values(q, R, l, n, k, samples, budget, 2, coarse) for coarse in (0, 1))
        at_samples, folds = down(g_folds + bits(ours[5])), ours[6]
        tuned = down(lemma5_alone(n, k, t, g_points, g_folds)[0], 1)
    else:
        ours, lean = (way_unique(R, n, k, budget, 2, coarse) for coarse in (0, 1))
        at_samples, folds, tuned = '-', Fraction(ours[3] + 2, q), '-'
    points = lambda way, columns: points_bits(n, way[0], columns, g_points, Fraction(1, q))
    assert folds <= target * 2 ** g_folds and Fraction(lean[0] - 1, n) ** t + Fraction(1, q) <= target * 2**g_points
    print(
        '  %d; %d, %d; %s, %s, %s; %s, %s; %s, %s'
        % (
            level,
            ours[1],
            ours[2],
            at_samples,
            down(g_folds + bits(folds)),
            down(points(ours, t)),
            down(points(lean, t)),
            down(points(lean, t - 1)),
            down(cited_bits(n, k, t, g_points, g_folds), 1),
            tuned,
        )
    )

seal = []
for line in open(os.path.join(HERE, '../../recursion/masked-wallet-aggregation/levels.out')):
    if m := re.match(r' +L\d R\d N(\d+) k(\d+) t(\d+) g(\d+),(\d+) a', line):
        n, k, t, g_points, g_folds = map(int, m.groups())
        seal.append((cited_bits(n, k, t, g_points, g_folds), lemma5_alone(n, k, t, g_points, g_folds)[0]))
print(
    'seal, %d folded levels: published count %s to %s, tuned %s to %s'
    % (len(seal), *(down(f(x[i] for x in seal), 1) for i in (0, 1) for f in (min, max)))
)
