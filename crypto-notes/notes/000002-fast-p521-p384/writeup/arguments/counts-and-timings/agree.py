#!/usr/bin/env python3
"""agree.py > out/agree.txt: the port bound as a predictor of cycles, over the changes of form in bench/ablations/results/CORE/vector.csv.

A change is a form against the base of its comparison. Its prediction is the change in the port bound and its outcome the change in cycles,
both in percent; as in Figure 12.1, changes are kept where both lie between -40 and +30.
gain3: predicted over 3% faster;  faster: those of them measured faster;  near, far: at most and more than five points between outcome and prediction;
wide: predicted to differ by over 10% either way;  reversed: those of them with the opposite outcome;
realised: median of outcome over prediction among the changes predicted over 15% faster.
"""
import csv, os
from statistics import median

TOP = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../bench/ablations/results')
GROUPS = [('independent', ('points', 'additions', 'fields'), None), ('chain-4', ('family',), ('4',)), ('chain-1-2', ('family',), ('1', '2'))]


def changes(rows, comparisons, at_once):
    rows = [r for r in rows if r['comparison'] in comparisons and r['bound']]
    key = lambda r: (r['comparison'], r['curve'], r['backend'], r['op'])
    base = {key(r): float(r['bound']) for r in rows if r['form'] == r['base']}
    out = [(100 * (float(r['bound']) / base[key(r)] - 1), 100 * (float(r['ratio_cycles']) - 1))
           for r in rows if r['form'] != r['base'] and (not at_once or r['at_once'] in at_once)]
    return [p for p in out if -40 <= min(p) and max(p) <= 30]


print('core group changes gain3 faster near far wide reversed realised')
for core in ('ice-lake', 'granite-rapids', 'zen-4', 'zen-5'):
    rows = list(csv.DictReader(open(f'{TOP}/{core}/vector.csv')))
    groups = [(g, changes(rows, c, a)) for g, c, a in GROUPS]
    for g, q in groups + [('all', [p for _, q in groups for p in q])]:
        near = sum(abs(a - b) <= 5 for a, b in q)
        large = [b / a for a, b in q if a < -15]
        print(core, g, len(q), sum(a < -3 for a, b in q), sum(a < -3 and b < 0 for a, b in q), near, len(q) - near,
              sum(abs(a) > 10 for a, b in q), sum(abs(a) > 10 and a * b < 0 for a, b in q), '%.2f' % median(large) if large else '-')
