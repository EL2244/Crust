#!/usr/bin/env python3
"""copies.py PROCESSOR FILE..: a row of results/copies.csv from the files copies of beside.sh, in which a process times fifty copies of one library file.
A copy is slow if one of its calls takes over 1.1 times the median of that call over the copies in the process; low and high are the ends of these ratios."""
import collections, csv, re, statistics, sys
cpu, *files = sys.argv[1:]
for curve in ('384', '521'):
    worst = []
    for f in (f for f in files if re.search(rf'beside-{curve}-copies-\d+[.]csv$', f)):
        t = collections.defaultdict(list)
        for r in csv.DictReader(l for l in open(f) if l[0] != '#'):
            if r['library'] == 'small':
                t[r['op']].append(float(r['q1']))
        if not all(map(all, t.values())):  # a copy without samples
            continue
        worst += map(max, zip(*([x / statistics.median(v) for x in v] for v in t.values())))
    slow = [x for x in worst if x > 1.1]
    print(cpu, 'P-' + curve, len(worst), len(slow), *('%.2f' % f(slow) if slow else '' for f in (min, max)), sep=',')
