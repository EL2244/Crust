#!/usr/bin/env python3
"""loaded_rows.py PROCESSOR FILE..: rows of results/loaded.csv from the files narrow and sibling of beside.sh, in microseconds: median, least and greatest
over processes of the lower quartile of the call, or of the server cost (what = total)."""
import collections, csv, re, statistics, sys
cpu, *files = sys.argv[1:]
t = collections.defaultdict(list)
for run, f in ((m[1], f) for f in files for m in [re.search(r'beside-\d+-(narrow|sibling[a-z-]*)-\d+[.]csv$', f)] if m):
    for r in csv.DictReader(l for l in open(f) if l[0] != '#'):
        if int(r['n']) >= 8 and r['library'] != 'control':
            t[run, cpu, r['curve'], r['scenario'], r['work_us'], r['what'], r['op'], r['library']].append(float(r['ns' if r['what'] == 'total' else 'ns_q1']) / 1e3)
for k, v in sorted(t.items()):
    print(*k, len(v), *('%.1f' % f(v) for f in (statistics.median, min, max)), sep=',')
