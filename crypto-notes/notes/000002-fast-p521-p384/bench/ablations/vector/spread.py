#!/usr/bin/env python3
"""spread.py > ../results/spread.csv: how far the searches on one kernel differ, from ../results/*/vector-kernels.csv.
For each machine and backend: the root mean square, over the kernels with several seeds of the sets doublings, points, additions, fields and chains, of the standard deviation of the cycles over seeds, in percent of their mean."""
import collections, csv, glob, os, statistics as st
print('machine,backend,kernels,deviation_percent')
for path in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', '*', 'vector-kernels.csv'))):
    runs, by = collections.defaultdict(list), collections.defaultdict(list)
    for r in csv.DictReader(open(path)):
        if r['search'].startswith('timed') and r['set'] in 'doublings points additions fields chains'.split():
            runs[r['backend'], r['set'], r['formula'], r['kernel']].append(float(r['cycles']))
    for k, v in runs.items():
        for group in (k[0], 'all') if len(v) > 1 else ():
            by[group].append(st.variance(v) / st.mean(v) ** 2)
    for b in sorted(by):
        print(path.split(os.sep)[-2], b, len(by[b]), f'{100 * st.mean(by[b]) ** 0.5:.1f}', sep=',')
