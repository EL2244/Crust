#!/usr/bin/env python3
"""summary.py: prints the tables of README.md from results/cells.csv.
summary.py --collect RUN=DIR..: first writes results/cells.csv from the output of time.sh, and figures.csv with the shift of each class in the
runs zeros and plain-loads. RUN is main, the name of a group, cycles for a run with --options=-a, or plain-loads for a build without loads.awk; cost and cost-plain-loads are short runs."""
import csv, gzip, os, statistics, sys

HERE = os.path.dirname(os.path.abspath(__file__)) + '/results/'
if sys.argv[1:2] == ['--collect']:
    cells, figures = [], []
    for run, d in (a.split('=') for a in sys.argv[2:]):
        rows = [{'run': run} | r for r in csv.DictReader(open(d + '/cells.csv'))]
        cells += rows
        for f in csv.DictReader(gzip.open(d + '/figures.csv.gz', 'rt')) if run in ('zeros', 'plain-loads') and os.path.exists(d + '/figures.csv.gz') else ():
            if not f['cell'].startswith('control') and f['figure'] == 'mean90' and f['cls'][0].isupper() and float(f['error']):
                figures.append({'run': run, 'processor': rows[0]['processor'], 'counter': rows[0]['counter']} | f)
    for name, rows in ('cells', cells), ('figures', figures):
        out = csv.DictWriter(open(HERE + name + '.csv', 'w'), dict.fromkeys(k for r in rows for k in r), lineterminator='\n')
        out.writeheader(), out.writerows(rows)

KINDS = {'hashes': lambda s, o: s == 'sha3', 'ML-KEM': lambda s, o: s[:5] == 'mlkem', 'ML-DSA keys': lambda s, o: s[:5] == 'mldsa' and o[:4] != 'sign',
         'signing, one attempt': lambda s, o: o[:4] == 'sign' and o != 'sign_refusals', 'four attempts': lambda s, o: o == 'sign_refusals'}
short = lambda v: f'{v:.2g}' if v < 10 else f'{v:.0f}'
cells = list(csv.DictReader(open(HERE + 'cells.csv')))
best = {}  # of several runs of an operation, one that does not pass or else, among those with the most classes, the one with the lowest limit
for r in cells:
    key, rank = (r['processor'], r['lib'].split('-')[-1], r['lib'], r['set'], r['op']), (r['verdict'][:4] == 'pass', -int(r['classes']), float(r['limit_shift']))
    if r['run'] == 'main' and r['lib'] != 'control' and rank < best.get(key, ((2,),))[0]:
        best[key] = rank, r
for column, title in ('limit_shift', 'classes'), ('finer_limit', 'finer test'):
    print(f'| {title} | target | passed | ' + ' | '.join(KINDS) + ' |\n|:--|:--|--:' + '|--:' * len(KINDS) + '|')
    for where in dict.fromkeys(k[:2] for k in best):
        rows = [r for k, (_, r) in best.items() if k[:2] == where]
        limits = ([float(r[column]) for r in rows if kind(r['set'], r['op'])] for kind in KINDS.values())
        print(f"| {where[0]} | {where[1]} | {sum(r['verdict'][:4] == 'pass' for r in rows)} of {len(rows)} | "
              + ' | '.join(v and f'{short(statistics.median(v))}, {short(max(v))}' or '' for v in limits) + ' |')
    print()
print(sum(r['verdict'] != 'pass' for _, r in best.values()), 'of', len(best), 'without a limit for late calls, or not passed')
print('not passed:', *(' '.join(k) + ' ' + r['largest'] + r['finer_flag'] for k, (_, r) in best.items() if r['verdict'][:4] != 'pass'), sep='\n')
controls = [r for r in cells if r['lib'] == 'control']
print('controls not as expected:', *(f"{r['run']} {r['processor']} {r['op']} {r['verdict']} {r['finer']}" for r in controls if (r['verdict'][:4] == 'pass') != (r['op'] == 'clean')), sep='\n')
print(len(controls), 'controls\n\nother runs: verdict, cycles, limit, finer, its limit')
for r in cells:
    if r['run'] != 'main' and r['run'][:4] != 'cost' and r['lib'] != 'control':
        print(*(r[k] for k in 'run processor lib set op switch counter verdict cycles limit_shift finer finer_limit largest'.split()), sep=' | ')
print('\ncost of loads.awk, percent')
plain = {(r['processor'], r['lib'], r['set'], r['op']): float(r['cycles']) for r in cells if r['run'] == 'cost-plain-loads' and r['verdict'] != 'noisy'}
for p in dict.fromkeys(k[0] for k in plain):
    more = lambda kind: [100 * float(r['cycles']) / plain[p, r['lib'], r['set'], r['op']] - 100 for r in cells if (r['run'], r['processor'], r['set'][:4]) == ('cost', p, kind)
                         and r['verdict'] != 'noisy' and (p, r['lib'], r['set'], r['op']) in plain]
    print(p, *(f'{k} {statistics.median(more(k)):.1f}, {max(more(k)):.1f}' for k in ('sha3', 'mlke', 'mlds')), sep=' | ')
