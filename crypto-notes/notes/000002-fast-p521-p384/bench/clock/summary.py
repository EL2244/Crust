#!/usr/bin/env python3
"""Reads results/*/ and gives medians over processes.
summary.py pool NAME levels|trace   joins the files of the processes, results/NAME/levels-CORE.csv, into levels-pooled.csv (likewise trace)
summary.py table [NAME..]           prints the frequency levels and losses of README.md (stored in results/levels.txt)"""
import csv, glob, lzma, os, sys, collections, statistics as st
HERE = os.path.dirname(os.path.abspath(__file__))
def read(cpu, name):
    """[(rows, sums)], one pair a file; the pooled file stands for the files of the processes where these are absent"""
    out = []; files = sorted(glob.glob(f'{HERE}/results/{cpu}/{name}-*.csv') + glob.glob(f'{HERE}/results/{cpu}/{name}-*.csv.xz'))
    for f in [f for f in files if '-pooled.' not in f] or files:
        lines = (lzma.open(f, 'rt') if f.endswith('.xz') else open(f)).readlines()
        rows = list(csv.DictReader(l for l in lines if not l.startswith('#')))
        for r in rows:
            for k, v in r.items():
                try: r[k] = float(v)
                except (TypeError, ValueError): pass
        sums = [l.strip().split(',')[1:] for l in lines if l.startswith('#sum')]
        out.append((rows, sums))
    return out
def pooled(cpu, name, key, cols, least=5):
    """{key: {col: (median, min, max) over processes with at least 'least' samples, 'n': samples, 'p': processes}}"""
    d = collections.defaultdict(list)
    for rows, _ in read(cpu, name):
        for r in rows:
            if r['n'] >= least: d[tuple(r[k] for k in key)].append(r)
    return {k: dict({c: (st.median(r[c] for r in v), min(r[c] for r in v), max(r[c] for r in v)) for c in cols}, n=int(sum(r['n'] for r in v)), p=len(v)) for k, v in d.items()}
def weighted(cpu, name, key, col, ncol='n'):
    d = collections.defaultdict(lambda: [0, 0])
    for rows, _ in read(cpu, name):
        for r in rows: x = d[tuple(r[k] for k in key)]; x[0] += r[col] * r[ncol]; x[1] += r[ncol]
    return {k: (a / n if n else None, int(n)) for k, (a, n) in d.items()}
def pool(cpu, name):
    """one file in the columns of the processes' files: samples summed, every other column the median over processes"""
    key = dict(levels=('stream', 'bits', 'share', 't_us'), trace=('action', 'kept_awake', 't_us'))[name]
    files = read(cpu, name); cols = [c for c in files[0][0][0] if c not in key and c != 'n']
    show = lambda x: x if isinstance(x, str) else '%g' % x
    out = [f'# medians over {len(files)} processes; n summed', ','.join((*key, 'n', *cols))]
    for k, v in pooled(cpu, name, key, cols).items(): out.append(','.join((*map(show, k), str(v['n']), *('%.3f' % v[c][0] for c in cols))))
    sums = collections.defaultdict(list)
    for _, s in files:
        for x in s:
            if int(x[2]) > 2: sums[x[0], x[1]].append(list(map(float, x[2:])))
    for k, v in sums.items(): out.append(','.join(('#sum', *k, '%.0f' % sum(x[0] for x in v), *('%.0f' % st.median(x[i] for x in v) for i in range(1, 6)))))
    open(f'{HERE}/results/{cpu}/{name}-pooled.csv', 'w').write('\n'.join(out) + '\n')
def stream(cpu, name, share=1):
    """one stream of the experiment levels: {t_us: (clock, rate)}; the stream runs from 0 to 3000"""
    return {k[2]: (v['clock'][0], v['rate'][0]) for k, v in sorted(pooled(cpu, 'levels', ('stream', 'share', 't_us'), ('clock', 'rate')).items()) if k[:2] == (name, share)}
def shape(d):
    """level and rate late in the stream, rate at its start, end of the warm-up, time to the steady rate, to the first drop of the clock, and below 0.985 after the end"""
    during = [t for t in d if t < 3000]; late = [t for t in during if t >= 2000]; low = [t for t in d if d[t][0] < .985]
    rate = st.median(d[t][1] for t in late); start = d[0][1]
    return dict(level=st.median(d[t][0] for t in late), rate=rate, start=start, warm=min(t for t in during if d[t][1] > min(2 * start, .9 * rate)),
                steady=min(t for t in during if d[t][1] >= .9 * rate), drop=min(low, default=None), hold=max(low) + 25 - 3000 if low else None)
def loss(cpu, action):
    """median and mean loss of the scalar work after an action, less those of trials without it, over trials with the unit asleep and awake"""
    s = collections.defaultdict(list)
    for _, sums in read(cpu, 'trace'):
        for x in sums: s[x[0]].append((float(x[6]), float(x[7])))
    return [st.mean(x[i] for x in s[action]) - st.mean(x[i] for x in s['nothing']) for i in (0, 1)]
if __name__ == '__main__':
    if sys.argv[1:2] == ['pool']: pool(*sys.argv[2:4])
    elif sys.argv[1:2] == ['table']:
        for cpu in sys.argv[2:] or ('ice-lake', 'cascade-lake', 'ice-lake-8375c'):
            print(f'# {cpu}: stream, share of the issue slots, level, rate, rate at the start, then in microseconds: end of warm-up, steady rate, first drop of the clock, low after the end')
            for s, share in [(w + k, 1) for k in ('add', 'load', 'mul') for w in 'xyz'] + [('zadd', .042), ('zmul', .042)]:
                x = shape(stream(cpu, s, share)); print(s, share, *('%.2f' % x[k] for k in ('level', 'rate', 'start')), *('-' if x[k] is None else '%g' % x[k] for k in ('warm', 'steady', 'drop', 'hold')))
            for a in ('one 512-bit addition', '512-bit addition on a mispredicted path'): print(f'loss after {a}: median %.0f, mean %.0f cycles' % tuple(loss(cpu, a)))
    else: print(__doc__)
