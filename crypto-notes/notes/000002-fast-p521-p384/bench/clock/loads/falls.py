#!/usr/bin/env python3
"""falls.py [--all] NAME=DIR...: rows of ../results/loads.csv from the files of run.sh.  A pair is a window with calls and one without.
fall_percent is the fall of the clock, loss_us that fall times the length of a round; trimmed means over the pairs, with standard errors.
Pairs that differ by 8% or more are left out.  --all keeps them, and adds cost_us, the length of a round with a call less that of a round without,
and sibling_us, the time that a sibling which works and makes no calls loses in a round."""
import collections, csv, glob, statistics as st, sys
every = sys.argv[1] == '--all'


def trimmed(v):
    v = sorted(v)[len(v) // 8:len(v) - len(v) // 8]
    return st.mean(v), st.stdev(v) * 1.35 / len(v) ** .5


length = lambda r: float(r['ns']) / float(r['rounds']) / 1e3
rate = lambda r: float(r['bunits']) / float(r['bns'])
counts = lambda load: load.split('/')[1].split(':')[0] not in ('same', 'idle', 'shell')
print('processor,build,curve,operation,load,pause_us,pairs,call_us,fall_percent,fall_se,loss_us,loss_se' + ',cost_us,cost_se,sibling_us,sibling_se' * every)
for name, folder in (a.split('=') for a in sys.argv[1 + every:]):
    pairs = collections.defaultdict(list)
    for f in glob.glob(folder + '/*.csv'):
        rows = list(csv.DictReader(l for l in open(f) if l[0] != '#'))
        for x, y in zip(rows[::2], rows[1::2]):
            on, off = (x, y) if x['arm'] == 'true' else (y, x)
            fall = 1 - float(on['ghz']) / float(off['ghz'])
            if every or abs(fall) < .08:
                pairs[on['who'], on['work'] + '/' + on['sib'], int(on['gap'])].append((float(on['callmed']) / 1e3, 100 * fall, fall * length(on), length(on) - length(off),
                    length(on) * (1 - rate(on) / rate(off)) if counts('/' + on['sib']) else 0))
    for (who, load, gap), v in sorted(pairs.items()):
        if len(v) >= 6:
            call, curve = who.rsplit('-', 1)
            build, _, op = call.partition('+')
            print(name, build, 'P-' + curve if op else '', op, load, gap, len(v), '%.1f' % st.median(x[0] for x in v),
                  '%.2f,%.2f' % trimmed([x[1] for x in v]), *('%.1f,%.1f' % trimmed([x[i] for x in v]) for i in (2, 3)[:1 + every]),
                  *['%.1f,%.1f' % trimmed([x[4] for x in v]) if counts(load) else ','] * every, sep=',')
