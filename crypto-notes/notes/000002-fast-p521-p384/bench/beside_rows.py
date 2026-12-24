#!/usr/bin/env python3
"""beside_rows.py MACHINE FILE..: rows of results/verified-garbage-cores.csv from the files warm, slow, go and versus of beside.sh: median, least and greatest over
processes of the lower quartile, in microseconds.  Warm rows of small-go are less the way into Go (operation nothing); the other rows include it.
The suffix +go marks Verified Garbage in the processes of small-go, +c it and AWS-LC in those of versus, where a row of scalar-1000 is the server cost; small has rows from versus only."""
import collections, csv, re, statistics, sys
machine, *files = sys.argv[1:]
t = collections.defaultdict(list)
for f in (f for f in files if re.search(r'beside-\d+-(go-|versus-)?(warm|slow|cold|work)-\d+[.]csv$', f)):
    rows = [r for r in csv.DictReader(l for l in open(f) if l[0] != '#') if (r['what'] == 'total') == (r['scenario'] == 'scalar') and int(r['n']) >= (5 if 'versus' in f else 8) and r['library'] != 'control']
    ns = {(r['scenario'], r['curve'], r['op'], r['library']): float(r['ns' if r['what'] == 'total' else 'ns_q1']) for r in rows}
    go = any(k[3] == 'small-go' for k in ns)
    for (s, curve, op, lib), v in ns.items():
        if 'versus' in f:
            t[s.replace('scalar', 'scalar-1000'), curve, op, lib + '+c' * (lib != 'small')].append(v / 1e3)
        elif lib not in ('small', 'small-rust') and (not go or lib != 'aws-lc'):
            less = ns[s, curve, 'nothing', lib] if go and s == 'warm' and op != 'nothing' else 0
            t[s, curve, op, lib + '+go' * (go and lib != 'small-go')].append((v - less) / 1e3)
order = lambda x: (['warm', 'cold-mem', 'sleep', 'scalar-1000'].index(x[0][0]), x[0])
for (s, curve, op, lib), v in sorted(t.items(), key=order):
    print(machine, lib, curve, op, s, len(v), *('%.2f' % x for x in (statistics.median(v), min(v), max(v))), sep=',')
