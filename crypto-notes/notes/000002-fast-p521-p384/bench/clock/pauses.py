#!/usr/bin/env python3
"""pauses.py DIR: medians over the processes of pauses.sh run, in thousands of cycles at the scalar clock (time multiplied by the clock of scalar code).
Warm rows give the lower quartile of a call and the clock read beside the calls, the others the server cost.
In the scenarios busy-* the other thread of the core works and slows the clock probe, so they take the scalar clock of the other processes.
The row control is a scalar loop of 60 thousand cycles timed where the call would be."""
import collections, csv, glob, os, re, statistics, sys

t, head, files = collections.defaultdict(list), collections.defaultdict(set), []
for f in sorted(glob.glob(sys.argv[1] + '/pauses-[35]*.csv')):
    text = open(f).read().split('\n')
    files.append((re.search('busy-[a-z]+|$', os.path.basename(f))[0], dict(l[2:].split(': ', 1) for l in text if l.startswith('# ') and ': ' in l), text))
alone = statistics.median(float(h['scalar_ghz']) for busy, h, _ in files if not busy)
for busy, h, text in files:
    for k in () if busy else ('model name', 'virtual machine', 'scalar_ghz'):
        head[k].add(h.get(k) or h['CPU part'])
    for r in csv.DictReader(l for l in text if l[:1] != '#'):
        if 'library small-go' in h and r['library'] != 'small-go':
            continue      # these processes run on two cores
        if r['what'] == ('call' if r['scenario'] == 'warm' else 'total') and int(r['n']) >= 8:
            ns = float(r['ns_q1' if r['what'] == 'call' else 'ns'])
            t[r['curve'], r['op'], r['library'], busy or r['scenario'], int(r['work_us'])].append((ns * (alone if busy else float(h['scalar_ghz'])) / 1000, ns / 1000, float(r['ghz'])))
for k, v in head.items():
    print('#', k + ':', *sorted(v))
print('curve,op,library,scenario,pause_us,processes,kcycles,low,high,us,ghz')
for k in sorted(t, key=lambda k: k[:3] + (['warm', 'scalar', 'copy', 'busy-ecdh', 'busy-shell'].index(k[3]), k[4])):
    c = [x[0] for x in t[k]]
    print(*k, len(c), *('%.1f' % x for x in (statistics.median(c), min(c), max(c), statistics.median(x[1] for x in t[k]))),
          '%.2f' % statistics.median(x[2] for x in t[k]) if k[3] == 'warm' else '', sep=',')
