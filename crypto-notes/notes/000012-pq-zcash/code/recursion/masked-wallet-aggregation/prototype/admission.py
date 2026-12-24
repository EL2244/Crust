#!/usr/bin/env python3
"""admission.py times.out costs1.out : core-seconds of the seal and of the graded tower, without and with admission."""

import re, sys

seal = {}
for part in open(sys.argv[1]).read().split('== ')[1:]:
    g = int(part.split()[0])
    ms = float(re.search(r'ms/group (\S+)', part).group(1))
    seal[g] = ms, float(re.search(r'median core-seconds (\S+)', part).group(1))
tower = {}
for line in open(sys.argv[2]).read().split('short,')[0].splitlines()[2:]:
    w = line.split()
    tower[int(w[0])] = float(w[5]), float(w[6])
print('seal, admission in core-ms per group: %.2f to %.2f' % (min(seal.values())[0], max(seal.values())[0]))
print('groups  seal: without, admission, with   tower: without, admission, with')
for g in sorted(set(seal) & set(tower)):
    (ms, s), (t, u) = seal[g], tower[g]
    a = ms * g / 1000
    print(f'{g:6} {s:14.2f} {a:10.2f} {s + a:6.2f} {t:16.2f} {u - t:10.2f} {u:6.2f}')
