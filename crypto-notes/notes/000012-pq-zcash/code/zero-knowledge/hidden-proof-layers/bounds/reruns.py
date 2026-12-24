#!/usr/bin/env python3
"""reruns.py shape.. : what the reductions of Theorems 6 and 8 are charged, and the merge round.

For each parameter set: every hidden tree as log2 of its columns and the grinding of the round that takes its cap;
log2 of the reruns n of Get for one body (m = 10) and the grinding g' at c_2 of layer 1; the length K_e of the last
vector and the grinding of the merge round. The last lines give the extremes over all the sets.
"""
import os
import re
import subprocess
import sys
from math import log2

ROUNDS = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'round_errors.py')
trees, gets, merges = [], [], []
for path in sys.argv[1:]:
    layers = [dict(x.split('=') for x in l.split()[1:]) for l in open(path) if l.startswith('layer')]
    text = subprocess.run([sys.executable, ROUNDS, path], capture_output=True, text=True, check=True).stdout
    own = []
    for p in layers[:-1]:
        for depth, threshold in (('jdep', 'thrjp'), ('dep', 'thrpin')):
            if depth in p:
                height, count = map(int, p[depth].split('x'))
                own.append((height + log2(count), 64 - log2(int(p[threshold]))))
    get = [(float(x), int(layers[1]['sy'])) for x in re.findall(r'draws of Get ([\d.]+)', text)]
    last = int(re.findall(r'tags A \d+ k (\d+)', text)[-1])
    merge = float(re.search(r'L0.merge.*grinding 2\^([\d.]+)', text)[1])
    print('%s: trees %s; Get %s; K_e %d, merge ground by %.2f' % (
        os.path.basename(path)[:-4], ', '.join('%.2f - %.0f' % t for t in own),
        ', '.join('%.2f - %d' % g for g in get) or 'none', last, merge))
    trees, gets, merges = trees + own, gets + get, merges + [(last, merge)]
print('largest tree 2^%.2f columns; caps ground by %.0f to %.0f bits; columns 2^-g at most 2^%.2f'
      % (max(n for n, g in trees), min(g for n, g in trees), max(g for n, g in trees), max(n - g for n, g in trees)))
print("g' from %d to %d; n 2^-g' at most 2^%.2f" % (min(g for n, g in gets), max(g for n, g in gets), max(n - g for n, g in gets)))
longest = max(k for k, g in merges)
print('K_e at most %d, (K_e + 1) / q = 2^%.2f; merge round ground by at most %.2f bits'
      % (longest, log2(longest + 1) - 128, max(g for k, g in merges)))
