#!/usr/bin/env python3
"""diff.py N REF IMPL...: all events of the calls of corpus.py, in each implementation against REF (STEP=k takes each k-th call)."""
import collections
from corpus import *
ref, step = load(sys.argv[2]), int(os.environ.get('STEP', 1)); L = [(x, load(x)) for x in sys.argv[3:]]; bad, n, kinds = collections.Counter(), 0, collections.Counter()
for k, c in enumerate(calls(ref, int(sys.argv[1]))):
    if k % step: continue
    a = ref.call(*c); n += 1; kinds[c[0], len(a[-1][1]) if 'verify' not in c[0] else a[-1][1][0]] += 1
    for x, I in L:
        if I.call(*c) != a: bad[x] += 1; bad[x] > 2 or print('differs', x, c[0], [len(y) for y in c[1:]])
print(n, 'calls at', SET, dict(kinds))
for x, _ in L: print(SET, os.path.basename(x), 'differ:', bad[x])
sys.exit(sum(bad.values()) > 0 or not L)
