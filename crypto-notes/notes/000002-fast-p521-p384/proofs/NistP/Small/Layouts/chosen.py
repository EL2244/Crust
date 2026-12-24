"""The layouts under which watch.py, strict.py, across.py, any.py and lowered.py write their modules: one for each field, or all with LAYOUTS=all."""
import os
one = dict(ifma521=1, ifma384=3, ifma128521=4, ifma128384=5, avx2521=2, avx2384=1, mulx521=3, mulx384=5, neon521=4, neon384=2, words384=3, sve521=5, sve384=1, portable521=1, portable384=5)
def pick(f): return list(range(1, 6)) if os.environ.get('LAYOUTS') == 'all' else [one[f]]
