#!/usr/bin/env python3
# A terminal's time and work over those of the proof that it replaces (the table of Section 2), and what the nonces'
# unsent bits save and cost (Section 3.3). Reads saved outputs and the shapes.
import os, re

here = os.path.dirname(os.path.abspath(__file__)) + '/..'
module = here + '/../../recursion/tower-recursive-module'
parts = dict(re.findall(r'^== ([^\n]*)\n(.*?)(?=^== |\Z)', open(here + '/blocks-times.out').read(), re.M | re.S))


def means(part):  # (elapsed, core-seconds or None) for each MEAN line
    found = re.findall(r'^MEAN .*?elapsed ([\d.]+) s(?: core-s ([\d.]+))?', parts[part], re.M)
    return [(float(a), float(b) if b else None) for a, b in found]


many, one = open(here + '/ranked/make.out').read().split('== one core')
last = (
    lambda text: sum(int(re.search(rf'^{n}: \d+ bytes.*elapsed (\d+) ms', text, re.M)[1]) for n in ('M4', 'W1')) / 1e3
)
seal = float(re.search(r'rerandomize and seal: ([\d.]+)', open(module + '/block.out').read())[1])
again = float(re.search(r'^mv: ([\d.]+)', open(module + '/times.out').read(), re.M)[1])

rows = []
for name, i in (('tower 512', 0), ('tower 3072', 2), ('tower 12288', 4)):
    rows.append((name, *means('fast')[i], means('top')[i][0], means('top, one core')[i][0]))
for name, i in (('merged, two layers', 0), ('merged, three layers', 1)):
    rows.append((name, *means('merged')[i], last(many), last(one)))
for name, i in (('cycle, two layers', 1), ('cycle, three layers', 3)):
    t, w = means('cycle')[i]
    rows.append((name, t + again, w + again, seal, seal))
print(f'rerandomizing, counted in the seal and added to the cycle\'s terminals: {again} s')
print('terminal: elapsed s, core-s | replaced proof: elapsed s, core-s | ratios of time and work')
for name, t, w, t0, w0 in rows:
    print(f'  {name}: {t:.2f} {w:.1f} | {t0:.2f} {w0:.2f} | {t / t0:.1f} {w / w0:.1f}')

shapes = ['tower-fast-512', 'tower-fast-3072', 'tower-fast-12288']
shapes += [b + '-' + n + '-layers' for b in ('merged', 'cycle') for n in ('two', 'three')]
text = ''.join(parts.values())
rounds = max(int(re.search(rf'^{s}: rounds (\d+)', text, re.M)[1]) for s in shapes)
(V,) = {int(re.search(r'\bV=(\d+)', open(f'{here}/shapes/{s}.txt').read())[1]) for s in shapes}
# terminal/base.h, Chan::chal: a nonce of at most 2^(V-1) expected tries is searched from 0, up to 64 times that number
# and 64 more. Of any other, the low V bits are searched, and the first value that passes lies in the lower half on
# average.
mean, cap = rounds << (V - 1), max(64 * (1 << (V - 1)) + 64, 1 << V)
assert mean < 2**19
print(f'unsent bits of a nonce {V}, rounds at most {rounds}, bytes at {V} bits a round {rounds * V // 8}')
print(f'calls of the search: at most {mean} on average (2^19 = {2**19}), at most {cap} in a round (2^17 = {2**17})')
