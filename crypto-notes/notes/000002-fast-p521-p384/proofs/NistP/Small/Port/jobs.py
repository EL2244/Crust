#!/usr/bin/env python3
"""jobs.py F: the summaries of the crate's units, from those of the C.  Not trusted."""
import os, sys
f = sys.argv[1]; L, size, w, N = (6, 48, 6, 7) if f == '384' else (9, 66, 9, 9)
c = [l.split() for l in open(os.path.dirname(os.path.abspath(__file__)) + f'/../Text/c{f}.jobs')]
passes = next(l for l in c if l[0] == 'inverse')[-2]
out = ['check check w i9 i9 ret', 'wadd wadd o9 i9 i9', 'reduce reduce o9 i9 i9', f'flip flip o{L} i{L} w']
out += [f'{x} {x} o{L} i{L}' + f' i{L}' * (x != 'sqr') for x in ('mul', 'sqr', 'sub', 'add')] + [f'set set o{L} i9', f'get get o9 i{L}'] + ['canonical canonical o9 i9'] * (L == 9)
out += [f'load_{n} load o9 I{n} #{n}' for n in range(size + 1)] + [f'store store O{size} #{size} i9 w', f'wmul wmul o9 i9 i9 i10 #7664 #{w}']
out += [f'{l[0]} scan o{L} {l[3]} #{l[3][1:]} w' for l in c if l[0].startswith('scan_')] + [' '.join([l[0], 'four'] + l[2:]) for l in c if l[0].startswith('four_')]
out += ['divsteps divsteps o4 w w x1'] + [f'update{m} update{m} x9 x9 i4 i20 #{n} #{N} #{0x5555555555555555}' for m in (0, 1) for n in (7704, 7664)]
out += [f'{x} inverse o9 i9 i40 #{n} #{N} {passes} #{p}' for p, x in enumerate(('inverse', 'early')) for n in (7704, 7664)]
out += ['range range i9 i9 ret', 'below below o10 i9 i9', 'zero zero i9 ret'] + ['shift shift o9 i9 #7'] * (L == 9)
print('\n'.join(out))
