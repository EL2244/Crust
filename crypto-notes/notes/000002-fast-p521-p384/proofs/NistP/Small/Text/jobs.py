#!/usr/bin/env python3
"""jobs.py DUMP..: the summaries of the units that the programs of the dump call.  Not trusted."""
import sys
lines = [l.split() for f in sys.argv[1:] for l in open(f)]
bits, L = [int(x, 16) for x in next(l for l in lines if l[0] == 'form')[1:3]]
ops, scans = set(), set()
for l in lines:
    if l[0] in ('program', 'run', 'extra', 'batch'):
        w = [int(x, 16) for x in l[1:]]; i = 0
        while i < len(w):
            ops.add((w[i] & 255, w[i] >> 8 & 255, w[i] >> 16 & 65535, w[i] >> 32 & 65535, w[i] >> 48))
            if w[i] & 255 == 18: i += 1; scans.add(w[i] >> 32)
            i += 1
alias = lambda name, f, n, tail='': [f'{name} {f} o{n} {a} {b}{tail}' for a, b in ((f'i{n}', f'i{n}'), ('=0', f'i{n}'), (f'i{n}', '=0'), ('=0', '=0'))]
F = f'p{bits}.c:'
out = ['check fastp_check w i9 i9 ret'] + alias('wadd', 'fastp_add', 9, ' ret') + alias('reduce', 'fastp_reduce', 9)[:2]
out += [f'flip {F}flip x{L} w', f'mul {F}mul over o{L} i{L} i{L}', f'sqr {F}sqr over o{L} i{L}', f'sub {F}sub over o{L} i{L} i{L}'] + alias('add', F + 'add', L)
out += [f'set {F}set o{L} i9', f'get {F}get o9 i{L}'] + [f'canonical {F}canonical o9 i9'] * (L == 9)
size, words = (bits + 7) // 8, (bits + 63) // 64
out += [f'load_{n} fastp_set_bytes o9 I{n} #{n}' for n in range(size + 1)] + [f'store fastp_store O{size} i9 #{size} w', f'wmul fastp_mul x9 i9 i10 #{words}']
out += [f'scan_{s} {F}scan o{L} i{L * s} #{s} w' for s in sorted(scans)]
for c, n, d, a, b in sorted(ops):
    if c == 8: out += [f'four_{n}_{b & 255}_{b >> 8}_{j} machine.c:four i9 #{n} #{b & 255} #{b >> 8} #{j} ret' for j in range(0, n, 4)]
for n, p in sorted({(n & 15, d >> 11) for c, n, d, a, b in ops if c == 7}):
    out += ['divsteps modulus.c:divsteps o4 w w x1'] + [f'update{m} modulus.c:update x{n} x{n} i4 i20 #{m} #{n} #{0x5555555555555555}' for m in (0, 1)]
    out += [f'inverse fastp_inverse o9 {a} i40 #{n} #{p} #0' for a in ('i9', '=0')] + [f'early fastp_inverse o9 {a} i40 #{n} #{p} #1' for a in ('i9', '=0')]
at = next([int(x, 16) for x in l[7:]] for l in lines if l[0] == 'shape')
out += [f'fetch_{s} {F}fetch o{L} o{L} i{2 * L * s} #{s} w' for s in sorted({(b - a) // (2 * L) for a, b in zip(at, at[1:])} | {64})]
out += ['range fastp_in_range i9 i9 ret', 'below fastp_sub o9 i9 i9 ret', 'zero curve.c:is_zero i9 ret'] + [f'shift curve.c:shift_right x9 #{8 * size - bits}'] * (8 * size > bits)
out += [f'keep {F}flip x{L} #0', f'only {F}fetch o{L} o{L} i{2 * L} #1 #0']
print('\n'.join(dict.fromkeys(out)))
