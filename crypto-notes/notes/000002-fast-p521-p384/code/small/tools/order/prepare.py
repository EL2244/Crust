#!/usr/bin/env python3
"""prepare.py DIR: writes to DIR the assembly with its pieces marked, their encodings, and the program search."""
import os, re, subprocess as sp, sys
D = sys.argv[1]
os.makedirs(D + '/pieces', exist_ok=True)
sp.check_call([os.environ.get('GEN', 'go')] + ['run', './gen'] * ('GEN' not in os.environ) + [D], env=dict(os.environ, PIECES=D + '/pieces'))
marked = open(D + '/machine_x86_64.S').read()
names, symbols = sorted(n for n in os.listdir(D + '/pieces') if 'L%s_begin:' % n in marked), ['']
only = re.compile(os.environ.get('ONLY', ''))
vector, apart = re.compile(r'%([xyz]mm)(\d+)'), [1, 2, 4, 3]

def assemble(lines):
    open(D + '/a.s', 'w').write(''.join('l%d: %s\n' % x for x in enumerate(lines + [''])))
    sp.check_call(['as', '-o', D + '/a.o', D + '/a.s'])
    sp.check_call(['objcopy', '-O', 'binary', '-j', '.text', D + '/a.o', D + '/a.bin'])
    raw, at = open(D + '/a.bin', 'rb').read(), {}
    for l in sp.check_output(['nm', D + '/a.o'], text=True).split('\n')[:-1]:
        at[int(l.split()[2][1:])] = int(l.split()[0], 16)
    return [raw[at[i]:at[i + 1]] for i in range(len(lines))]

def field(code, modrm, vvvv, r, shift):  # 0 for reg, 1 for vvvv, 2 for r/m
    return 0 if code[modrm] >> 3 & 7 == r and not shift else 1 if vvvv == r else 2

for name in filter(only.search, names):
    sixteen, arrive, remain, *lines = open(D + '/pieces/' + name).read().split('\n')[:-1]
    rows, long, short = [], [], []
    for l in lines:
        text, kind, values, needs = l.split(';')
        text = text.replace('|', ';')  # two instructions that move as one
        values, target = values.split(), re.search(r'\b(L\w+)\+?(\d*)', text)
        symbol = (0, 0)
        if target:
            symbols += [target[1]] * (target[1] not in symbols)
            symbol = symbols.index(target[1]), int(target[2] or 0)
            text = '.byte 0xe8, 0, 16, 0, 0' if text.startswith('call') else text.replace(target[0], '0x1000')
        kind = kind[:2] + '1' if sixteen == '1' else kind
        if values:  # with registers that differ, to see where each is encoded
            numbers = iter(apart)
            text = vector.sub(lambda m: '%' + m[1] + str(next(numbers)), text.replace('{vex3} ', ''))
            long.append('{vex3} ' + text if sixteen == '1' else '{evex} {load} ' + re.sub(r'^vmovdqu ', 'vmovdqu64 ', text))
            short.append('{vex3} ' + text.replace('vmovdqu64', 'vmovdqu') if kind[2] == '1' else 'nop')
        else:
            kind = '0 0'
            long.append(text), short.append('nop')
        rows.append((text, kind, values, sorted(set(needs.split())), symbol))
    with open('%s/%s.dat' % (D, name), 'w') as out:
        out.write('%s %d\n%d %s\n%d %s\n' % (sixteen, len(rows), len(arrive.split()) // 2, arrive, len(remain.split()) // 2, remain))
        for (text, kind, values, needs, symbol), a, b in zip(rows, assemble(long), assemble(short)):
            shift = re.match(r'vps(ll|rl|ra)d?q? ', text)
            fields = [field(a, 5 - int(sixteen), ~a[2] >> 3 & 15, apart[k], shift) for k in range(len(values))]
            if values and re.match(r'vp?blendv', text): fields[0] = 3  # the mask is in the last byte
            words = [kind, *symbol, len(values), *values, *fields, len(needs), *needs, len(a), *a, len(b), *b]
            out.write(' '.join(map(str, words)) + '\n')
marks = ['L%s_%s' % (n, end) for n in names for end in ('begin', 'end')]
open(D + '/machine_x86_64.S', 'a').write('.globl %s\n' % ', '.join(marks + symbols[1:] + ['Ltimes384plane', 'Ltimes384double', 'Ltimes384add', 'Lfastp384_base_adx', 'Lfastp384_times_adx']))
open(D + '/pieces.h', 'w').write('extern char %s;\nstatic char *const symbols[] = {0, %s};\nstatic const struct { const char *name; char *begin, *end; } pieces[] = {%s};\n' % (
    ', '.join(s + '[]' for s in marks + symbols[1:]), ', '.join(symbols[1:]), ', '.join('{"%s", L%s_begin, L%s_end}' % (n, n, n) for n in names)))
sp.check_call('cc -O2 -mno-red-zone -static -D_DEFAULT_SOURCE -Ic -Iasm -I%s -o %s/search tools/order/search.c %s/machine_x86_64.S c/*.c' % (D, D, D), shell=True)
