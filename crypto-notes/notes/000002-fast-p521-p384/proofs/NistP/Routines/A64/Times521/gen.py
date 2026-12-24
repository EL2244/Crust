#!/usr/bin/env python3
"""gen.py SMALL [check]: text, stages and certificates of [k]P on P-521 for AArch64, from the directory of the code; needs symx64, stagex and lanex on PATH."""
import os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); PROOFS = os.path.realpath(HERE + '/../../../..')
sys.path.insert(0, PROOFS + '/tools-machine')
from pieces64 import *
os.chdir(HERE)
NAME = 'fastp521_core_mul_a64_v2'
t = re.sub(r'/\*.*?\*/', '', open(sys.argv[1] + '/asm/machine_aarch64.S').read(), flags=re.S)
lines = lambda s: [re.sub(r'^(address|adr) ', 'FASTP_ADR ', l.strip()).replace('hint #25', 'nop').replace('hint #29', 'nop') for l in s.split('\n') if l.strip() and not l.strip().startswith('.cfi')]
put = lambda ls: ''.join((l if l.endswith(':') or l.startswith('FASTP') else '  ' + l) + '\n' for l in ls)
a = t.index('\nL%s:' % NAME); b = t.index('\trodata\n', a)
leaves = [t[m.start():t.index('\tret\n', m.start()) + 5] for m in re.finditer(r'^Lleaf521_\w+:', t, re.M)]
text = '#include "fastp_asm_a64.h"\n/* Cut by gen.py; do not edit. */\nFASTP_TEXT %s\n  .p2align 6\n%s:\n%s%sFASTP_RODATA %s\n%s' % (NAME, NAME, put(lines(t[a:b])[1:]), ''.join(put(lines(l)) for l in leaves), NAME,
    put(lines(t[b:t.index('\t.text', b)].split('rodata\n', 1)[1])).replace('.p2align 6', '.p2align 6, 0x0'))
open('times.S', 'w').write(text)
T, TIGHT, MEM = Text(text), above(128), 1024
TWICE, ROWS = [2 * h for h in TIGHT], MEM + 4096
F0 = ROWS + 96 * 160; A, POINT = F0 + 320, F0 + 640; K, R = POINT + 224, POINT + 320
USES = 'slr slr sr slr slr sl sl s s l l l l l l'.split()
low, high = -M58, 2 * M58
WIDE = [low + ((0 - high + M58 >> 58) << (i == 0)) - 4 for i in range(9)], [high + 4 + ((column(TIGHT, TIGHT, (i + 8) % 9) - low >> 58) << (i == 0)) for i in range(9)]


def factor(d, name, o, uses, hi, dense=True):
    """the words of a factor: its limbs times 8 (16 where they are there doubled only), and the sums that its uses read"""
    there = [n for n in range(15) if set(uses) & set(USES[n])]
    place = {w: o + 16 * (there.index(k // 2) if dense else k // 2) + 8 * (k % 2) for k, w in enumerate(WORDS) if k // 2 in there and (w != 'd6' or uses != 'r')}
    main = ['a%d' % i if 'a%d' % i in place else 'd%d' % i for i in range(9)]
    two = [w[0] == 'd' for w in main]
    more = [w for w in place if w not in main]
    out = ['%s %s %s %s : %s' % (d, name, 'doubled' if any(two) else 'r58/8', at('B0', map(place.get, main)), span([0] * 9, [8 * h << x for h, x in zip(hi, two)]))]
    out += ['%s dvd %d : %s' % (d, 8 << x, ' '.join('%s.%d' % (name, i) for i in range(9) if two[i] == x)) for x in sorted(set(two))]
    if more: out.append('%s %ss word %s : %s' % (d, name, at('B0', map(place.get, more)), span([0] * len(more), [sum(c * hi[i] for i, c in multiples(w).items()) for w in more])))
    for k, w in enumerate(more):
        m = {i: c // 8 for i, c in multiples(w).items()}
        f = 4 if any(two[i] and c % 2 for i, c in m.items()) else 1          # no factor 1: the tie defines its last word
        out.append('%s tie 0..0 : %d*%ss.%d - %s' % (d, f, name, k, ' - '.join('%d*%s.%d' % (f * c >> two[i], name, i) for i, c in m.items())))
    return out


SQUARE = [x for k in range(0, 8, 2) for x in ((LANE[k], 0), (LANE[k + 1], 0), ((LANE[k] - 1) % 9, 1), (LANE[k + 1] - 1, 1))] + [(6, 0), (5, 1)]
square = lambda d, name, o: ['%s %s square [B0%+d]x17 [B0%+d] : %s' % (d, name, o, o + 144, span([0] * 18, [column(TIGHT, TIGHT, c) >> 58 if h else TOP - 64 for c, h in SQUARE])),
                             '%s dvd 64 : %s' % (d, ' '.join('%s.%d' % (name, i) for i, x in enumerate(SQUARE) if not x[1]))]
state = lambda d, s='': factor(d, 'U' + s, 0, 'r', TWICE) + factor(d, 'V' + s, 80, 'l', TIGHT) + factor(d, 'X' + s, 272, 'l', TIGHT) + factor(d, 'N' + s, 464, 'sr', TIGHT) + \
    ['%s F%s r58 %s : %s' % (d, s, at('B0', [1056 + 8 * LANE.index(i) for i in range(9)]), span(*WIDE))] + square(d, 'g' + s, 608) + product(d, 'Z' + s, 'B0', 768, TIGHT, TWICE)
limbs = lambda o, y: [o + 128 + 8 * y if i == 6 else o + 64 * y + 8 * LANE.index(i) for i in range(9)]
row = lambda d, s, base, o: ['%s %s%s r58 %s : %s' % (d, 'xy'[y], s, at(base, limbs(o, y)), span([0] * 9, TIGHT)) for y in (0, 1)]
entry = ['ptr x0 B7 0', 'region B7 0 160 r', *row('in', '', 'B7', 0), 'in b mask [B7+144]', 'in c word [B7+152] : -1..0', 'in tie 0..0 : b.0 - c.0']
frame = ['ptr sp B0 0', 'align B0 16 0', 'ptr x28 B0 %d' % MEM]
steps = ['lanes', *frame, 'ptr x27 B0 %d' % (MEM + 1024), 'ptr x3 Ltimes521_pool 0', 'region B0 0 %d w' % ROWS, *STEADY, 'mod p521']
after = lambda label, pattern, k=0, nth=0: T.place(label, pattern, nth, k)
table, select, begin = after(NAME, r'ldr q31, .*', 1), after(NAME, r'ld1r .*', -2), after('Ltimes521_piece', r'ldr q31, .*', 1)
t = 'file times.S\nnamespace NistP.Routines.A64.Times521\n' + FORMATS + 'fmt square %s\nfmt doubled %s\n' % (
    ' '.join(near(pow(2, 58 * c + 64 * h - 6, P)) for c, h in SQUARE), ' '.join(near(pow(2, 58 * i - 3 - (i > 6), P)) for i in range(9)))
t += stage('odd', after(NAME, r'ldp x8, x9, .*'), 'stop ' + after(NAME, r'str x5, .*', 1), *frame[1:], 'region B0 %d %d w' % (K, K + 88), 'ptr x27 Ltimes521_pool 0', 'in [x1]x9', 'out [B0+%d]x9 [B0+%d] [B0+%d]' % (K, K + 80, K + 72), kind='seg')
t += stage('table', table, 'lanes', 'stop ' + select, *frame, 'ptr x27 Ltimes521_pool 0', 'region B0 0 %d w' % POINT, 'region B0 %d %d r' % (POINT, K), 'region B0 %d %d w' % (R + 8, R + 16), *STEADY, 'mod p521',
           *['in %s r58 [B0+%d]x9 : %s' % (n, POINT + 72 * i, span([0] * 9, above(0))) for i, n in enumerate('xyz')],
           *factor('out', 'F', F0 + 80, 'r', TIGHT, False), *sum((row('out', j, 'B0', ROWS + 144 * j) for j in range(32)), []), *vectors('out', 'A', 'B0', A, TIGHT))
t += stage('select', select, 'stop ' + after('Ltimes521_piece', r'cbnz x7, .*', 1), *frame, 'region B0 0 %d w' % F0, 'region B0 %d %d r' % (K, K + 88), 'in [B0+%d]x576 [B0+%d]x11' % (ROWS, K),
           'out ' + ' '.join('[B0+%d]x18' % (ROWS + 160 * i) for i in range(87)) + ' [B0+%d]x87:160 [B0+%d]x87:160' % (ROWS + 144, ROWS + 152), kind='seg')
t += stage('begin', begin, *steps, 'stop Ltimes521_window', 'region B0 %d %d r' % (A, A + 80), *entry, *vectors('in', 'A', 'B0', A, TIGHT), *state('out'))
t += stage('double', 'Ltimes521_double', *steps, 'stop ' + after('Ltimes521_double', r'sub x1, x1, #1'), *state('in'), *state('out', '2'))
t += stage('double_add', after('Ltimes521_double', r'cbnz x1, .*', 1), *steps, 'stop ' + after('Ltimes521_double', r'sub x1, x0, x28'), *state('in'), *entry, *state('out', '2'))
t += stage('finish', after('Ltimes521_double', r'ldr x0, .*', 1), *steps, 'stop ' + after('Ltimes521_double', r'add sp, sp, .*'), 'ptr x0 B1 0', 'region B0 %d %d r' % (F0 + 80, F0 + 160),
           *[l for l in state('in') if re.match(r'in (tie \S+ : \(|dvd \d+ : )?[XNZ]\b', l)], *factor('in', 'F0', F0 + 80, 'r', TIGHT, False),
           *['out %s r58 [B1%+d]x9 : %s' % (n, 72 * i, span([0] * 9, [8 * (h + 1 + (1 << 16)) for h in above(0)])) for i, n in enumerate(('Xr', 'Yr', 'Zr'))])
t += 'entry core %s out:216 in:72 in:216\n  apart\n  keeps\n  void\n  use odd table select begin double double_add finish\nend\n' % NAME
open('times.stages', 'w').write('# Generated by gen.py. Do not edit.\n' + t)
check = sys.argv[2:3] == ['check']
sys.exit(subprocess.run([sys.executable, PROOFS + '/tools-machine/stage.py', 'check' if check else 'lean', 'times.stages', '-o', '/tmp/times521' if check else '.'] + sys.argv[3:]).returncode)
