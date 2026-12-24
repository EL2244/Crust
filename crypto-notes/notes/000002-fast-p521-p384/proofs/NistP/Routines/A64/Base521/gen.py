#!/usr/bin/env python3
"""gen.py SMALL [check]: text, stages and certificates of [k]G on P-521 for AArch64, from the directory of the code; needs symx64, stagex and lanex on PATH."""
import os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); PROOFS = os.path.realpath(HERE + '/../../../..')
sys.path.insert(0, PROOFS + '/tools-machine')
from pieces64 import *
os.chdir(HERE)
NAME, SETS = 'fastp521_core_base_a64_v2_large', [(9, 16, 384), (8, 15, 264), (8, 15, 144), (9, 16, 0)]
text = cut(sys.argv[1] + '/asm/machine_aarch64.S', NAME)
open('base.S', 'w').write(text)
go = open(sys.argv[1] + '/gen/a64comb521.go').read()
formula = lambda n, new='': [re.sub(r'\b(H|XV|NU|NV|FH)\b', r'\g<1>' + new, l) if k >= cutAt(n) else l for k, l in enumerate(lines(n))]
lines = lambda n: [re.sub('~|:=', '=', l.strip().removeprefix('between: ')) for l in re.search(r'const %s = [`"](.*?)[`"]' % n, go, re.S)[1].replace('\\n', '\n').strip().split('\n') if l.strip()]
cutAt = lambda n: next((k for k, l in enumerate(lines(n)) if l.startswith('XV =')), 99)      # from here on the names are those of the new state
T, TIGHT, MEM, ROW = Text(text), above(128), 3840, 144
SCALAR, place = MEM + 416, lambda k: 320 * k
ROWS, KEPT = SCALAR + int(re.search(r'table0\n  add x1, x6, #(\d+)', text)[1]), MEM + int(re.search(r'str x1, \[x28, #(\d+)', text)[1])
state = lambda d, new='': sum((carried(d, n + new, 'B0', place(1 + k), TIGHT) for k, n in enumerate('H XV NU NV'.split())), []) + product(d, 'FH' + new, 'B0', place(5), TIGHT, TIGHT)
limbs = lambda o, y: [o + 128 + 8 * y if i == 6 else o + 64 * y + 8 * LANE.index(i) for i in range(9)]
rows = lambda which: ['in %s%d r58 %s : %s' % ('xy'[y], s, at('B1', limbs(ROW * s, y)), span([0] * 9, above(0))) for s in which for y in (0, 1)]
frame = ['ptr sp B0 0', 'align B0 16 0', 'ptr x28 B0 %d' % MEM, 'region B0 0 %d w' % ROWS, 'region B0 %d %d r' % (KEPT, KEPT + 8), 'ptr [B0+%d] B1 0' % KEPT, 'mod p521']
looked = ' '.join(at('B1', limbs(ROW * (4 * j + s), 0) + limbs(ROW * (4 * j + s), 1)) for j in range(15, -1, -1) for s in range(4) if j < SETS[s][1])
first, select = T.place(NAME, r'ldr q27, .*'), T.place(NAME, r'ldur q24, .*')
back = r'ldr x1, \[x28, #%d\]' % (KEPT - MEM)
ends = lambda label, nth: T.place(label, r'ldr x3, \[x28, #%d\]' % (KEPT + 8 - MEM), nth, -1)
t = 'file base.S\nnamespace NistP.Routines.A64.Base521\n' + FORMATS
t += stage('odd', T.place(NAME, r'FASTP_ADR x27, .*', 0, 1), 'stop ' + select, 'ptr x28 B0 0', 'align B0 16 0', 'region B0 416 512 w', 'ptr x27 Lcomb521_pool 0', 'in [x1]x9', 'out [B0+416]x9 x7 [B0+488]x2', kind='seg')
for s, x in enumerate(SETS):
    t += stage('front%d' % s, T.place(NAME, r'FASTP_ADR x4, .*', s - 1, 3) if s else select, 'stop ' + T.place(NAME, r'FASTP_ADR x4, .*', s), 'ptr x27 Lcomb521_pool 0', 'ptr x6 B3 0', 'region B3 0 88 r', 'in [x6]x11 x7', 'out v16x2 v28x2', kind='seg')
    t += stage('look%d' % s, 'Lcomb521_look%d' % 2**(x[0] - 1), 'ptr x1 B2 0', 'align B2 16 0', *['region B2 %d %d w' % (4 * ROW * j, 4 * ROW * j + ROW) for j in range(16)], 'ptr x27 Lcomb521_pool 0', 'ptr x4 Lcomb521_table%d 0' % s,
               'in v16x2 v28x2', 'out ' + ' '.join(at('B2', limbs(4 * ROW * j, 0) + limbs(4 * ROW * j, 1)) for j in range(16)), kind='seg')
t += stage('select', select, 'use ' + ' '.join('front%d look%d' % (s, s) for s in range(4)), 'stop ' + T.place(NAME, r'add x1, x28, #\d, lsl #12'), 'ptr x6 B1 %d' % (SCALAR - ROWS), 'align B1 16 0', 'region B1 0 %d w' % (64 * ROW), 'region B1 %d %d r' % (SCALAR - ROWS, SCALAR - ROWS + 88),
           'ptr x27 Lcomb521_pool 0', 'in [x6]x11 x7', 'out ' + looked, kind='seg').replace('B1 -', 'B1 -')
t += stage('pick', T.place(NAME, r'FASTP_ADR x27, .*', 0, 1), 'stop ' + T.place(NAME, r'add x1, x28, #\d, lsl #12'), 'ptr x28 B1 %d' % (MEM - ROWS), 'align B1 16 0', 'ptr x27 Lcomb521_pool 0', 'use odd select', 'in [x1]x9', 'out ' + looked, kind='seg')
t = re.sub(r'B1([+-]\d+)', lambda m: 'B1%+d' % (int(m[1]) + ROWS), t)
t = re.sub(r'(ptr \S+ B1|region B1) (-?\d+)( \d+| -\d+)?', lambda m: '%s %d%s' % (m[1], int(m[2]) + ROWS, ' %d' % (int(m[3]) + ROWS) if m[3] else ''), t)
opens = T.place(NAME, 'movi v26.16b, #64')
one = MEM - int(re.search(r'movi v26.16b, #64\n.*\n  sub x2, x28, #(\d+)', text)[1]) + 80
unit = ['in o r58/8 %s : %s' % (at('B0', [one + 8 * WORDS.index('a%d' % i) for i in range(9)]), span([0] * 9, [8] * 9)), 'in dvd 8 : o']
t += stage('opened', opens, 'lanes', 'stop ' + ends(NAME, 0), *frame[:4], 'mod p521', *STEADY, *carried('in', 'H', 'B0', place(1), TIGHT), *unit,
           *product('out', 'FH', 'B0', place(5), TIGHT, TIGHT), 'FH = H*o')
t += stage('first', first, 'lanes', 'stop ' + opens, *frame, 'ptr x27 Lcomb521_pool 0', 'region B1 0 %d r' % (4 * ROW), *rows((0, 3)), *state('out')[:-11], *[l.replace('in ', 'out ', 1) for l in unit], *lines('first521')[:-2], 'o = 1')
t += stage('column', 'Lcomb521_column+4', 'lanes', 'stop ' + ends('Lcomb521_column', 0), *frame, 'region B1 0 %d r' % (4 * ROW), *STEADY, *state('in'), *rows(range(4)), *state('out', 'n'), *formula('column521', 'n'),
           doc='P-521, AArch64: a column of the comb.')
t += stage('last', T.place('Lcomb521_column', r'str x3, \[x28, #%d\]' % (KEPT + 8 - MEM), 1, 1), 'lanes', 'stop ' + T.place('Lcomb521_column', 'b Lcomb521_end'), *frame, *STEADY, *state('in'),
           *['out %s r58 [B1%+d]x9 : %s' % (n, 72 * i, span([0] * 9, [8 * (h + 1 + (1 << 16)) for h in above(0)])) for i, n in enumerate('XYZ')], *lines('last521'))
t += 'entry core %s out:216 in:72\n  apart\n  keeps\n  void\n  use pick first opened column last\nend\n' % NAME
open('base.stages', 'w').write('# Generated by gen.py. Do not edit.\n' + t)
if sys.argv[2:] == ['check']: sys.exit(subprocess.run([sys.executable, PROOFS + '/tools-machine/stage.py', 'check', 'base.stages', '-o', '/tmp/base521']).returncode)
subprocess.run([sys.executable, PROOFS + '/tools-machine/stage.py', 'lean', 'base.stages', '-o', '.'], check=True)
fn = open('base/code.fn').read()
ids = {m[2]: int(m[1]) for m in re.finditer(r'^fn (\d+) (\S+)', fn, re.M)}
open('base/code.fn', 'w').write(re.sub(r'fn (\d+) (look\d) .*?\nend\n', r'extern \1 \2\n', fn, flags=re.S))      # the long functions are computed when they are needed
for c in os.listdir('base'):
    if c.endswith('.spec'): os.remove('base/' + c)
t = open('Base.lean').read()
open('Base.lean', 'w').write(re.sub(r'/-- The chain as equations. -/\ntheorem steps.*?\n  kernel_rfl\n\n', '', t, flags=re.S))
assert list(ids) == 'odd front0 look0 front1 look1 front2 look2 front3 look3 select pick opened first column last core_1 core_2'.split() and list(ids.values()) == list(range(17)), ids
for n in ('Reads', 'Main'): open(n + '.lean', 'w').write(open(n + '.lean.in').read())      # tools-kernel/intree.py splits them
for s in range(4): open('Set%d.lean' % s, 'w').write(open('Set.lean.in').read().replace('@', str(s)))
