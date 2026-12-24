#!/usr/bin/env python3
"""stages.py: puts notes into times.S (from ../cut.py) and prints the stage file: places, ranges and relations at the cuts (gen/times521x.go)."""
import os, re
os.chdir(os.path.dirname(os.path.realpath(__file__)))
E, M = 'Lfastp521_times_adx', 2**58 - 1
t = re.sub(r'#@.*\n', '', open('times.S').read())
def note(name, label, pattern):
    global t
    i = t.index(label + ':\n'); i += re.search(pattern, t[i:]).start(); t = t[:i] + '#@ cut %s\n' % name + t[i:]
note('point', E + '_digits', r'  vmovq 0\(%rdx\)')
note('first', E + '_start', r'(?<=%r15, 136\(%rsp\)\n)')
note('begun', E + '_start', r'  vmovq 136\(%rsp\)')
note('doubled', E + '_double', r'  vmovq 152\(%rsp\)')
note('added', E + '_add', r'  vmovq 136\(%rsp\)')
note('done', E + '_result', r'  vmovq 144\(%rsp\)')
open('times.S', 'w').write(t)
ENTRIES, CENTRES, PLANES, STATE, FACTORS = 160, 6304, 7648, 12256, 13216
el = lambda o, r='rsp': ' '.join('[%s+%d]' % (r, o + 32 * (j % 3) + 8 * (j // 3)) for j in range(9))
slot = lambda n: STATE + 96 * 'nu T h Y z X x y - F'.split().index(n)
PAIRS = [(c, o) for c in (24, 48, 12, 36, 60) for o in (1, 3, 5, 7)[:4 if c % 24 == 0 else 2]]
MULTIPLES = [x for c, o in PAIRS for x in (c + o, c - o)] + [1, 3, 5, 7]
TABLE = [ENTRIES + 192 * MULTIPLES.index(j) for j in range(1, 64, 2)]
FRAME = ['ptr rsp B0 8']
lanes = lambda v, l: ['const v%d.%d %d' % (v, i, x) for i, x in enumerate(l)]
MASK = lanes(15, [M, M, M])
BODY = FRAME + MASK + lanes(12, [6 * M, 6 * M, 3 * M - 3]) + lanes(14, [6 * M, 6 * M, 3 * M]) + ['mod p521']
plain = lambda d, names, r='tight': ['%s %s%s r58 %s : %s' % (d, n, "_" * (d == 'out'), el(slot(n)), 'open' if n == 'T' else r) for n in names.split()]
def factors(d, names):
    "eight times the sums of thirds that products take; Z is kept in this form only"
    o = []
    for n in names.split():
        a, x = FACTORS + 192 * ['nu', 'Y', 'Z'].index(n), n + '_' * (d == 'out')
        if n == 'Z': o += ['%s %s r58/8 %s : tight8' % (d, x, el(a + 96)), '%s dvd 8 : %s' % (d, x)]
        sums = [(0, 2), (1, 2), (0, 1), (0,), (1,), (2,)][:3 if n == 'Z' else 6]
        o.append('%s f%s word %s : %s' % (d, x, ' '.join('[rsp+%d]x3' % (a + 32 * k) for k in range(len(sums))), ' '.join('0..%d*(2^58+2^7)x3' % (8 * len(s)) for s in sums)))
        o += ['%s tie 0..0 : f%s.%d %s' % (d, x, 3 * k + l, ' '.join('- %d * %s.%d' % (1 if n == 'Z' else 8, x, i + 3 * l) for i in s)) for k, s in enumerate(sums) for l in range(3)]
    return o
state = lambda d: plain(d, 'nu T h Y') + factors(d, 'nu Y Z')
stage = lambda name, label, *ls, kind='stage': print('%s %s %s\n%send\n' % (kind, name, label, ''.join('  %s\n' % l for l in ls)))
seg = lambda *a: stage(*a, kind='seg')
print('file times.S\nnamespace NistP.Routines.Adx521.Mul')
print('rng canon 0..2^58-1x8 0..2^57-1\nrng tight 0..2^58+2^7x9\nrng tight8 0..8*(2^58+2^7)x9\nrng minus 0..2*(2^58-1)x9\nrng loose 0..8*(2^58+2^16)x8 0..8*(2^57+2^16)')
print('rng open 0..27*2^58+2^12x9')
seg('digits', E + '_digits', 'stop @point', *FRAME, 'in [rsi]x9', 'out [rsp+0]x9 [rsp+96]x3')
stage('table', E + '_table', 'stop %s_start' % E, *BODY, *plain('in', 'x y z', 'canon'), *plain('out', 'F'),
      *['out %s%d r58 %s : tight' % (c, j, el(o + 96 * i)) for j, o in enumerate(TABLE) for i, c in enumerate('ab')])
LEAF = ['ptr rsp B0 0']
both = lambda l: ' '.join(el(8 + o + 96 * i) for o in l for i in (0, 1))
seg('planes', 'Lu_times521planes', *LEAF, 'in ' + both(TABLE), 'out [rsp+%d]x576' % (8 + PLANES))
seg('eight', 'Lu_times521eight+2', *LEAF, 'in [rsp+%d]x576 v0.0' % (8 + PLANES), 'out %s [rsp+%d]x4' % (both(range(ENTRIES, ENTRIES + 8 * 192, 192)), 8 + CENTRES))
regs = ' '.join('v%d.%d' % (j % 3, j // 3) for j in range(9))
stage('carry', 'Lu_times521signed+12', *MASK, 'mod p521', 'in a r58 %s : minus' % regs, 'out r r58 %s : tight' % regs, 'r = a')
stage('start', '@first', 'stop @begun', *BODY, *plain('in', 'x y F'), *state('out'))
stage('double', E + '_double+1', 'stop @doubled', *BODY, *state('in'), *state('out'))
stage('add', E + '_add', 'stop @added', *BODY, *state('in'), *plain('in', 'x y'), *state('out'), *plain('out', 'X'))
stage('fin', E + '_result', 'stop @done', *BODY, 'ptr [rsp+128] B1 0', 'region B1 0 216 w', *plain('in', 'X Y'), *factors('in', 'Z'), *plain('in', 'F'),
      'in s mask [rsp+96]', 'in t word [rsp+104]x2 : -1..0x2', 'in tie 0..0 : t.0 - s.0', 'in tie 0..0 : t.1 - s.0',
      *['out %s3 r58 [B1+%d]x9 : loose' % (n, 72 * i) for i, n in enumerate('XYZ')])
print('entry core %s out:216 in:72 in:216\n  apart\n  keeps\n  void\n  use digits table planes eight carry start double add fin\nend' % E)
