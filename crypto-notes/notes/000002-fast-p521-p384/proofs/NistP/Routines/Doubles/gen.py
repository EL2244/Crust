#!/usr/bin/env python3
"""gen.py: the job file, the stage file and the modules Code and Stages for open.S."""
import hashlib, os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); os.chdir(here)
text = [l.strip() for l in open('open.S')]
plans = iter(l[:-1] for l in text if re.fullmatch(r'\w+_plan\d+:', l))
def plan(): l = next(plans); return l, l.replace('plan', 'end')
STATE, POINT, SCALE, ONE, SIGNS, COLUMNS = range(30, 36)
LEAVES, TABLE, PICKED = COLUMNS + 5, COLUMNS + 30, COLUMNS + 46
place = lambda i: 1024 + 256 * i
frame = lambda n: ['region B0 0 %d w' % place(n), 'align B0 32 0', 'ptr rbx B0 128', 'align rsp 32 %d']
words = lambda *p: ' '.join('[B0+%d]x%d' % (place(i), 32 * n) for i, n in p)
one = ['const B0:%d %s' % (place(ONE) // 8 + i, '0x3ff0000000000000' if i < 4 else 0) for i in range(32)]
J, St = [], []
OUT = 144
def seg(name, label, stop, room, *l, depth=0, use='mul carry'):
    J.extend(['seg %s %s' % (name, label), ' stop ' + stop, *[' ' + x.replace('%d', str(-8 * depth % 32)) for x in frame(room)], *[' ' + x for x in l], *[' use ' + use] * bool(use), 'end'])
U = 2 ** 47 + 2 ** 41
box = lambda u: ' '.join(['%d..%d' % (-u * U, u * U)] * 8)
def el(io, name, vec, lane, u, used=True):
    return '  %s %s %s ' % (io, name, ('r48*2@f0' if name[:2] == 'a1' and used != 2 else 'r48@f0') if used else 'word@f0') + ' '.join('i%d' % (32 * vec + 4 * i + lane) for i in range(8)) + (' : ' + box(u) if u else '')
row = lambda name, k: '  in %s r48@f0 i%dx8 : %s' % (name, k, box(1))
call = lambda res, f, args: '  %s = call %s(%s)' % (' '.join(res), f, ', '.join(args))
N, S6 = 'H K S eta'.split(), 'a1 a2 P1 P2 X Z'.split()
lines = dict(leafTree=[l.rstrip() for l in open('Base/Lines.txt') if l[0] == ' '],
    planeEntry=[call(N, 'lanes-slope-enter', 'xy'), '  T = K - H'], planeDoubling=[call([n + '1' for n in N], 'lanes-slope-double', ['H', 'H + T', 'S', 'eta']), '  T1 = K1 - H1'],
    pairTables=[call(['%s%d_%d' % (c, l, j) for l in range(4) for j in range(8) for c in 'xy'] + ['Z'], 'lanes-pair-tables', [n.replace('#', h + str(l)) for h in 'AB' for l in range(4) for n in ('H#', 'H# + T#', 'S#', 'eta#')]), '  s0 = 2 Z'],
    columnSums=[x for l in range(4) for x in [call([n + str(l) for n in 'XYhT'], 'lanes-column-sum', ['%s%d_%d' % (c, l, j) for j in range(4) for c in 'xy']),
                                              *[y.replace('#', str(l)) for y in ('  d# = T# h#', '  dd# = d#^2', '  ddd# = dd# d#')]]],
    chainStart=['  cc = s0^2', '  q = cc dd', '  a1n = 0', '  a2n = - y2', '  P1n = 3 (x - q) (x + q)', '  P2n = 0', '  Xn = x', '  Zn = d'],
    chainStep=[call([n + 'n' for n in S6], 'win4-full-8r4-twice-ready', S6 + 'x y2 d dd ddd'.split())],
    point=['  x0 = x', '  y0 = y'], words=['  X1 = X', '  Y1 = Y', '  Z1 = Z'],
    chainEnd=['  X1 = 4 X', '  Y1 = 4 (a1 - a2)', '  Z1 = 2 s0 Z'])
M = 'H T S eta'.split()      # the code keeps T = K - H
def stage(name, fn, plan, *l): St.extend(['stage %s %s' % (name, fn), '  mod p384', *l, *lines.get(plan, []), 'end'])

spills = ['region B0 0 1024 w', 'align B0 32 0', 'ptr rbx B0 128']
J += ['seg mul Lu_open384mul', *[' ' + x for x in spills], ' in [rsi-128]x32 [rdx-128]x32', ' out [rdi-128]x32', 'end']
J += ['seg carry Lu_open384carry', *[' ' + x for x in spills], ' in [rsi-128]x32', ' out [rdi-128]x32', 'end']
for n, (a, b) in enumerate([(1, 1), (3, 5), (1, 15), (15, 1)]):
    stage('mul%d' % n, 'mul', None, *[el('in', 'a%d' % l, 0, l, a, 2) for l in range(4)], *[el('in', 'b%d' % l, 1, l, b) for l in range(4)], *[el('out', 'r%d' % l, 0, l, 0) for l in range(4)])
stage('carry0', 'carry', None, *[el('in', 'a%d' % l, 0, l, 40, 2) for l in range(4)], *[el('out', 'r%d' % l, 0, l, 0) for l in range(4)])

B, C, T = 'Lfastp384_open_base_', 'Lu_open384chain_', 'Lfastp384_open_times_'
seg('tree', *plan(), LEAVES + 32, 'in ' + words((LEAVES, 32)), 'out ' + words((COLUMNS, 5)))
stage('tree', 'tree', 'leafTree', *[el('in', '%s%d%d_%d' % ('xy'[e], c, t, l), 16 * c + 2 * t + e, l, 1) for l in range(4) for c in (0, 1) for t in range(8) for e in (0, 1)],
      *[el('out', n + str(l), v, l, 1) for l in range(4) for v, n in enumerate('x n d dd ddd'.split())])
column = lambda k: ' '.join('[rbp+%d]x8:32' % (256 * i) for i in k)
state = lambda io, s, k=4: [el(io, n + s, 0, l, 1, l < k) for l, n in enumerate('a1 a2 P1 P2'.split())] + [el(io, n + s, 1, l, 4, l < 2) for l, n in enumerate('X Z i2 i3'.split())]
seg('start', *plan(), SIGNS, 'in %s %s' % (words((SCALE, 1)), column(range(4))), 'out ' + words((STATE, 2)), depth=1)
stage('start', 'start', 'chainStart', *[el('in', 's%d' % l, 0, l, 2, l == 0) for l in range(4)], *[row(n, 32 + 8 * k) for k, n in enumerate('x y2 d dd'.split())], *state('out', 'n'))
seg('step', *plan(), SIGNS, 'in %s %s' % (words((STATE, 2)), column(range(5))), 'out ' + words((STATE, 2)), depth=1)
stage('step', 'step', 'chainStep', *state('in', ''), *[row(n, 64 + 8 * k) for k, n in enumerate('x y2 d dd ddd'.split())], *state('out', 'n'))
seg('finish', *plan(), COLUMNS + 1, *one, 'in ' + words((STATE, 3)), 'out ' + words((COLUMNS, 1)), depth=1)
stage('finish', 'finish', 'chainEnd', *state('in', '', 2), *[el('in', 's%d' % l, 2, l, 2, l == 0) for l in range(4)], *[el('out', n, 0, l, 1, l < 3) for l, n in enumerate('X1 Y1 Z1 idle'.split())])
seg('enter', *plan(), SIGNS, *one, 'in ' + words((POINT, 1)), 'out [rbp]x32')
stage('enter', 'enter', 'planeEntry', *[el('in', n, 0, l, 2, l < 2) for l, n in enumerate('x y i2 i3'.split())], *[el('out', n, 0, l, 1) for l, n in enumerate(M)])
seg('double', *plan(), STATE, 'in [rbp]x32', 'out [rbp]x32')
stage('double', 'double', 'planeDoubling', *[el('in', n, 0, l, 1) for l, n in enumerate(M)], *[el('out', n + '1', 0, l, 1) for l, n in enumerate(M)])
seg('tables', *plan(), TABLE + 16, 'in ' + words((COLUMNS, 8)), 'out ' + words((TABLE, 16), (SCALE, 1)))
stage('tables', 'tables', 'pairTables', *[el('in', '%s%s%d' % (n, 'AB'[h], l), 2 * l + h, j, 1) for h in (0, 1) for l in range(4) for j, n in enumerate(M)],
      *[el('out', '%s%d_%d' % ('xy'[j % 2], l, j // 2), j, l, 1) for l in range(4) for j in range(16)], *[el('out', 's%d' % l, 16, l, 2, l == 0) for l in range(4)])
seg('columns', *plan(), STATE, 'region B0 %d %d r' % (place(PICKED), place(PICKED + 8)), 'in ' + words((PICKED, 8)), 'out [rbp]x160')
stage('columns', 'columns', 'columnSums', *[el('in', '%s%d_%d' % ('xy'[e], l, j), 2 * j + e, l, 1) for l in range(4) for j in range(4) for e in (0, 1)],
      *[el('out', n + str(l), v, l, 1) for l in range(4) for v, n in enumerate('X Y d dd ddd'.split())])
whole = 89
signs = '[B0+%d]x' % place(SIGNS)
seg('addk', B + 'signs', B + 'leaves', whole, 'in [rsi]x6', 'out ' + signs + '6', use='')
seg('leaves', B + 'leaves', B + 'leaf+9', whole, 'entries 32', 'stride 128', 'const B0:%d 0' % (place(SIGNS) // 8 + 6), 'in ' + signs + '6', 'out ' + words((LEAVES, 32)), 'pub all', use='')
seg('signs', T + 'signs', T + 'point', whole, 'in [rsi]x6', 'out ' + signs + '6', use='')
seg('point', T + 'point', T + 'point+50', whole, 'in [rdx]x12', 'out ' + words((POINT, 1)), use='')
stage('point', 'point', 'point', '  in x r64 i0x6', '  in y r64 i6x6', *[el('out', n, 0, l, 2, l < 2) for l, n in enumerate('x0 y0 i2 i3'.split())])
for c in range(6):
    seg('pick%d' % c, T + 'four', T + 'four+16', whole, 'const r10 %d' % c, 'entries 8', 'stride 512', 'in %s6 %s' % (signs, words((TABLE, 16))), 'out ' + words((PICKED, 8)), 'pub all', use='')
seg('words', C + 'words', C + 'coordinate+42', whole, 'region B1 0 %d w' % OUT, 'ptr [B0+%d] B1 0' % (place(SIGNS) + 64), 'in ' + words((COLUMNS, 1)), 'out [B1]x18', depth=1, use='')
stage('words', 'words', 'words', *[el('in', n, 0, l, 1, l < 3) for l, n in enumerate('X Y Z idle'.split())], *['  out %s1 r64 i%dx6' % (n, 6 * k) for k, n in enumerate('XYZ')])
STACK = place(whole) + 64
for name, args, uses in (('base', '[rsi]x6', 'addk leaves tree'), ('times', '[rsi]x6 [rdx]x12', 'signs point enter double tables pick0 pick1 pick2 pick3 pick4 pick5 columns')):
    for r in (8, 24):
        J += ['seg %s%d Lfastp384_open_%s' % (name, r, name), ' stop ret', ' region B0 0 %d w' % STACK, ' region B0 %d %d r' % (STACK, STACK + 8), ' align B0 32 %d' % ((r - STACK) % 32), ' ptr rsp B0 %d' % STACK,
              ' region B1 0 %d w' % OUT, ' ptr rdi B1 0', ' const mxcsr 0x1fbf', ' in ' + args, ' out [B1]x18', ' pub all', ' use %s start step finish words' % uses, 'end']
open('open.jobs', 'w').write('\n'.join(J) + '\n')
open('open.stages', 'w').write('table open.fn\n' + '\n'.join(St) + '\n')

sys.path.insert(0, here + '/../../../tools-machine')
import stage as T, stage_lean as L
if sys.argv[1:] == ['lean']:
    f, ns, head = T.File('open.stages'), 'NistP.Routines.Doubles', '-- Generated by gen.py. Do not edit.\n'
    segs = [l.split()[1] for l in J if l.startswith('seg ')]
    L.put('Code.lean', head + '-- %s\n' % hashlib.sha256(''.join(open('open.' + x).read() for x in ('S', 'con', 'fn')).encode()).hexdigest()[:16] + 'import Isa.Sym.Extract\nimport NistP.Machine.Compiled\nimport NistP.Word.Table\n\nnamespace %s\nopen Isa Isa.Core Isa.X86 Isa.Sym\n\n' % ns +
          'x86_program prog "open.S"\n\nsym_extract code prog "open"\n\ndef table : Word.Table := [%s]\n\n' % L.wrap(', '.join('some code.%s.fn' % s for s in segs)) +
          '/-- The meaning of the functions. -/\ndef calls : Calls := Word.close ⟨fun _ _ => [], fun _ _ => True⟩ 0 table\n\n'
          'theorem implements : Word.Implements calls table := Word.close_implements _ _ (by native_decide)\n\nend %s\n' % ns)
    mods = sorted({T.formula(a[0])[3] for s in f.stages if s.body for a in s.chain()[0] if a[0]})
    top = 'set_option maxRecDepth 8000\nset_option maxHeartbeats 2000000\nset_option linter.unusedVariables false\n\nnamespace %s\nopen Isa NistP.Arith NistP.Cores.Boxes\n\n' % ns
    t = head + ''.join('import %s\n' % m for m in [ns + '.Code', ns + '.Split', 'NistP.Spec.Params'] + mods) + '\n' + top
    for s in f.stages:
        t += 'namespace %s\n\n' % s.name + L.side(T, 'inp', s.i, {}, 'The input words.') + L.side(T, 'out', s.o, {}, 'The result words.')
        if s.body: t += (L.chain(T, s) if s.name != 'tree' else L.chain(T, s).split('/-- The chain as equations')[0].replace('Formulas.lanes_comb_tree.prog', 'splitTree')) + 'def job : Job := ⟨code.%s.id, inp, out, chain⟩\n\n' % s.label
        t += 'end %s\n\n' % s.name
    t += 'def shapes : List (Nat × Side × Side) := [%s]\n\n' % L.wrap(', '.join('(code.%s.id, %s.inp, %s.out)' % (s.label, s.name, s.name) for s in f.stages if s.label in ('mul', 'carry')))
    L.put('Sides.lean', t + 'end %s\n' % ns)
    for s in f.stages:
        if s.body: L.put('Stage/%s.lean' % s.name.capitalize(), head + 'import %s.Sides\n\n' % ns + top +
            'def %s.solution : List Leaf × List Cert := Cores.Boxes.solution params384.p table shapes [%s.job]\n\ntheorem %s.solved : check params384.p table [%s.job] %s.solution = true := by native_decide\n\n' % (5 * (s.name,)) +
            'theorem %s.refines : Refines params384.p %s.inp %s.out (code.%s.fn.eval calls) (code.%s.fn.Pre calls)\n    %s.chain.eval := check_sound %s.solved implements (j := %s.job) (by simp)\n\nend %s\n'
            % (s.name, s.name, s.name, s.label, s.label, s.name, s.name, s.name, ns))
