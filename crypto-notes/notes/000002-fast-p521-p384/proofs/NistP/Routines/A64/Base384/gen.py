#!/usr/bin/env python3
"""gen.py DIR: text, parts and certificates of [k]G on P-384 for AArch64.  DIR has asm/machine_aarch64.S and marks.jsonl, as written with MARKS; symx64, stagex and lanex on PATH."""
import hashlib, os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); PROOFS = os.path.realpath(HERE + '/../../../..')
sys.path[:0] = [PROOFS + '/tools-machine', HERE + '/..']
from pieces64 import cut, Text
import full, carve
os.chdir(HERE)
NAME, NS, FIRST, READ = 'fastp384_core_base_a64h_v2_large', 'NistP.Routines.A64.Base384', 64, 59
asm = sys.argv[1] + '/asm/machine_aarch64.S'
text = cut(asm, NAME); open('base.S', 'w').write(text)
T, at = Text(text), full.places(asm, NAME)
marks = [m for t, m in full.pieces(sys.argv[1] + '/marks.jsonl') if m and m[0]['ids'][0] in at]
MEM, ROOM = int(re.search(r'add x28, sp, #(\d+)', text)[1]), int(re.search(r'add x6, x28, #(\d+)', text)[1])
ROWS = MEM + ROOM + 80
state, rows = [('xU', 48), ('yU', 96), ('xV', 144), ('yV', 192), ('W', 0)], [(c + str(e), 96 * e + 48 * (c == 'v')) for e in range(4) for c in 'xv']
frame = ' region B0 0 %d w\n ptr sp B0 0\n align B0 16 0\n ptr x28 B0 %%d\n ptr x1 B1 0\n region B1 0 %%d %%s\n' % (MEM + ROOM)
six = lambda base, l: ' '.join('[%s+%d]x6' % (base, o) for _, o in l)
segs = dict(first=('Lcomb384_begin', 'Lcomb384_begin_end', frame % (MEM + 4, 384, 'r'), six('B1', rows), six('B0', state), rows),
            column=('Lcomb384_column', 'Lcomb384_column_end', frame % (MEM + 4, 384, 'r'), six('B0', state) + ' ' + six('B1', rows), six('B0', state), state + rows),
            last=('Lcomb384_last', 'Lcomb384_last_end', frame % (MEM, 144, 'w'), six('B0', state), '[B1+0]x18', state))
start, select = T.place(NAME, r'FASTP_ADR x27, .*'), T.place(NAME, r'ldur q24, .*')
jobs = 'first %d\n' % FIRST
jobs += 'seg odd %s\n stop %s\n ptr x28 B0 %d\n align B0 16 0\n region B0 %d %d w\n in [x1]x6\n out [B0+%d]x6 x7 [B0+%d]x3\nend\n' % (start, select, MEM, MEM + ROOM, ROWS, MEM + ROOM, MEM + ROOM + 48)
for s in range(4):
    jobs += 'seg front%d %s\n stop %s\n ptr x6 B0 0\n region B0 0 80 r\n ptr x27 Lcomb384_pool 0\n in [x6]x6 x7 [x6+48]x3\n out v16x2 v28x2\nend\n' % (s, T.place(NAME, 'FASTP_ADR x4, .*', s - 1, 3) if s else select, T.place(NAME, 'FASTP_ADR x4, .*', s))
for s in range(4):
    jobs += 'seg look%d Lcomb384_look128\n ptr x1 B0 0\n align B0 16 0\n%s ptr x27 Lcomb384_pool 0\n ptr x4 Lcomb384_table%d 0\n in v16x2 v28x2\n out %s\nend\n' % (
        s, ''.join(' region B0 %d %d w\n' % (384 * j, 384 * j + 96) for j in range(12)), s, ' '.join('[B0+%d]x12' % (384 * j) for j in range(12)))
ids = {}
for (n, (a, b, fr, i, o, _)), m in zip(segs.items(), marks):
    ids[n], p = full.probes(m, at)
    jobs += 'seg %s %s\n stop %s\n%s in %s\n out %s\n%send\n' % (n, a, b, fr, i, o, p)
jobs += 'entry core %s out:144 in:48\n apart\n keeps\n void\n use odd front0 front1 front2 front3 look0 look1 look2 look3 first column last\nend\n' % NAME
open('code.jobs', 'w').write(jobs)
r = subprocess.run(['symx64', 'code.jobs', 'code', 'base.S'], capture_output=True, text=True)
if r.returncode or 'check false' in r.stdout: sys.exit(r.stdout + r.stderr)
seen, by = {}, {}
for l in open('code.probes'):
    w = l.split(); by.setdefault(w[1], []).append(w[4:])
for n in segs:      # the probes come by steps
    order = sorted(ids[n], key=lambda i: int(at[i][0].split('+')[1]))
    got = [x for l in by[n] for x in l]
    for i in order:
        k = 1 + (at[i][1][0] == 'v'); seen[i], got = got[:k], got[k:]
os.remove('code.jobs'); os.remove('code.probes')
fns, parts, cuts = carve.read('code.fn'), full.Parts(), {}
for (n, s), m in zip(segs.items(), marks):
    cuts[n] = full.carve(fns[n], m, seen, [(x, 'withH' if x[0] == 'v' else 'tight') for x, _ in s[5]], parts)
assert len(parts.fns) + 3 <= READ
lanes = parts.lanes()
open('lanes.fn', 'w').write(''.join(carve.text(i, 'part%d' % i, g) if i in lanes else 'extern %d x%d\n' % (i, i) for i, g in enumerate(parts.fns)))
open('parts', 'w').write(''.join('part%d %s %s\n' % (i, t, ' '.join('%d:0' % j for j in range(n))) for i in lanes for t, n in (('in', parts.fns[i]['n']), ('out', 8))))
open('lifted', 'w').write(subprocess.run(['lanex', 'lift', 'lanes.fn', 'parts'], capture_output=True, text=True, check=True).stdout)
for n, g in carve.read('lifted').items(): parts.fns[int(n[4:])] = g
os.remove('parts'); os.remove('lifted')
open('words.fn', 'w').write(''.join(carve.text(i, 'part%d' % i, g) for i, g in enumerate(parts.fns)) + ''.join(carve.text(len(parts.fns) + i, n, g) for i, (n, (g, _)) in enumerate(cuts.items())))
calls = dict(first='offset-first(%s, ' + hex(full.H) + ')', column='offset-column-twin(%s, ' + hex(full.H) + ')', last='pair-minus-sum(%s)')
t = 'table words.fn\ncode %s.Parts words\nnamespace %s\n' % (NS, NS) + parts.text()
for n, s in segs.items():
    ins, outs = [x for x, _ in s[5]], list('XYZ') if n == 'last' else [x + "'" for x, _ in state]
    t += 'stage %s %s\n  use %s\n  mod p384\n' % (n, n, ' '.join(dict.fromkeys(cuts[n][1])))
    t += ''.join('  %s %s r64 i%dx6\n  %s bound %s %s\n' % (w, y, 6 * i, w, y, full.BOUND['withH' if y[0] == 'v' else 'tight']) for w, l in (('in', ins), ('out', outs)) for i, y in enumerate(l))
    t += '  %s = call %s\nend\n' % (' '.join(outs), calls[n] % ', '.join(ins))
open('words.stages', 'w').write(t)
N, HEAD = full.N, '-- Generated by gen.py. Do not edit.\n'
BYTES, SELECT, PICK = FIRST + 14, FIRST + 15, FIRST + 16
back = [['cat', '0x1:0:1', 'n0:0:63']] + [['cat', 'n%d:63:1' % (j - 1), 'n%d:0:63' % j] for j in range(1, 6)] + [['cat', 'n5:63:1']]
body = [['app', str(PICK), '576'] + N(0, 6), ['app', str(FIRST + 9), '30'] + N(6, 48)] + [['app', str(FIRST + 10), '30'] + N(582 + 30 * j, 30) + N(54 + 48 * j, 48) for j in range(11)] + [['app', str(FIRST + 11), '18'] + N(912, 30)]
byte = lambda w, j: ['cat', 'n%d:%d:8' % (w + j // 8, 8 * (j % 8))]
spread = lambda s: dict(n=4, body=[x for j in range(12) for x in (byte(0, j), byte(2, j), ['app', str(READ + s), '12'] + N(4 + 14 * j, 2))], outs=[w for j in range(12) for w in N(6 + 14 * j, 12)])
fronts = [['app', str(FIRST + 1 + s), '4'] + N(8, 6) + ['n6', 'n14', '0x0', '0x0'] for s in range(4)]
flat = [('spread%d' % s, spread(s)) for s in range(4)] + [('bytes', dict(n=8, body=back + fronts + [byte(15 + 4 * (i % 4) + w, 11 - i // 4) for i in range(48) for w in (0, 2)], outs=N(31, 96))),
        ('pick', dict(n=6, body=[['app', '63', '8'] + N(0, 6), ['app', str(SELECT), '576'] + N(6, 8)], outs=N(14, 576))), ('core', dict(n=6, body=body, outs=N(942, 18)))]
open('flat.fn', 'w').write(''.join('extern %d x%d\n' % (i, i) for i in range(PICK + 1)) + ''.join(carve.text(PICK + 1 + i, *x) for i, x in enumerate(flat)))
fn = open('code.fn').read()
open('code.fn', 'w').write(re.sub(r'fn (\d+) (look\d) .*?\nend\n', r'extern \1 \2\n', fn, flags=re.S))      # the long functions are computed when they are needed
digest = lambda *l: '-- Digest of the files that are read: %s\n' % hashlib.sha256(b''.join(open(p, 'rb').read() for p in l)).hexdigest()[:16]
open('Parts.lean', 'w').write(HEAD + digest('words.fn', 'lanes.fn', 'flat.fn') + 'import Isa.Word.Text\n/-! # The parts, and the pieces as sequences of parts -/\nnamespace %s\nopen Isa Isa.Word\n\n'
    'fn_table words from "words.fn"\n\nfn_table lanes from "lanes.fn"\n\nfn_table flat from "flat.fn"\n\nend %s\n' % (NS, NS))
open('Code.lean', 'w').write(HEAD + digest('base.S', 'code.con', 'code.fn', 'code.abi64') + 'import Isa.Sym.Extract\nimport NistP.Machine.Compiled\nimport Isa.A64.AbiExtract\nimport Isa.A64.AbiJobsSound\n'
    'import Isa.A64.LayerSound\n/-! # The program, and the contracts of its pieces -/\nnamespace %s\nopen Isa Isa.Core Isa.X86 Isa.Sym\n\na64_program prog "base.S"\n\n'
    'sym_extract code prog "code"\n\nabi_extract64 code prog "code"\n\nend %s\n' % (NS, NS))
if subprocess.run([sys.executable, PROOFS + '/tools-machine/stage.py', 'lean', 'words.stages', '-o', '.']).returncode: sys.exit('NOT PROVED')
W = open('Words.lean').read()
hyps = lambda x: ''.join(' exact%s' % i if int(i) in lanes else ' (implements _ _ rfl)' for i in re.findall(r'\(h_part(\d+)', re.search(r'namespace %s\n.*?theorem holds(.*?):=' % x, W, re.S)[1]))
for s in range(4): open('Set%d.lean' % s, 'w').write(HEAD + open('Set.lean.in').read().replace('@', str(s)))
for f in 'Table Look Pieces Column Top'.split():
    t = open(f + '.lean.in').read().replace('PARTS', ', '.join('some %s.part%d' % ('lanes' if i in lanes else 'words', i) if i < len(parts.fns) else 'none' for i in range(READ)))
    t = t.replace('EXACT', ''.join('theorem exact%d : Exact calls %d words.part%d := exact_lifts (implements _ lanes.part%d rfl) (by native_decide)\n\n' % (i, i, i, i) for i in lanes))
    for n in segs: t = t.replace('HYPS_' + n, hyps(n))
    open(f + '.lean', 'w').write(HEAD + t)
