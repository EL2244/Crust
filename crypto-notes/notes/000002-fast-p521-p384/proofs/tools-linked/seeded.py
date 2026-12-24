#!/usr/bin/env python3
"""seeded.py OUT MAP UNIT STATES BASE..: writes wrong meanings into a copy of the model and its parser, one at a time, and builds hw from it.
hw has to report a difference on the lines of MAP.map that the meaning concerns (no pattern: on the program UNIT.S; 'whole': on its whole calls), with its memory at
the usual address or at one of BASE.  The unchanged hw has to report none.  Needs build.sh; J builds run at once.  Writes OUT/wrong.txt."""
import glob, os, queue, re, shutil, subprocess as sp, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
S, V, A = 'X86/Scalar', 'X86/Vector', 'A64/Sem'
BOTH = [
    ('Word', '2 ^ w ≤ a.toNat % 2 ^ w + b.toNat % 2 ^ w + c.toNat % 2)', '2 ^ w < a.toNat % 2 ^ w + b.toNat % 2 ^ w + c.toNat % 2)', r'adc[xs]? ', 'no carry out of a sum of exactly 2^w'),
    ('Word', '(2 * r = 2 ^ s ∧ q % 2 = 1)', '2 * r = 2 ^ s', r'(vfmadd|vaddpd|fmla|fadd)', 'ties of doubles round up'),
    ('Run', '(m a).toNat + 256 * Mem.readNat m (a + 1) n', '(m (a + .ofNat 64 n)).toNat + 256 * Mem.readNat m a n', r'(mov.* \S*\(.*\), *%r|ldr x)', 'loads are big-endian'),
    ('Run', 'if (x - a).toNat < size then', 'if (x - a).toNat ≤ size then', r'(mov.*, *\S*\(.*\)$|str )', 'a store writes one byte more'),
    ('Run', 'if (x - a).toNat < size then', 'if (x - a).toNat ≤ size then', 'whole', 'a store writes one byte more, in whole calls alone'),
    ('Run', '&& (μ.require.map ev).all (· != 0) then', 'then', r'(v?ldmxcsr|.*\[sp)', 'the conditions of an instruction are not checked'),
    ('Text', '((v % 2 ^ (8 * n)).toNat >>> (8 * i)) % 256', '((v % 2 ^ (8 * n)).toNat >>> (8 * (n - 1 - i))) % 256', None, 'data are read big-endian'),
    ('Text', '(.code st.code.size) with', '(.code (st.code.size + 1)) with', None, 'a label names the instruction after its own'),
]
X86 = [
    ('Word', 'a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52)) >>> 52', 'a.toNat * (b.toNat % 2 ^ 52)) >>> 52', 'vpmadd52h', 'vpmadd52huq reads bits above 52'),
    ('Run', '| some x => a.toNat % x.align == 0 |', '| some _ => true |', r'v?movdqa.*\(', 'aligned moves do not fault'),
    ('Run', '(l, v) :: r => setAll (fun x => if x = l then v else reg x) r', '(l, v) :: r => fun x => if x = l then v else setAll reg r x', r'(mulx.*(%r\w+), *\2$|popq? +%rsp)', 'of two writes to a register the first wins'),
    (S, 'else if w < 32 then (n,', 'else if w < 64 then (n,', r'mov.*%e\w+$', 'a write of 32 bits keeps the upper half'),
    (S, '(.op .adc a b (.reg .of), [(.of,', '(.op .adc a b (.reg .cf), [(.of,', 'adox', 'adox adds CF'),
    (S, 'let v := E.sub a (.c 1); (v, (.of, .op (.ovfSub w) a (.c 1) (.c 0)) :: zs w v)', 'let v := E.sub a (.c 1); (v, subFlags w a (.c 1) (.c 0) v)', 'dec', 'dec writes CF'),
    (S, '| .ge => flagNot (.xor (.reg .sf) (.reg .of))', '| .ge => flagNot (.reg .sf)', r'(j|set|cmov)(ge|nl)', 'the condition ge ignores OF'),
    (S, 'if w == 64 then 6 else 5', 'if w == 64 then 6 else 6', r'sh[lr]x.*%e', 'shifts of 32 bits count modulo 64'),
    (S, 'let cf := if left then a.ext (w - n) 1 else a.ext (n - 1) 1', 'let cf := if left then a.ext (w - n) 1 else a.ext n 1', r'shrd\w* +\$', 'shrd takes CF from the next bit'),
    (S, 'assign d true [] v fl [.of]', 'assign d true [] v ((Loc.of, of) :: fl)', r'(shr|sar|ror)\w? +\$', 'OF has its meaning for a count of 1 after any shift'),
    (V, '(if i.zero then zero else el (.v d n) w j)', 'zero', r'.*mm\d+ *\{%k\d\}$', 'merging masks clear'),
    (V, 'if l < n then f l else zero)', 'if l < n then f l else .reg (Loc.v d l))', r'vp\w+ .*%[xy]mm\d+$', 'the upper lanes of the destination stay'),
    (V, 'if m.bcast ∧ 32 ≤ w then w / 8 else size', 'size', r'.*\{1to', 'a broadcast loads a whole vector'),
    (V, '((n / w).log2 + 1)', '(n / w).log2', 'vperm[it]2', 'vpermi2 and vpermt2 read the first table alone'),
    (V, '(List.range 16).flatMap fun r => (List.range 6)', '(List.range 32).flatMap fun r => (List.range 6)', 'vzeroupper', 'vzeroupper clears registers 16 to 31 too'),
    (V, '[.k d, .r a b] => if b = max w 32 then some { sets := [(Loc.k d, (E.reg a).trunc w)] }', '[.k d, .r a b] => if b = max w 32 then some { sets := [(Loc.k d, (E.reg a).trunc b)] }', r'kmov[bw] +%[er]', 'kmovb and kmovw move 32 bits'),
    ('X86/Parse', '("a", .a), ("nbe", .a)', '("a", .ae), ("nbe", .a)', r'(j|set|cmov)a[lq]? ', 'a is read as ae'),
    ('X86/Parse', '(← parseInt sc).toNat)) false', 'min 4 (← parseInt sc).toNat)) false', r'.*,8\)', 'a scale of 8 is read as 4'),
    ('X86/Parse', "| ['z'] => zero := true", "| ['z'] => pure ()", r'.*\{z\}', '{z} is skipped'),
    (S, '| .mem m :: _ => some { addr := m.addr, size', '| .mem m :: _ => some { addr := m.addr.ext 0 32, size', r'(add|mov|mulx)\w* +\d*\(%r\w\w\),', 'scalar loads use 32 bits of the address'),
    (S, 'let a := E.sub (.reg rsp) (.c 8)', 'let a := E.sub ((E.reg rsp).ext 0 46) (.c 8)', r'(push|call)', 'push and call use 46 bits of rsp'),
    (V, 'some { acc := some { addr := m.addr, size, align := if aligned', 'some { acc := some { addr := m.addr.sext 32, size, align := if aligned', r'vmov\w+ .*, *\d*\(%r\w\w\)$', 'vector stores extend the sign of bit 31 of the address'),
]
A64 = [
    (A, '[(cLoc, flagNot (.op (.borrow w) a b bw))', '[(cLoc, .op (.borrow w) a b bw)', r'(subs|cmp|sbcs) ', 'C after a subtraction is the borrow'),
    (A, '| .hi => .and (.reg cLoc) (flagNot (.reg zLoc))', '| .hi => .reg cLoc', r'.*\bhi\b', 'the condition hi ignores Z'),
    (A, '| .sxtw => a.sext 32', '| .sxtw => a.ext 0 32', r'.*sxtw', 'sxtw extends with zeros'),
    (A, '(E.or (lo.shr lsb) (hi.shl (w - lsb))).trunc w', '(E.or (hi.shr lsb) (lo.shl (w - lsb))).trunc w', 'extr ', 'extr with its sources exchanged'),
    (A, '[pick nLoc 3, pick zLoc 2, pick cLoc 1, pick vLoc 0]', '[pick nLoc 3, pick zLoc 1, pick cLoc 2, pick vLoc 0]', 'ccm', 'ccmp exchanges Z and C of its constant'),
    (A, 'else if r < 31 then some [(xLoc r, v.trunc w)]', 'else if r < 31 then some [(xLoc r, v)]', r'(madd|add|sub) w', 'a write of 32 bits keeps the carry above them'),
    (A, 'sets := [(xLoc 30, .next)],', 'sets := [],', 'bl ', 'bl leaves x30'),
    (A, 'let a ← rd (width sf) n\n          some { next := .branch', 'let a ← rd 64 n\n          some { next := .branch', r'cbn?z w', 'cbz on a w register tests 64 bits'),
    (A, 'if l * 64 < bits then lane l else .c 0)', 'if l * 64 < bits then lane l else .reg (Loc.v d l))', r'(ldr d|fmov d|\w+ v\d+\.(2s|4h|8b))', 'a write of 64 bits keeps the upper lane'),
    (A, 'let off := if upper then r.count else 0\n  if let some k', 'let off := 0\n  if let some k', r'[us]m\w+2 ', 'umull2 and its kin read the lower half'),
    (A, 'else el m 8 (j + k - nb)', 'else el n 8 (j + k - nb)', 'ext ', 'ext rotates its first source'),
    (A, '| .dit => (E.reg ditLoc).shl 24', '| .dit => E.reg ditLoc', r'mrs \w+, dit', 'mrs reads DIT into bit 0'),
    ('A64/Parse', '("lo", .cc)', '("lo", .ls)', r'.*\blo\b', 'lo is read as ls'),
    ('A64/Parse', 'one (.maddl false false (← noSp d) (← noSp n) (← noSp m) 31)', 'one (.maddl true false (← noSp d) (← noSp n) (← noSp m) 31)', 'umull x', 'umull is read as smull'),
    (A, '| .off n d => do some (.add (← base n) (.c (BitVec.ofInt 64 d)),', '| .off n d => do some ((E.add (← base n) (.c (BitVec.ofInt 64 d))).ext 0 32,', r'(ld|st).*\[x\d+(, \d+)?\]$', 'an address with an offset has 32 bits'),
    (A, '.add b (.c (BitVec.ofInt 64 d)))], req n)', '(E.add b (.c (BitVec.ofInt 64 d))).sext 48)], req n)', r'.*\], ', 'the base written back extends the sign of bit 47'),
    (A, 'some { acc := some { addr, size, store := ws }', 'some { acc := some { addr := addr.ext 0 47, size, store := ws }', r'st.*\[x\d+(, \d+)?\]$', 'stores use 47 bits of the address'),
]
out, lines, unit, n, *bases = sys.argv[1:]
here = os.path.dirname(os.path.abspath(__file__)); os.chdir(here); os.makedirs(out, exist_ok=True)
seeds = BOTH + (A64 if os.uname().machine == 'aarch64' else X86)
L = open(lines + '.map').read().splitlines()
run = lambda c, **k: sp.run(c, capture_output=True, text=True, **k)
def test(hw, pattern, tmp):
    """The first address of the memory at which hw reports a difference; 'absent' if the processor lacks all the lines."""
    if pattern == 'whole': pattern, c = None, [[hw, unit + '.S', unit + '.map', 'whole', '4', '1', '--', './%s.bin' % unit]]
    elif pattern:
        some = [l for l in L if l[0] == 'l' and re.match(pattern, l.split('\t')[-1])]; assert some, pattern
        keep = some[::len(some) // 80 + 1] + [l for l in L if l[0] == 'd'] + [l for l in L if l.split('\t')[-1].startswith('mov x')][:1]
        open(tmp + '/m.map', 'w').write('\n'.join(keep) + '\n'); c = [[hw, 'lines0', tmp + '/m.map', 'each', n, '1', '0', '1', '--', './%s.bin' % lines]]
    else: c = [[hw, unit + '.S', unit + '.map', *m, '--', './%s.bin' % unit] for m in (['each', '4', '1', '0', '1'], ['whole', '4', '1'])]
    for b in ['20000000'] + bases:
        r = [run(x, env=dict(os.environ, BASE=b)) for x in c]
        if any(re.search('^DIFF', x.stdout, re.M) for x in r): return b
        assert all(x.returncode == 0 and re.search('^(END|reached)', x.stdout, re.M) for x in r), r[0].stdout[-300:] + r[0].stderr[-300:]
        if pattern and r[0].stdout.count('ABSENT ') >= len(keep) - 2: return 'absent'
free = queue.Queue()
def one(seed):
    file, old, new, pattern, what = seed; w = free.get(); p = '%s/Isa/%s.lean' % (w, file); t = open(p).read()
    try:
        if test('./hw', pattern, w) not in (None, 'absent'): return 'FAULT the unchanged model differs', what
        open(p, 'w').write(t.replace(old, new)); r = run(['lake', 'build', 'hw'], cwd=w)
        if r.returncode: return 'FAULT does not build: ' + ' '.join(re.findall('error.*', r.stdout)[:1]), what
        b = test(w + '/.lake/build/bin/hw', pattern, w)
        return {None: 'FAULT missed', 'absent': 'absent', '20000000': 'shown'}.get(b, 'shown at ' + str(b)), what
    finally: open(p, 'w').write(t); free.put(w)
for s in seeds: assert open('Isa/%s.lean' % s[0]).read().count(s[1]) == 1, s[4]
if os.environ.get('ONLY'): seeds = [s for s in seeds if re.search(os.environ['ONLY'], s[4])]
J = int(os.environ.get('J', 4))
with tempfile.TemporaryDirectory() as top, ThreadPoolExecutor(J) as pool, open(out + '/wrong.txt', 'w') as f:
    for k in range(J):
        w = '%s/%d' % (top, k)
        shutil.copytree('.lake', w + '/.lake')
        for x in [x[21:-6] + '.lean' for x in glob.glob('.lake/build/lib/lean/*/**/*.olean', recursive=True)] + glob.glob('NistP/GoSmall/Asm/*.S'):      # what hw imports and reads
            os.makedirs(os.path.dirname(w + '/' + x), exist_ok=True); shutil.copy(x, w + '/' + x)
        for x in 'Hw.lean', 'Ifma.lean', 'lakefile.toml', 'lean-toolchain': shutil.copy(x, w)
        free.put(w)
    R = []
    for r, what in pool.map(one, seeds): R.append(r); print(what + ':', r, file=f, flush=True); print(what + ':', r, flush=True)
sys.exit(any(r.startswith('FAULT') for r in R))
