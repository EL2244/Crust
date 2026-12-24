#!/usr/bin/env python3
"""faults.py [PATTERN] (in the Lean package, after a build): changes the table between the layers, where needed also the contracts or the Go text, one fault at a time in a copy,
builds the modules of Link and Seam (TOPS: others) and tries the trees named.  Each has to be refused.  PART=i/n shares the work among machines."""
import concurrent.futures, glob, os, re, shlex, shutil, subprocess, sys
G = 'NistP/GoSmall/'
P, T, F, V, U = G + 'Trace/Link/Plan.lean', G + 'Trace/Link/Tie.lean', G + 'Check/TraceFields.lean', G + 'Check/Vectors.lean', G + 'Check/WordUnits.lean'
sub = (P, '⟨.sub, [.cells (el x), .cells (el y)]', '⟨.sub, [.cells (el y), .cells (el x)]')
subAct = (F, '.sub (F.flat x F.heaviest) (F.flat y F.heaviest)', '.sub (F.flat y F.heaviest) (F.flat x F.heaviest)')
faults = [  # name, trees, edits
 ('control', 'P384Words:Sign', []),
 ('sub swapped in plan', '', [sub]),
 ('sub swapped in plan and act', 'P384Words:Sign', [sub, subAct]),
 ('sub swapped in plan, act and the Go caller', 'P384Words:Sign', [sub, subAct, ('../go/p384.go', r're:(\.sub\()(&a?\w+\[[^,]*), ([^)]*\])\)', r'\1\3, \2)')]),
 ('mul swapped in plan', 'P384Words:Sign', [(P, '⟨.mul, [.cells (el x), .cells (el y)]', '⟨.mul, [.cells (el y), .cells (el x)]')]),
 ('pick writes swapped in plan', '', [(P, '.word d], [el x, el n], 0, []⟩', '.word d], [el n, el x], 0, []⟩')]),
 ('put one word longer', '', [(P, 'let w := span t (step * (F.words - 1) + 1)', 'let w := span t (step * (F.words - 1) + 2)')]),
 ('scan from offset 0', '', [(P, '[.table h off len, .word (.dat i)]', '[.table h 0 len, .word (.dat i)]')]),
 ('three: stride of groups', '', [(P, '(off + 4 * limbs * g) 12', '(off + 4 * limbs * g + 4) 12')]),
 ('diff swapped in plan', '', [(P, 'k.count = 2 then some ⟨.diff, [.words (.dat a), .words (.dat b)]', 'k.count = 2 then some ⟨.diff, [.words (.dat b), .words (.dat a)]')]),
 ('entry writes swapped', '', [(P, '[span x n, span y n], 0, []⟩', '[span y n, span x n], 0, []⟩')]),
 ('merge keeps its limbs', '', [(P, '[], 9, span l n⟩', '[], 9, []⟩')]),
 ('split keeps the high limbs', '', [(P, '[span l n], 0, high l n⟩', '[span l n], 0, []⟩')]),
 ('unit without junk', '', [(P, 't.lanes.map (·.1.cells.map σ), 0, t.junk.map σ⟩', 't.lanes.map (·.1.cells.map σ), 0, []⟩')]),
 ('look without junk', '', [(P, 's.lanes.map (·.1.cells.map σ), 0, s.junk.map σ⟩', 's.lanes.map (·.1.cells.map σ), 0, []⟩')]),
 ('woven keeps the cells of the table', '', [(P, '[], n, span a n⟩', '[], n, []⟩')]),
 ('woven may overlap the space', '', [(P, '(a + n ≤ σ 0 ∨ σ 0 + V.size ≤ a) ∧ ', '')]),
 ('add521: overlaps without a text', '', [(T, '[el "add" [.o w, .i w, .i w], el "add" [.o w, .on 0, .i w], el "add" [.o w, .i w, .on 0], el "add" [.o w, .on 0, .on 0]]', '[el "add" [.o w, .i w, .i w]]')]),
 ('words.add: overlap without a text', '', [(T, ', (.modulus, fn "words.add" [.o 9, .on 0, .i 9], any)]', ']')]),
 ('mul: overlap without a text', '', [(T, '[el "mul" [.o w, .i w, .i w] true]', '[el "mul" [.o w, .i w, .i w]]')]),
 ('elements may overlap in part', 'P521Words:Sign', [(F, 'z == x || z + F.words ≤ x || x + F.words ≤ z', 'true || z == x || z + F.words ≤ x || x + F.words ≤ z')]),
 ('put may overlap its source', 'P521Words:Sign', [(F, ' ∧ (x + F.words ≤ t ∨ t + n ≤ x)', '')]),
 ('pick may overlap', 'P521Words:Verify', [(F, 'if x + F.words ≤ n ∨ n + F.words ≤ x then', 'if True then')]),
 ('words.sub may lie on its first operand', 'P384Words:Sign', [(F, '("words.sub", { written := [0], over := some 2,', '("words.sub", { written := [0], over := some 1,')]),
 ('words.add may lie on its second operand', 'P384Words:Sign', [(F, '("words.add", { written := [0], over := some 1 })', '("words.add", { written := [0], over := some 2 })')]),
 ('product modulo p', '', [(T, '("modulus.mul@n" ++ b', '("modulus.mul@p" ++ b')]),
 ('reduce of the other modulus', '', [(T, 'if m = c.p then f ("p" ++ b ++ "m") else if m = c.n then f ("n" ++ b ++ "m")', 'if m = c.p then f ("n" ++ b ++ "m") else if m = c.n then f ("p" ++ b ++ "m")')]),
 ('public inversion for secrets', '', [(T, 'if shown then "inversePublic_" else "inverse_"', 'if shown then "inverse_" else "inversePublic_"')]),
 ('modulus.mul of p in Go', 'P384Words:Verify', [('../go/ecdsa.go', r're:c\.n\.mul\(', 'c.p.mul(')]),
 ('units on words: pointers shifted', 'P384Six:Sign', [(U, 'map (low, ptrs.map (· - low), ·)', 'map (low + 1, ptrs.map (· - low), ·)')]),
 ('space: cells shifted', 'P384Wide:Sign', [(V, 'else w + (i - V.first), r.drop', 'else w + (i - V.first) + 1, r.drop')]),
 ('space: aside not sized', 'P384Trios:Sign', [(V, 'if n = V.aside then rest u r else none', 'rest u r')]),
 ('space: rows not checked', 'P384Wide:Sign', [(V, 'if r.take (rows + 1) = .items rows :: (List.range rows).map fun k => .cells (w + V.stride * k) V.stride then', 'if True then')]),
 ('looked: whole table for a half', 'P384Trios:Sign', [(V, 'if V.halved then 2 * n else n', 'n')]),
 ('given: any pace', 'P384Wide:Sign', [(V, 'if r.getLast? = some (.dat 999) then', 'if True then')]),
 ('halves swapped', 'P384Pairs:Verify', [(V, '[.cells l (n / 2), .cells (l + n / 2) (n / 2), t, d]', '[.cells (l + n / 2) (n / 2), .cells l (n / 2), t, d]')]),
 ('divide: other words back', '', [(G + 'Words/IfmaMain.lean', 'y.getD (i - 48) 0 else x', 'y.getD (i - 47) 0 else x')]),
 ('divide: matrix not written', '', [(G + 'Words/IfmaMain.lean', 'after 8 x (divide n b x)', 'after 0 x (divide n b x)')]),
 ('update30: function of the other bound', '', [(G + 'Words/Avx2Main.lean', 'after 0 x (update l x)', 'after 0 x (update (2 ^ 29 - l) x)')]),
 ('divide30: secret unit shown', '', [(G + 'Words/Avx2Main.lean', '[n, b.toNat], fun x => after 8 x (divide n b x)', '[n, b.toNat], fun x => after 8 x (divide n (!b) x)')]),
 ('divide: name of another unit', '', [(G + 'Trace/Link/TieIfma.lean', 'divideCall ifma.data.length e ·', 'divideCall ifma.data.length e\' ·')]),
 ('seam: cells a word off', '', [(G + 'Seam/Memory.lean', '(L.object i).plus (r.1 + 8 * t)', '(L.object i).plus (r.1 + 8 * t + 8)')]),
 ('seam: tables from their start', '', [(G + 'Seam/Bind.lean', '{ content := .table h, off := 8 * o, slice := slice n }', '{ content := .table h, off := 0, slice := slice n }')]),
 ('seam: arguments stacked in reverse', '', [(G + 'Seam/Memory.lean', 'List W := gs.zipIdx.flatMap', 'List W := gs.zipIdx.reverse.flatMap')]),
 ('seam: results may lie on cells', '', [(G + 'Seam/Memory.lean', '(∀ c < L.count, Apart (L.object i) (g.bytes env) (L.cell c) 8) ∧', 'True ∧')]),
 ('seam: results on any argument', '', [(G + 'Seam/Memory.lean', 'g.on = some j ∧ L.object i = L.object j ∨', 'L.object i = L.object j ∨')]),
 ('seam: no room on the stack', '', [(G + 'Seam/Memory.lean', 'def room : ℕ := 64', 'def room : ℕ := 16')]),
 ('seam: sve the other way', '', [(G + 'Seam/Targets.lean', '(186, .ofNat 64 sve.toNat)', '(186, .ofNat 64 (!sve).toNat)')]),
 ('seam: holes have no size', '', [(G + 'Seam/Bind.lean', '| .nil => 0 | _ => 8', '| .nil => 0 | _ => 0')]),
 ('seam: units write nothing back', '', [(G + 'Seam/Serving.lean', 'if m.opened o.2.1.blk then m.write', 'if false then m.write')]),
]
link = ['NistP.GoSmall.Trace.Link.' + os.path.basename(f)[:-5] for f in glob.glob(G + 'Trace/Link/*.lean')]
link.append('NistP.GoSmall.Seam.All'); harmless = {'control', 'halves swapped'}      # halves: no call has this form (Tidy.typed)
def one(x):
    name, trees, edits = x
    d = os.path.realpath('..') + '-' + re.sub(r'\W', '', name)
    subprocess.run(f'rm -rf {shlex.quote(d)}; cp -al .. {shlex.quote(d)}; cd {shlex.quote(d)}/proofs; find .lake/build ! -type d ! -name "*.olean*" ! -name "*.so" ! -name "*.o" ! -name "*.export" -size -2000k -print0 | xargs -0 -n 500 sh -c \'for f; do cp -p --remove-destination "$OLDPWD/$f" "$f"; done\' sh', shell=True, check=True, env=dict(os.environ, OLDPWD=os.getcwd()))
    try:
        for f, a, b in edits:
            t = open(f).read()
            new = re.sub(a[3:], b, t, count=1) if a.startswith('re:') else t.replace(a, b, 1)
            if new == t: return name, 'NOT APPLIED ' + f
            os.remove(f'{d}/proofs/{f}'); open(f'{d}/proofs/{f}', 'w').write(new)
        tops = os.environ['TOPS'].split() if 'TOPS' in os.environ else link
        r = subprocess.run(['lake', 'build', *tops], cwd=d + '/proofs', capture_output=True, text=True, errors='replace')
        built = '' if r.returncode == 0 else 'refused by ' + ' '.join(sorted(set(re.findall(r'^error: NistP/GoSmall/(\S+?\.lean:\d+)', r.stdout, re.M)))[:4])
        tried = ''
        if trees and (not built or os.environ.get('TRY')) and not any(e[0] == V for e in edits):
            r = subprocess.run([sys.executable, G + 'Trace/try.py', '../go', trees], cwd=d + '/proofs', capture_output=True, text=True, errors='replace')
            tried = '; trees pass' if r.returncode == 0 else '; trees: ' + r.stderr.strip()[-400:][:160]
        return name, (built or 'PASSES') + tried
    finally: shutil.rmtree(d, ignore_errors=True)
part, parts = map(int, os.environ.get('PART', '0/1').split('/')); bad = []
with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', 6))) as pool:
    for n, v in pool.map(one, [f for f in faults if re.search(''.join(sys.argv[1:]), f[0])][part::parts]):
        print(f'{n}: {v}', flush=True)
        if (v.startswith('refused') or '; trees: refused' in v) == (n in harmless): bad.append(n)
print('not as expected:', bad); sys.exit(bool(bad))
