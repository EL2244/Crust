"""python3 cut.py LEAN_DIR IMAGE [OPS]: writes the modules MoulinBinary/Bin/IMAGE{A1,A2,..,B,C,Ok}.lean, which check the binary in the kernel.
IMAGE: the name of the program (PhaseCoord, BatchCoord: in CoordinatorBinary; Checks: in CallerBinary), then X64 or A64. OPS: operations in one module."""
import sys, json, re, os, glob
root, name = sys.argv[1], sys.argv[2]; size = int(sys.argv[3]) if len(sys.argv) > 3 else 2200
prog = name[:-3]; src = 'src' + prog; top = {'Checks': 'CallerBinary', 'PhaseCoord': 'CoordinatorBinary', 'BatchCoord': 'CoordinatorBinary.BatchCoord'}.get(prog, 'MoulinBinary'); d = root + '/' + top.replace('.', '/') + '/Bin/'
count = {int(k): v[1] for k, v in json.load(open(d + name + '.json')).items()}
text = open(d + '../Src.lean').read()
head = text[text.index(': Source where'):text.index('  H := [')] if 'List.zip' in text else text[:text.index('  H := [')]
keys = [int(k) for k in re.findall(r'\b(\d{3,})\b(?=[,\]])', head)]
groups, cur, n = [], [], 0
for k in sorted(keys, key=lambda k: -count.get(k, 0)):
    c = count.get(k, 0) + 20
    if cur and n + c > size: groups.append(cur); cur, n = [], 0
    cur.append(k); n += c
groups.append(cur)
for f in glob.glob(d + name + 'A[0-9]*.lean'): os.remove(f)
def put(mod, imports, doc, body):
    open(d + name + mod + '.lean', 'w').write(''.join('import %s\n' % i for i in imports) + '/-! %s -/\nnamespace Threshold.Processor.%s\nopen Small\nopen Lang\n\n%s\nend Threshold.Processor.%s\n' % (doc, name, body, name))
base = [top + '.Bin.%sData' % name, top + '.Src', 'MoulinBinary.BinKit']
for i, g in enumerate(groups, 1):
    put('A%d' % i, base, 'The check of some functions.', 'def keys%d : List Nat := %s\ntheorem fns%d : keys%d.all (data.fnOk data.wide %s) = true := by decide +kernel\n' % (i, g, i, i, src))
put('B', base, 'The check of the hash functions.', 'theorem hfns : %s.H.all (fun x => data.hfnOk %s x.1) = true := by decide +kernel\n' % (src, src))
put('C', base + ['Lang.LogicRefl'], 'The check of tables and entries.',
    'theorem hashers : data.hooks.map (fun x => %s.H.lookup x.1) = data.hooks.map fun x => some (hasher x.2.2.1 x.2.2.2) := by kernel_rfl\n' % src +
    'theorem tabs : (%s.E ++ %s.L ++ %s.H).all (fun x => x.2.tables.all data.tabOk) = true := by decide +kernel\n' % (src, src, src) +
    'theorem entryInfos : %s.E.all (fun x => data.entryInfoOk x.2) = true := by decide +kernel\n' % src +
    'theorem kept : %s.E.all (fun x => data.keepOk keeps x.2) = true := by decide +kernel\n' % src +
    'theorem ending : %s.E.all (fun x => data.endsOk data.wide x.2%s) = true := by decide +kernel\n' % (src, ' || ["j_makee", "j_asm"].contains x.2.head.name' * (prog == 'Moulin')) +
    'theorem places : %s.E.all (fun x => entries.lookup x.2.head.name == (data.keep keeps x.2.head).map fun g => (g.2.1, g.1.w + g.1.w\')) = true := by\n  decide +kernel\n' % src +
    'theorem small : (parts.map (·.1)).sum < 2 ^ 32 ∧ stack < 2 ^ 32 ∧ ∀ x ∈ entries, x.2.2 < 2 ^ 32 := by decide +kernel\n')
ks = ', '.join('keys%d' % i for i in range(1, len(groups) + 1))
put('Ok', [top + '.Bin.%s%s' % (name, m) for m in ['A%d' % i for i in range(1, len(groups) + 1)] + ['B', 'C']], 'The image passes all checks.',
    'theorem rest : data.restOk %s [%s].flatten = true := by decide +kernel\n' % (src, ks) +
    'theorem ok : data.Ok data.wide %s :=\n  data.ok_with data.wide %s (%s) [%s]\n    (by simp only [List.forall_mem_cons, %s]; simp) hfns rest hashers tabs entryInfos\n'
    % (src, src, '.inl X64.fast_eq' if name.endswith('X64') else '.inr A64.fast_eq', ks, ', '.join('fns%d' % i for i in range(1, len(groups) + 1))))
print(len(groups), 'modules')
