"""pieces.py COMPILED OUT X64|A64 SRC: writes to OUT the modules BinX64{A1,A2,..,B,C,Ok}.lean (or BinA64), which check a binary in the kernel,
and sets the place of keccak_f in Sponge/SignerPlace.lean beside SRC.
COMPILED is the folder written by Compile.lean, and SRC is the file OnBinary/Src.lean. After a change of the program only."""
import sys, json, re, os, glob
made, d, name, size, src = sys.argv[1] + '/', sys.argv[2] + '/', 'Bin' + sys.argv[3], 2200, 'srcBin'
count = {int(k): v[1] for k, v in json.load(open(made + name + '.json')).items()}
text = open(sys.argv[4]).read()
head = text[text.index(': Source where'):text.index('  H := [')] if 'List.zip' in text else text[:text.index('  H := [')]
keys = [int(k) for k in re.findall(r'\b(\d{3,})\b(?=[,\]])', head)]
groups, cur, n = [], [], 0
for k in sorted(keys, key=lambda k: -count.get(k, 0)):
    c = count.get(k, 0) + 20
    if cur and n + c > size: groups.append(cur); cur, n = [], 0
    cur.append(k); n += c
groups.append(cur)
os.makedirs(d, exist_ok=True)
for f in glob.glob(d + name + 'A[0-9]*.lean'): os.remove(f)
def put(mod, imports, doc, body):
    open(d + name + mod + '.lean', 'w').write(''.join('import %s\n' % i for i in imports) + '/-! %s -/\nopen MlDsa MlDsa.Processor MlDsa.Processor.%s\nnamespace Small.%s\nopen Lang\n\n%s\nend Small.%s\n' % (doc, name, name, body, name))
base = ['OnBinary.Bin.%sData' % name, 'OnBinary.Src', 'OnBinary.Kit']
for i, g in enumerate(groups, 1):
    put('A%d' % i, base, 'The check of some functions.', 'def keys%d : List Nat := %s\ntheorem fns%d : keys%d.all (data.fnOk (data.laid %s) %s) = true := by decide +kernel\n' % (i, g, i, i, src, src))
put('B', base, 'The check of the hash functions.', 'theorem hfns : %s.H.all (fun x => data.hfnOk %s x.1) = true := by decide +kernel\n' % (src, src))
put('C', base + ['Lang.LogicRefl'], 'The check of tables and entries.',
    'theorem hashers : data.hooks.map (fun x => %s.H.lookup x.1) = data.hooks.map fun x => some (hasher x.2.2.1 x.2.2.2) := by kernel_rfl\n' % src +
    'theorem tabs : (%s.E ++ %s.L ++ %s.H).all (fun x => x.2.tables.all data.tabOk) = true := by decide +kernel\n' % (src, src, src) +
    'theorem gates : %s.E.all (fun x => data.gateOk x.2) = true := by decide +kernel\n' % src +
    'theorem places : %s.E.all (fun x => entries.lookup x.2.head.name == (data.gate x.2.head).map fun g => (g.2.1, g.1.w + g.1.w\')) = true := by\n  decide +kernel\n' % src +
    'theorem small : (parts.map (·.1)).sum < 2 ^ 32 ∧ stack < 2 ^ 32 ∧ ∀ x ∈ entries, x.2.2 < 2 ^ 32 := by decide +kernel\n')
ks = ', '.join('keys%d' % i for i in range(1, len(groups) + 1))
put('Ok', ['OnBinary.Bin.%s%s' % (name, m) for m in ['A%d' % i for i in range(1, len(groups) + 1)] + ['B', 'C']], 'The image passes all checks.',
    'theorem rest : data.restOk %s [%s].flatten = true := by decide +kernel\n' % (src, ks) +
    'theorem ok : data.Ok (data.laid %s) %s :=\n  data.ok_on _ %s (%s) [%s]\n    (by simp only [List.forall_mem_cons, %s]; simp) hfns rest hashers tabs gates\n'
    % (src, src, src, '.inl X64.fast_eq' if name.endswith('X64') else '.inr A64.fast_eq', ks, ', '.join('fns%d' % i for i in range(1, len(groups) + 1))))
place = os.path.dirname(os.path.abspath(sys.argv[4])) + '/../Sponge/SignerPlace.lean'
at = re.search(r'(?m)^(\d+)\t0\t\tkeccak_f\(', open(made + 'image.map').read())[1]
new = re.sub(r'(%s => )\d+' % ('false' if name.endswith('X64') else 'true'), lambda m: m[1] + at, open(place).read())
open(place, 'w').write(new)
print(len(groups), 'modules')
