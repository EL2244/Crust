"""source.py OUT RUN..: writes to OUT the modules Src{,A,B,Ok}.lean of OnBinary, which list the procedures of the program.
RUN FILE is a command that checks a Lean file and prints its messages. After a change of the program only."""
import sys, re, subprocess, tempfile, json, os
root, run, name, low, module = sys.argv[1], sys.argv[2:], 'Bin', 'bin', 'OnProgram.Entry'
entries = 'def binEntries : List Proc := OnProgram.entries\n'
probe = '''import Lean
import Lang.PrintOnce
import %s
namespace MlDsa
open Lang
%s
partial def gather (l : List Proc) (c : Stmt) : List Proc := c.direct.foldl (fun l q => if l.any (·.head.name == q.head.name) then l else gather (q :: l) q.body) l
partial def hashes : Stmt → List (Dom × Nat)
  | .seq a b | .ite _ a b => hashes a ++ hashes b | .for _ _ _ b => hashes b | .xof d _ p => [(d, p.length)] | _ => []
open Lean in
unsafe def names : CoreM (List (String × Proc)) := do
  let env ← getEnv
  env.constants.toList.filterMapM fun (n, c) => do
    if c.type.isConstOf ``Proc && !n.isInternal && c.levelParams.isEmpty && !isNoncomputable env n then
      try pure (some (n.toString, ← evalConst Proc n)) catch _ => pure none
    else pure none
open Lean in
unsafe def out : CoreM Unit := do
  let ns ← names
  let find (p : Proc) := ((ns.find? fun x => x.2.head.name == p.head.name && x.2 == p).map (·.1)).getD ("MISSING " ++ p.head.name)
  let L := %sEntries.foldl (fun l p => gather l p.body) []
  let hs := ((L ++ %sEntries).flatMap (hashes ·.body)).eraseDups
  let H := hs.foldl (fun l (d, k) => gather l (hasher d k).body) []
  let dom : Dom → String | .shake256 => ".shake256" | .shake128 => ".shake128"
  IO.println (toJson (%sEntries.map (key ·.head.name), L.map fun p => (key p.head.name, find p),
    H.map (fun p => (key p.head.name, find p)) ++ hs.map fun (d, k) => (key (hasher d k).head.name, s!"hasher {dom d} {k}"))).compress
#eval out
end MlDsa
''' % (module, entries, low, low, low)
with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f: f.write(probe)
said = subprocess.run(run + [f.name], capture_output=True, text=True).stdout; os.remove(f.name)
line = [l for l in said.split('\n') if l.startswith('[[')]
if not line or 'MISSING' in line[0]: sys.exit(said)
E, (L, H) = json.loads(line[0])
def wrap(xs):
    out, cur = [], '  '
    for x in xs:
        if len(cur + x) > 135: out.append(cur.rstrip()); cur = '  '
        cur += x + ', '
    return '\n'.join(out + [cur[:-2]])
pairs = lambda l: wrap(['(%d, %s)' % (int(k), n.replace('MlDsa.Lang.', '').replace('MlDsa.', '')) for k, n in l])
src, d = 'src' + name, root + '/Src'; os.makedirs(root, exist_ok=True)
open(d + '.lean', 'w').write('import Small.TopDef\nimport %s\n/-! The procedures of the program, by the keys of their names. -/\nopen MlDsa MlDsa.Processor\nnamespace Small\nopen Lang\n\n%sdef %s : Source where\n  E := List.zip [\n%s] %sEntries\n  L := [\n%s]\n  H := [\n%s]\n\nend Small\n'
    % (module, entries, src, wrap([str(int(k)) for k in E]), low, pairs(L), pairs(H)))
def put(mod, imports, doc, body):
    open(d + mod + '.lean', 'w').write(''.join('import %s\n' % i for i in imports) + '/-! %s -/\nopen MlDsa MlDsa.Processor\nnamespace Small.%sSrc\nopen Lang\n\n%s\nend Small.%sSrc\n' % (doc, name, body.replace('SRC', src), name))
put('A', ['OnBinary.Src', 'Small.SrcKit', 'Lang.LogicRefl'], 'Keys and callees of the program.',
'''theorem keys : (SRC.E ++ SRC.L ++ SRC.H).all (fun x => x.1 == key x.2.head.name) = true := by decide +kernel
theorem own : SRC.E.map (fun x => SRC.E.lookup x.1) = SRC.E.map fun x => some x.2 := by kernel_rfl
theorem calls : SRC.sites.map (fun q => (SRC.E.lookup (key q.head.name), SRC.L.lookup (key q.head.name))) =
    SRC.sites.map fun q => (none, some q) := by kernel_rfl
theorem inner : SRC.inners.map (fun q => SRC.H.lookup (key q.head.name)) = SRC.inners.map some := by kernel_rfl
theorem quiet : SRC.H.all (fun x => x.2.body.hashes.isEmpty && (!x.2.body.speaks && x.2.fine)) = true := by decide +kernel
theorem entries : SRC.E.map (·.2) = %sEntries := by kernel_rfl
''' % low)
put('B', ['OnBinary.Src', 'Small.SrcKit'], 'The static check of each procedure on its own text.',
'''theorem top : SRC.E.all (fun x => x.2.top && sizesOk x.2.head) = true := by decide +kernel
theorem fine0 : (part 2 0 SRC.L).all (·.2.fine) = true := by decide +kernel
theorem fine1 : (part 2 1 SRC.L).all (·.2.fine) = true := by decide +kernel
''')
put('Ok', ['OnBinary.SrcA', 'OnBinary.SrcB'], 'The source is closed.',
'''theorem ok : SRC.Ok := SRC.ok_of keys own top (all_parts 2 (by decide) fun k hk => match k, hk with | 0, _ => fine0 | 1, _ => fine1)
  calls inner quiet
''')
print(len(E), 'entries,', len(L), 'procedures,', len(H), 'for hashing')
