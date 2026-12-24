#!/usr/bin/env python3
"""reach.py WORK IMPORTS ROOTS [KNOWN]: the lines of source that give a statement its meaning.
WORK is the folder of a build (src/ and obj/); IMPORTS, ROOTS and KNOWN are lists with commas. From each root the script follows types,
values of definitions and constructors, stops at theorems, at Lean's own library and at all that KNOWN reaches, and prints the source.
Lines of notes 000014 and 000015 are counted apart, module by module, and not printed."""
import os, subprocess, sys, tempfile
work, imports, roots = sys.argv[1:4]
known = sys.argv[4] if len(sys.argv) > 4 else ''
names = lambda s: '[' + ', '.join('``' + n for n in s.split(',') if n) + ']'
text = ''.join(f'import {m}\n' for m in ['Lean'] + imports.split(',')) + '''open Lean Elab Command
def home (env : Environment) (n : Name) : Name := (env.getModuleIdxFor? n).elim .anonymous fun i => env.header.moduleNames[i.toNat]!
def reach (env : Environment) (roots : List Name) (seen : NameSet) : NameSet := Id.run do
  let mut seen := seen
  let mut todo := roots.toArray
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || [`Init, `Std, `Lean].contains (home env n).getRoot then continue
    let some c := env.find? n | continue
    if c matches .thmInfo _ then continue
    seen := seen.insert n
    todo := todo ++ c.type.getUsedConstants ++ (c.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
    if let .inductInfo i := c then todo := todo ++ i.ctors.toArray
  return seen
run_cmd do
  let env ← getEnv
  let old := reach env KNOWN {}
  for n in (reach env ROOTS old).toList do
    if old.contains n then continue
    if let some c := env.find? n then
      if c matches .opaqueInfo _ || c matches .axiomInfo _ || c.isPartial || c.isUnsafe then IO.println s!"closed {n}"
    if let some r ← findDeclarationRanges? n then IO.println s!"at {home env n} {r.range.pos.line} {r.range.endPos.line}"
'''.replace('KNOWN', names(known)).replace('ROOTS', names(roots))
lean = (os.environ.get('LEANROOT') or subprocess.run(['lean', '--print-prefix'], cwd=os.path.dirname(os.path.realpath(__file__)), capture_output=True, text=True).stdout.strip() or sys.exit('no lean')) + '/bin/lean'
with tempfile.TemporaryDirectory() as d:
    open(d + '/Reach.lean', 'w').write(text)
    out = subprocess.run([lean, d + '/Reach.lean'], env=dict(os.environ, LEAN_PATH=work + '/obj'), capture_output=True, text=True)
if out.returncode: sys.exit(out.stdout + out.stderr)
lines, closed = {}, []
for l in out.stdout.splitlines():
    w = l.split()
    if w[:1] == ['at']: lines.setdefault(w[1], set()).update(range(int(w[2]), int(w[3]) + 1))
    if w[:1] == ['closed']: closed.append(w[1])
body, count, other = [], {}, {'Standards': 0, 'Forms': 0, 'Isa': 0}
for m in sorted(lines):
    src = open(work + '/src/' + m.replace('.', '/') + '.lean', encoding='utf-8').read().split('\n')
    keep = [k for k in sorted(lines[m]) if src[k - 1].strip()]
    if m.split('.')[0] in other: other[m.split('.')[0]] += len(keep); body += ['', f'-- {m}: {len(keep)} lines, not printed']; continue
    count[m] = len(keep); body += ['', '-- ' + m] + [f'{k:5} {src[k - 1]}' for k in keep]
groups = {}
for m, n in count.items(): g = m.split('.')[0]; groups[g] = groups.get(g, 0) + n
print('roots:', roots); print('lines:', sum(count.values()), 'in', len(count), 'modules;', ', '.join(f'{g} {n}' for g, n in sorted(groups.items())) + '; not printed: ' + ', '.join(f'{g} {n}' for g, n in other.items()))
print('opaque, partial, unsafe or axiom outside the library of Lean:', ', '.join(closed) or 'none'); print('\n'.join(body))
