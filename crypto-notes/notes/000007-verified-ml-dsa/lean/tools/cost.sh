#!/bin/sh
# cost.sh WORK SET [KEYS]: compiles Cost.lean against the modules that build.py has built in WORK, and runs it on both binaries of SET.
# Only the modules that hold code in use are compiled. JOBS: number of processes. The three runs need up to 8 GB each. cost.txt holds the output for the three sets.
set -e
src=$(dirname "$(dirname "$(realpath "$0")")") work=$(realpath "$1") set=$2 keys=${3:-2} jobs=${JOBS:-$(nproc)}
export PATH=${LEANROOT:-$(cd "$src" && lean --print-prefix)}/bin:$PATH
out=$work/cost-$set; mkdir -p "$out"; rm -f "$out"/*.lazy.*; export LEAN_PATH=$work/$set:$out
flags="-DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -DElab.async=false --tstack=262144"
for m in Fast Cost; do lean $flags -R "$src/tools" -o "$out/$m.olean" -c "$out/$m.c" "$src/tools/$m.lean"; done
cat > "$out/Used.lean" <<'END'
import Lean
import Cost
open Lean
partial def used (env : Environment) (n : Name) (s : NameSet) : NameSet :=
  if s.contains n then s else match IR.findEnvDecl env n with
    | some d => (IR.collectUsedDecls env [d]).foldl (fun s m => used env m s) (s.insert n)
    | none => s
#eval show CoreM Unit from do
  let env ← getEnv
  let mods := (used env `main {}).foldl (fun s n => (env.getModuleIdxFor? n).elim s fun i => s.insert env.header.moduleNames[i]!) ({} : NameSet)
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless [`Init, `Std, `Lean].contains m.getRoot do IO.println s!"{m} {mods.contains m} {" ".intercalate (d.imports.map (toString ·.module)).toList}"
END
lean "$out/Used.lean" > "$out/modules"
awk '$2 == "true" && $1 != "Cost" && $1 != "Fast" {print $1}' "$out/modules" | xargs -P "$jobs" -I{} sh -c '
  f=$(echo {} | tr . /).lean; o=$4; for r in $1/common $1/$2 $1/shared $1/../../000010-single-framework/lean $1/../../000014-standards/lean $1/../../000015-processor-model/lean; do [ ! -f $r/$f ] || break; done
  case {} in Isa.*) o=-DmaxHeartbeats=4000000;; esac; lean $o -R $r -c $3/{}.c $r/$f > /dev/null' sh "$src" "$set" "$out" "$flags"
# The other modules get an empty initializer. Constants are evaluated at their first use, as in vectors.sh. The aids to speed are those of models/native.py.
PYTHONPATH=$src/models PYTHONDONTWRITEBYTECODE=1 python3 - "$out" <<'END'
import re, sys
from native import aided
out = sys.argv[1]; rows = [x.split() for x in open(out + '/modules')]
text = {m: aided(open(f'{out}/{m}.c').read()) for m, used, *_ in rows if used == 'true'}
init = lambda m: 'initialize_' + m.replace('_', '__').replace('.', '_')
stub = '#include <lean/lean.h>\n' + ''.join(f'lean_object* {init(m)}(uint8_t);\n' for m in {d for r in rows for d in r[2:]} | {r[0] for r in rows})
for m, used, *below in rows:
    if used == 'false': stub += f'lean_object* {init(m)}(uint8_t b) {{ static int done; if (!done++) {{ ' + ''.join(f'{init(d)}(b); ' for d in below) + '} return lean_io_result_mk_ok(lean_box(0)); }\n' + f'lean_object* runtime_{init(m)}(uint8_t b) {{ return {init(m)}(b); }}\n'
open(out + '/stubs.lazy.c', 'w').write(stub)
eager = re.compile(r'(?m)^(\w+) = _init_\1\(\);\nlean_mark_persistent\(\1\);\n')
names = {x for t in text.values() for x in eager.findall(t)}
def lazy(m):
    kind, x = m.groups()
    if x not in names: return m[0]
    body = ';' if kind == 'extern' else f' {{ static lean_object* v; if (!v) lean_mark_persistent(v = _init_{x}()); return v; }}'
    return ('' if kind == 'extern' else f'static lean_object* _init_{x}(void);\n') + f'lean_object* get_{x}(void){body}\n#define {x} get_{x}()'
for m, t in text.items():
    open(f'{out}/{m}.lazy.c', 'w').write(re.sub(r'(?m)^(LEAN_EXPORT|extern|static) lean_object\* (\w+);$', lazy, eager.sub('', t)))
END
ls "$out"/*.lazy.c | xargs -P "$jobs" -I{} leanc -O2 -w -ffunction-sections -fdata-sections -c -o {}.o {}
leanc -o "$out/cost" "$out"/*.lazy.c.o -Wl,--gc-sections -Wl,--unresolved-symbols=ignore-all
export LEAN_STACK_SIZE_KB=8000000
for a in "x64 $keys" "a64 $keys" "x64 1 again"; do { echo "ML-DSA-$set $a"; "$out/cost" $a || echo FAILED; } > "$out/log $a" & done; wait
cat "$out/log x64 $keys" "$out/log a64 $keys" "$out/log x64 1 again" > "$out/log"; cat "$out/log"
! grep -q FAILED "$out/log" && echo PASSED
