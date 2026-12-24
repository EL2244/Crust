#!/bin/sh
# vectors.sh SET WORK FILE...: compiles Vectors.lean with the modules under it, for SET = 44, 65 or 87, in the folder WORK, and runs
# the lines of the files that are for this set. JOBS: number of processes.
# Under check.py mutate, after one ordinary run, it links the changed modules in MUTANT_ROOT with the others and stops at the first wrong case.
set -e
src=$(dirname "$(dirname "$(realpath "$0")")") set=$1 work=$2 jobs=${JOBS:-$(nproc)}; shift 2
export PATH=${LEANROOT:-$(cd "$src" && lean --print-prefix)}/bin:$PATH
mkdir -p "$work/obj" "$work/run"; work=$(realpath "$work")
tool=$(dirname "$(realpath "$0")")/Vectors.lean
python3 - "$src/shared" "$src/common" "$src/$set" "$src/../../000010-single-framework/lean" "$src/../../000014-standards/lean" "$work/obj" "$tool" > "$work/Makefile.$$" <<'END'
import os, re, sys
*src, obj, tool = sys.argv[1:]
seen = {}
def visit(m, path, root):
    if m in seen: return
    seen[m] = f'{obj}/{m.replace(".", "/")}'
    below = [(d, f'{r}/{d.replace(".", "/")}.lean', r) for d in re.findall(r'(?m)^(?:public )?(?:meta )?import ([\w.]+)', open(path, encoding='utf8').read()) for r in src]
    below = [x for x in below if os.path.exists(x[1])]
    for x in below: visit(*x)
    o = seen[m]
    print(f'{o}.olean: {path}', *[seen[d] + '.olean' for d, _, _ in below])
    print(f'\tmkdir -p $(@D) && lean -Dlinter.all=false -DElab.async=false --tstack=262144 -R {root} -o $@ -c {o}.c $<')
visit('Vectors', tool, os.path.dirname(tool))
print(f'{obj}/vectors:', *[o + '.lazy.o' for o in seen.values()])
print('\tleanc -o $@ $^\n%.lazy.o: %.lazy.c\n\tleanc -O2 -c -o $@ $<')
print('modules:\n\t@echo', *seen.values())
END
mv "$work/Makefile.$$" "$work/Makefile"
build() { LEAN_PATH="$work/obj" make -s -j"$jobs" -f "$work/Makefile" "$@"; }
[ -n "$MUTANT_ROOT" ] || build "$work/obj/Vectors.olean" > "$work/log"
# A compiled module evaluates its constants when it is loaded, and some are distributions over all matrices.
# Here each is evaluated at its first use.
python3 - "$work/obj" $(build modules) > "$work/changed.$$" <<'END'
import os, re, sys
obj, root = sys.argv[1], os.environ.get('MUTANT_ROOT')
files = [root + o[len(obj):] if root and os.path.exists(root + o[len(obj):] + '.c') else o for o in sys.argv[2:]]
text = {o: open(o + '.c').read() for o in files}
eager = re.compile(r'(?m)^(\w+) = _init_\1\(\);\nlean_mark_persistent\(\1\);\n')
names = {x for t in text.values() for x in eager.findall(t)}
def lazy(m):
    kind, x = m.groups()
    if x not in names: return m[0]
    body = ';' if kind == 'extern' else f' {{ static lean_object* v; if (!v) lean_mark_persistent(v = _init_{x}()); return v; }}'
    return ('' if kind == 'extern' else f'static lean_object* _init_{x}(void);\n') + f'lean_object* get_{x}(void){body}\n#define {x} get_{x}()'
for o, t in text.items():
    print(o)
    if not root or o.startswith(root): open(o + '.lazy.c', 'w').write(re.sub(r'(?m)^(LEAN_EXPORT|extern|static) lean_object\* (\w+);$', lazy, eager.sub('', t)))
END
if [ -n "$MUTANT_ROOT" ]; then
  all=$(cat "$work/changed.$$"); rm "$work/changed.$$"
  for o in $all; do case $o in "$MUTANT_ROOT"/*) leanc -O1 -c -o $o.lazy.o $o.lazy.c || exit 137;; esac; done
  leanc -o "$MUTANT_ROOT/vectors" $(printf '%s.lazy.o ' $all) || exit 137      # 137: no verdict
  case $MUTANT_MODULES in *Keccak*) grep -v ^dsa;; *) grep ^dsa;; esac < "$work/cases" > "$MUTANT_ROOT/cases"
  ulimit -s 1000000; exec "$MUTANT_ROOT/vectors" fast < "$MUTANT_ROOT/cases"
fi
rm "$work/changed.$$"; build "$work/obj/vectors"
rm -f "${work:?}"/run/*
# Beside the files: inputs whose lengths lie around a multiple of the rate, against Python's hashlib.
edges() { python3 -c 'import hashlib
for b, r in (128, 168), (256, 136):
    for n in r - 2, r - 1, r, r + 1, 2 * r - 1: m = bytes(i % 251 for i in range(n)); print("shake", b, m.hex(), hashlib.new(f"shake_{b}", m).hexdigest(r + 1))'; }
{ edges; cat "$@"; } | grep -E "^(dsa-[a-z]+ $set|sha3|shake) " | awk '{print ++n[$1], $0}' | sort -sn -k1,1 | cut -d' ' -f2- > "$work/cases"      # the kinds in turn
split -n r/"$jobs" "$work/cases" "$work/run/in."
ulimit -s 1000000
ls "$work"/run/in.* | xargs -P "$jobs" -I{} sh -c '"$1" < {} > {}.out' sh "$work/obj/vectors"
cat "$work"/run/*.out | sort | uniq -c
echo "set $set: $(cat "$work"/run/*.out | grep -c ' ok$') cases pass, $(cat "$work"/run/*.out | grep -c ' outside$') lie outside Algorithms 6 to 8"
test "$(cat "$work"/run/*.out | wc -l)" = "$(cat "$work"/run/in.?? | wc -l)" && ! grep -q WRONG "$work"/run/*.out && echo PASSED
