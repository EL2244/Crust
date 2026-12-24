#!/bin/bash
# plants.sh [NUMBER...]: makes one wrong change at a time in a copy of the crate faest, as plants.txt lists (file, text, new text, with tabs),
# and translates the copy. A module of the proofs must then fail. So that no change is idle, src/bin/verifier.rs must print other lines too.
# Each module is checked alone, on the new translation and the built objects of the other proofs, those first that name a changed
# definition. If one fails so, the whole build fails, there or earlier. Number 0 is the unchanged copy, on which none may fail.
# Without arguments it plays all numbers and writes plants.out. It needs what translate.sh and verifier.sh need. JOBS sets the count of jobs.
set -euo pipefail
export here=$(cd "$(dirname "$0")" && pwd)
ties=$(dirname "$here"); note=$(realpath "$here/../../.."); work=$(mktemp -d)
export ties note work
trap 'rm -rf "$work"' EXIT
cd "$ties"
if grep -rnw sorry FaestRefine; then exit 1; fi
lake build -q --log-level=error
export LEAN_PATH=$(lake env printenv LEAN_PATH) PATH=$(lean --print-prefix)/bin:$PATH
check() { lean -DautoImplicit=false -Dlinter.all=false "$@" > /dev/null; }
cases() { # cases NOTE TARGET
  cd "$1/lean/ties/test"
  RUSTFLAGS='-Ctarget-cpu=native -Awarnings' cargo ${CARGO_TOOLCHAIN:-} build -q --locked --release --bin verifier --target-dir "$2"
  timeout 60 "$2/release/verifier" || true
}
plant() ( # plant NUMBER
  set -e
  copy=$work/$1/${note##*/}
  mkdir -p "$copy"/{potluck/rust,lean/ties/test,lib}
  cp -r "$note"/potluck/rust/{Cargo.toml,Cargo.lock,crates} "$copy/potluck/rust"
  cp -r "$ties"/{FaestRust,translate.txt} "$copy/lean/ties"
  cp -r "$ties/.lake/build/lib/lean/FaestRust" "$copy/lib"
  cp -r "$here"/{Cargo.toml,Cargo.lock,src} "$copy/lean/ties/test"
  file=none
  [ $1 = 0 ] || file=$(sed -n "$1p" "$here/plants.txt" | python3 -c 'import sys
f, a, b = input().replace("\\n", "\n").split("\t"); p = sys.argv[1] + f; t = open(p).read()
assert t.count(a) == 1, "the text must stand once"; open(p, "w").write(t.replace(a, b)); print(f)' "$copy/potluck/rust/crates/faest/src/")
  (cases "$copy" "$copy/target") > "$work/$1/cases"
  cd "$copy/lean/ties"
  "$ties/translate.sh" . > /dev/null
  export LEAN_PATH=$copy/lib:$LEAN_PATH
  for m in FaestRust/{Types,FunsExternal,Funs}; do check -o "$copy/lib/$m.olean" $m.lean; done
  diff -r -U0 -F '^def ' "$ties/FaestRust" FaestRust | sed -n 's/^@@.*@@ def \([^ ]*\).*/\1/p; s/^[-+]def \([^ ]*\).*/\1/p' | sed 's/_loop.*//' > names
  cd "$ties"
  failed=none
  for m in $({ grep -rlFf "$copy/lean/ties/names" FaestRefine || true; find FaestRefine -name '*.lean'; } | awk '!seen[$0]++'); do
    check $m || { failed=$m; break; }
  done
  lines=$(diff "$work/$1/cases" "$work/cases" | grep -c '^>') || true
  if [ $1 = 0 -a $failed = none ] || [ $1 != 0 -a $failed != none -a $lines -gt 0 ]; then echo -n "$1 right"; else echo -n "$1 WRONG"; fi
  echo " $file: $failed fails, $lines cases differ"
  rm -rf "$copy"
)
export -f check cases plant
numbers=${*:-0 $(seq $(grep -c '' test/plants.txt))}
(cases "$note" "$work/target") > "$work/cases"
printf '%s\n' $numbers | xargs -P "${JOBS:-$(nproc)}" -I N bash -c 'plant N' | tee "$work/out"
[ $# -gt 0 ] || sort -n "$work/out" > "$here/plants.out"
[ "$(grep -c '^[0-9]* right' "$work/out")" = "$(wc -w <<< "$numbers")" ]
