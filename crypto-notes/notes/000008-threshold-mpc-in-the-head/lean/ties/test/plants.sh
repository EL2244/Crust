#!/bin/bash
# plants.sh [NUMBER...]: makes one wrong change at a time in a copy of the crates, as plants.txt lists (file, text, new text, with tabs),
# and translates the copy. A module of the proofs must then fail. So that no change is idle, src/main.rs must print other lines too.
# Each module is checked alone, on the new translation and the built objects of the other proofs, those first that name a changed
# definition. If one fails so, the whole build fails, there or earlier. Number 0 is the unchanged copy, on which none may fail.
# Without arguments it plays all numbers and writes plants.out. It needs what translate.sh and run.sh need. JOBS sets the count of jobs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
ties=$(dirname "$here") note=$(realpath "$here/../../..") work=$(mktemp -d)
export here ties note work
trap 'rm -rf "$work"' EXIT
cd "$ties"
if grep -rnw sorry Refine; then exit 1; fi
lake build -q --log-level=error
export LEAN_PATH=$(lake env printenv LEAN_PATH) PATH=$(lean --print-prefix)/bin:$PATH
check() { lean -DautoImplicit=false -Dlinter.all=false "$@" > /dev/null; }
cases() { # cases NOTE TARGET
  cd "$1/lean/ties/test"
  RUSTFLAGS='-Ctarget-cpu=native -Awarnings' cargo ${CARGO_TOOLCHAIN:-} build -q --locked --target-dir "$2"
  timeout 60 "$2/debug/translation-cases" || true
}
plant() ( # plant NUMBER
  set -e
  copy=$work/$1/${note##*/}
  mkdir -p "$copy"/{rust,lean/ties/test,lib}
  ln -s "$note/../000006-faest" "$work/$1"
  cp -r "$note"/rust/{Cargo.toml,Cargo.lock,crates} "$copy/rust"
  cp -r "$ties"/{Rust,translate*.txt} "$copy/lean/ties"
  cp -r "$ties/.lake/build/lib/lean/Rust" "$copy/lib"
  cp -r "$here"/{Cargo.toml,Cargo.lock,build.rs,src} "$copy/lean/ties/test"
  file=none
  [ $1 = 0 ] || file=$(sed -n "$1p" "$here/plants.txt" | python3 -c 'import sys
f, a, b = input().replace("\\n", "\n").split("\t"); p = sys.argv[1] + f; t = open(p).read()
assert t.count(a) == 1, "the text must stand once"; open(p, "w").write(t.replace(a, b)); print(f)' "$copy/rust/crates/")
  (cases "$copy" "$copy/target") > "$work/$1/cases"
  cd "$copy/lean/ties"
  [ $1 = 0 ] || grep -LxZ "crate ${file%%/*}" translate*.txt | xargs -0 rm
  "$note/../000006-faest/lean/ties/translate.sh" . > /dev/null
  export LEAN_PATH=$copy/lib:$LEAN_PATH
  for m in $(sed -n 's|^folder \(.*\)|\1/Types \1/Funs|p' translate*.txt); do check -o "$copy/lib/$m.olean" $m.lean; done
  diff -r -U0 -F '^def ' "$ties/Rust" Rust | sed -n 's/^@@.*@@ def \([^ ]*\).*/\1/p; s/^[-+]def \([^ ]*\).*/\1/p' | sed 's/_loop.*//; s/^sharing\.//' > names
  cd "$ties"
  failed=none
  for m in $({ grep -rlFf "$copy/lean/ties/names" Refine || true; find Refine -name '*.lean'; } | awk '!seen[$0]++'); do
    check $m || { [ $? = 1 ] || exit; failed=$m; break; } # another status is a crash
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
