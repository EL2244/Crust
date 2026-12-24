#!/bin/bash
# usage: Test/run.sh [one] [tables] [build] [lines] [games] [vectors] [reductions]      (default: all but one; see TESTS.md)
# JOBS is the number of parallel jobs. The script stops at the first failure.
set -euo pipefail
cd "$(dirname "$0")/.."
trap 'status=$?; [ $status = 0 ] || echo "FAILED: ${part:-setup}" >&2' EXIT
JOBS=${JOBS:-4}
export LEAN_NUM_THREADS=$JOBS

# Lean only warns of an unfinished proof, and an `example` leaves nothing for the audit or the replay to check.
strict() {
  mkdir -p .lake
  "$@" 2>&1 | tee .lake/output.txt
  if grep -E 'declaration uses|PANIC' .lake/output.txt >&2; then exit 1; fi
}

part_build() {
  local shortcuts='native|bv_decide|ofReduce|sorry|\badmit\b|skipKernelTC|«'
  if grep -rnE --include='*.lean' "$shortcuts" Faest Potluck Rep3 Shamir Test Challenge.lean Solution.lean >&2; then exit 1; fi
  # Outside the tests, compiled code is that of the definitions, and nothing but Init is imported.
  local meta='\b(unsafe|partial|opaque|implemented_by|extern|csimp)\b|^import (Lean|Std|Test)|^private def \S+ : Prop'
  if grep -rnE --include='*.lean' --exclude-dir=Test "$meta" Faest Potluck Rep3 Shamir Challenge.lean Solution.lean >&2; then exit 1; fi
  strict lake build Faest Potluck Rep3 Shamir Solution Test
}

part_one() {
  strict lake build Potluck.Binding.Main
  printf 'import Potluck.Binding.Main\nopen Faest.Binding\ntheorem t : MessageBound := messageBound\n#print axioms t\n' > .lake/One.lean
  lake env lean .lake/One.lean | grep -x "'t' depends on axioms: \[propext, Classical.choice, Quot.sound\]"
}

part_lines() {
  lines() { find "$@" -name '*.lean' -exec cat {} + | wc -l; }
  for folder in Faest Potluck Rep3 Shamir; do
    echo "$folder: $(lines $folder) lines, $(lines $folder/Spec ! -path '*/Laws/*') in Spec outside Laws"
  done
  echo "tables: $(lines Faest/Spec/Tables -name 'T*') lines; quantum files of Faest/Spec: $(lines Faest/Spec -name 'Q*') lines"
}

part_tables() {
  # The generated files equal those that the generators write from tables/.
  local copy; copy=$(mktemp -d)
  mkdir -p "$copy"/Faest/{Spec,Proof}/Tables
  cp -r tables "$copy"
  (cd "$copy" && python3 "$OLDPWD/Test/gen_tables.py" && python3 "$OLDPWD/Test/gen_tablesok.py")
  for file in "$copy"/Faest/*/Tables/*; do cmp "$file" "${file#"$copy"/}"; done
  for file in Faest/Spec/Tables/T[0-9]* Faest/Proof/Tables/OK[0-9]*; do cmp "$file" "$copy/$file"; done
  rm -r "$copy"
}

part_games() {
  lake build games reductions
  ulimit -s unlimited
  LEAN_ABORT_ON_PANIC=1 .lake/build/bin/games
  printf '%s\n' {EM-,}128f\ {hybrids,inverter,strong-inverter,broken,simulators,trees} |
    LEAN_ABORT_ON_PANIC=1 xargs -L 1 -P "$JOBS" .lake/build/bin/reductions
}

part_vectors() {
  lake build kat primekat rejected
  ulimit -s unlimited
  for set in {EM-,}{256,192,128}{s,f}; do
    # KAT_FEW skips the altered signatures, which are slow to verify.
    case $set in *128f) few="-u KAT_FEW" ;; *) few=KAT_FEW=1 ;; esac
    for vectors in "kats_first.json 0" "kats_second.json 0" "kats_second_xk.json 1"; do
      echo "$few .lake/build/bin/kat Test/$vectors $set"
    done
  done | LEAN_ABORT_ON_PANIC=1 xargs -L 1 -P "$JOBS" env | tee .lake/vectors.txt
  [ "$(grep -c 'self-check: true' .lake/vectors.txt)" = 36 ]
  [ "$(grep -c 'key true sign true' .lake/vectors.txt)" = 39 ]
  echo "39 vectors match"
  LEAN_ABORT_ON_PANIC=1 KAT_FEW=1 .lake/build/bin/kat Test/kats_wrap.json 0 | tee .lake/wrap.txt
  [ "$(grep -c 'key true sign true' .lake/wrap.txt)" = 2 ]
  echo "2 vectors match in which the counter of the PRG wraps"
  LEAN_ABORT_ON_PANIC=1 .lake/build/bin/rejected | cmp - Test/kats_rejected.json
  echo "60 signatures that fail one check are rejected"
  printf '%s\n' {EM-,}128{s,f} | LEAN_ABORT_ON_PANIC=1 xargs -L 1 -P "$JOBS" \
    .lake/build/bin/primekat ../potluck/rust/crates/faest/tests/vectors.txt | tee .lake/prime.txt
  [ "$(grep -c '^ok' .lake/prime.txt)" = 12 ]
  echo "12 vectors of FAEST′ match"
}

part_reductions() {
  lake build qreductions
  ulimit -s unlimited
  for part in key tree mu prp other; do
    for set in EM-128f 128f; do echo ".lake/build/bin/qreductions $set $part"; done
  done | LEAN_ABORT_ON_PANIC=1 xargs -L 1 -P "$JOBS" env | tee .lake/reductions.txt
  [ "$(grep -c '^ok' .lake/reductions.txt)" = 76 ]
}

[ $# -gt 0 ] || set -- tables build lines games vectors reductions
for part in "$@"; do
  "part_$part"
  echo "passed: $part"
done
