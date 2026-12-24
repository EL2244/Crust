#!/bin/bash
# kernels.sh [KERNEL...]   exports every declaration under lean/Sylvanite with all it depends on (Lean, Mathlib, Aeneas), checks
#                          that the export states the pinned claims, and has independent kernels check it from nothing
# kernels.sh on FILE [KERNEL...]   the same checks on an export made elsewhere (target/kernels/all.ndjson)
# kernels.sh one KERNEL FILE       one kernel alone
# kernels.sh release | lake ARGS   prints the folder of Lean 4.35.0 (tools/setup.sh), or runs its lake check or lake comparator
# kernels.sh build [TARGET]        builds the programs of tools/kernels
# Kernels: con-leche con-ron lean (lake check) paranoid lean4lean nanoda. These are the checkers of lake check --paranoid, which cannot
# run as it is on an export of Lean 4.34: its lean4lean expects the prelude of 4.35, and its threads of nanoda overflow their stacks.
# con-ron runs only when it is named: it needs hours for a few computations with very large numbers.
# JOBS processes run at once (con-leche takes tens of GB).
# "pins" in the place of a kernel is the comparison with the pinned claims. PASSED names a folder that keeps which kernels have accepted an export; these do not run again on it.
# PART=I/M does one piece in M, to spread over machines.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"; K=$root/target/kernels; mkdir -p $K
refuse() { echo "kernels: refused: $*" >&2; exit 1; }
ulimit -s unlimited; export LEAN_ABORT_ON_PANIC=1
l4l() { (cd "$root"/tools/kernels/lean4lean && lake build lean4lean/lean4lean:exe >/dev/null)
  echo $root/tools/kernels/lean4lean/.lake/packages/lean4lean/.lake/build/bin/lean4lean \
    --config:recDepth=1000000 --config:whnf=100000000 --config:whnfEager=100000000 --config:lazyDelta=1000000; }
[ "${1:-}" != lean4lean-command ] || { l4l; exit; }
# The release of Lean 4.35.0 carries all but lean4lean, which is built from a commit for Lean 4.34.
L=${SYLV_TC:-$HOME/.cache/sylvanite}/checkers
[ "${1:-}" != build ] || { shift; cd tools/kernels; cmp -s $L/../built/checkers .lake/release/pin || rm -rf .lake/release
  mkdir -p .lake/release/Lake; cp -u $L/../built/checkers .lake/release/pin; cp -ru $L/src/lean/LeanExport{,.lean} .lake/release/; cp -ru $L/src/lean/lake/Lake/Check .lake/release/Lake/
  grep -q ^deriving .lake/release/Lake/Check/Compare.lean ||  # instances that Lean 4.34 lacks
    sed -i 's/^namespace Lake.Check$/deriving instance BEq for Lean.QuotKind, Lean.QuotVal, Lean.InductiveVal, Lean.ConstantInfo\n&/' .lake/release/Lake/Check/Compare.lean
  [ -e .lake/release/BuiltIn.lean ] || echo "def builtIn := [$(sed -n '/^def primitiveTargets/,/^def verifyMatch/{/-- /!p}' $L/src/lean/lake/Lake/CLI/Check.lean |
    grep -o '`[A-Z.a-z]\+' | paste -sd,)]" > .lake/release/BuiltIn.lean
  exec lake build "$@"; }
[ "${1:-}" != release ] || { echo $L; exit; }
# Lake confines the checkers with bwrap; where that cannot run, tools/jail confines Lake and the checkers.
[ "${1:-}" != lake ] || { shift; cd "$K"; unset LEAN_PATH LEAN_SYSROOT LAKE_OVERRIDE_LEAN LAKE_HOME
  bwrap --ro-bind / / --tmpfs /run/user --unshare-all true 2> /dev/null && exec $L/bin/lake "$@" || exec $root/tools/jail -- $L/bin/lake "$@" --inadvisably-no-sandbox; }
[ "${1:-}" != one ] || case $2 in
  con-*) exec $L/bin/$2 --verified --jobs=${JOBS:-8} $3;;
  lean) exec tools/kernels.sh lake check --from-export $3;;
  paranoid) exec $L/bin/leanchecker-paranoid --from-export $3;;
  lean4lean) LEAN_NUM_THREADS=1 exec ${L4L:-$(l4l)} --import $3;;
  # claims.py refuses all axioms of the export but Lean's three. One thread: the others would have too small a stack.
  nanoda) exec $L/bin/nanoda_bin <(echo '{"export_file_path": "'$3'", "use_stdin": false, "num_threads": 1, "print_success_message": true, "print_axioms": false,
    "unsafe_permit_all_axioms": true, "unpermitted_axiom_hard_error": false, "nat_extension": true, "string_extension": true}');;
  *) refuse "no kernel $2";;
esac
if [ "${1:-}" = on ]; then E=$(realpath $2); shift 2; else
  mods=$(cd lean; find Sylvanite -name '*.lean' | sort | sed 's/\.lean$//; s|/|.|g')
  tools/lk build $mods > $K/build.log || refuse "lake build"
  tools/kernels.sh build export > /dev/null
  # The export is kept beside the compiled modules, under their hash, for the next kernel.
  E=$(tools/lk env printenv LAKE_CACHE_DIR)/export-$(find lean/.lake/{build/lib/lean/Sylvanite,standards/.lake/build/lib/lean} tools/kernels/.lake/build/bin/export tools/pins.toml -name '*.olean' -o -name export -o -name pins.toml |
    sort | xargs sha256sum | sha256sum | cut -c1-32).ndjson
  (flock 9; [ -e $E ] || { tools/lk env ../tools/jail -- ../tools/kernels/.lake/build/bin/export $mods > $E.new && mv "$E.new" "$E"; }) 9> $E.lock; ln -sf $E $K/all.ndjson
fi
[ $# != 0 ] || set -- pins con-leche lean paranoid lean4lean nanoda
part=${PART:-0/1}; P=$K/pieces; rm -rf "$P"; mkdir -p $P $K/log
h=$(sha256sum < $E | cut -c1-64); export E P K L4L=$(l4l)
export key=$({ echo $h ${PIECES:-64} ${L4L#* }; cat $L/../built/checkers tools/kernels.sh tools/kernels/{pieces.rs,lean4lean/lake-manifest.json}; } | sha256sum | cut -c1-32)
one() { local e=$E m=${PASSED:-/nonexistent}/$key-$1$2; [ -z "${2:-}" ] || e=$P/$2.ndjson
  [ ! -e $m ] || { echo "kernels: $1$2 passed in an earlier run"; return; }
  if [ $1 = pins ]; then tools/claims.py export $E; else tools/kernels.sh one $1 $e; fi > $K/log/$1$2.log 2>&1 ||
    { echo "$1 refuses${2:+ piece $2}: $(tail -3 $K/log/$1$2.log | cut -c1-400)"; return 1; }
  [ -z "${PASSED:-}" -o $1 = pins ] || { mkdir -p $PASSED; touch $m; }; }
export -f one
# The whole export is too large for nanoda's memory. It checks pieces, where the theorems of other pieces are axioms.
if [[ " $* " = *" nanoda "* ]]; then
  rustc --edition 2021 -O tools/kernels/pieces.rs -o $K/cut; $K/cut ${PIECES:-64} $P < $E || refuse "pieces"
  [ $(cat $P/*.ndjson | grep '^{"thm":' | grep -o '"name":[0-9]*' | sort -u | wc -l) = $(grep -c '^{"thm":' $E) ] || refuse "pieces"
fi
list() { local k e; for k; do
  if [ $k != nanoda ]; then [ ${part%/*} != 0 ] || echo $k
  else for e in $(ls $P | sed s/.ndjson//); do [ $((e % ${part#*/})) != ${part%/*} ] || echo $k $e; done; fi; done; }
# Checkers with many threads run in turn; large machines run them beside the others.
rc=0; list $(printf '%s\n' "$@" | grep -E '^(con-|pins)') | xargs -r -L1 bash -c 'one $0' & first=$!
[ $(free -g | awk '/Mem/ {print $7}') -gt 100 ] || while kill -0 $first 2> /dev/null; do sleep 1; done
list $(printf '%s\n' "$@" | grep -vE '^(con-|pins)') | xargs -r -L1 -P ${JOBS:-4} bash -c 'one $0 $1' || rc=1
wait $first && [ $rc = 0 ] || refuse "see target/kernels/log"; rm -r "$P"
echo "kernels: accepted by $* (part $part): export $h"
