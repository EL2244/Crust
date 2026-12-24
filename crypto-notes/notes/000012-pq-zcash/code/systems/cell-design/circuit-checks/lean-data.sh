#!/bin/sh
# Exports again the circuits of the keyed-data mode on which the kernel runs the checkers, and compares them with the Lean data.
# A Lean program selects the rows to store (NAME.kept), and KeyedSame.lean tests them against the whole export.
. "$(dirname "$0")/common.sh"
keep=$(mktemp -d) || exit; data=$root/lean/systems/cell-design/keyed-data/BuiltCircuits/Data
lean() { (cd "$root/lean" && f=$1 && shift && python3 build.py --run systems/cell-design/keyed-data/$f.lean "$@"); }
export RUSTFLAGS="$RUSTFLAGS --cfg keyed" CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$root/code/shared/cell-prototype/target}/keyed"
exported cell-prototype exclusion-proofs; lean CheckRun/KeyedAround $d cell30 cell36 clearing
for c in Cell30 Cell36 Clearing; do
  f=$(echo $c | tr C c); python3 "$here/lean_data.py" Keyed$c $f.kept | cmp - $data/Keyed$c.lean
  cp $f.kept $keep/Keyed$c; cp $f $keep/Keyed$c.full; cp signature $keep/Keyed$c.check
done; done_with
lean BuiltCircuits/KeyedSame $keep
exported cell-prototype exclusion-proofs mutants
for m in cell30.member cell30.ap.final $(ls clearing.* | head -n 1); do # exports with one check deleted
  c=Keyed$(echo ${m%%.*} | sed 's/^c/C/'); cp $keep/$c.full $keep/whole; cp $m $keep/$c.full
  ! lean BuiltCircuits/KeyedSame $keep > $keep/out; echo "against $m: $(grep differs $keep/out)"; mv "$keep/whole" "$keep/$c.full"
done; done_with; rm -r "$keep"
