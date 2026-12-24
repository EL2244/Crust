#!/bin/sh
# Exports again the circuits on which the kernel runs the checkers, and compares them with the Lean data. It does the same for an assignment that meets P.
# P is stored whole. For the other circuits, Lean programs select the rows to store (NAME.kept), and Same.lean tests them against the whole export.
. "$(dirname "$0")/../../cell-design/circuit-checks/common.sh"
keep=$(mktemp -d) || exit; data=$root/lean/systems/sealed-cell-design/BuiltCircuits/Data
lean() { (cd "$root/lean" && f=$1 && shift && python3 build.py --run systems/$f.lean "$@"); }
# kept FILE NAME: keeps the selected rows, the export and its signature check
kept() { cp $1.kept $keep/$2.kept; cp $1 $keep/$2.full; cp signature $keep/$2.check; }
exported cell-prototype exclusion-proofs; lean cell-design/CheckRun/AroundCells $d cell48 cell57 clearing
for c in Signature Cell48 Cell57 Clearing; do kept $(echo $c | tr SC sc) $c; done; done_with
# the sealed-cell prototype has the same rows for the signature's hash calls
authority() { lean sealed-cell-design/BuiltCircuits/Around $d/signature $(printf "$d/%s " "$@"); for c; do kept $c $c; done; lean cell-design/CheckRun/AroundCells $d; cmp signature.kept $keep/Signature.kept; }
for c in Sealed15 Sealed24 Standard15 Standard24; do
  exported sealed-cells sc-check $(echo $c | tr S s); cp P $keep/$c
  [ $c != Sealed15 ] || authority Au0
  done_with
done
exported sealed-cells sc-check flat; authority A4 A8 A16; done_with
for c in $(ls $data | sed 's/.lean//'); do
  f=$keep/$c; [ -f $f ] || f=$f.kept
  python3 "$root/code/systems/cell-design/circuit-checks/lean_data.py" $c $f $([ $c != Signature ] || echo signature) | cmp - $data/$c.lean
  [ -f $keep/$c ] || mv "$f" "$keep/$c"
done
(cd "$root/code/shared/sealed-cells" && cargo run -q --release -p sc-check --bin assign $keep/assignment)
python3 "$here/lean_assignment.py" $keep/assignment 32 | cmp - $data/../Assignment/Data.lean; echo "Assignment: same"
lean sealed-cell-design/BuiltCircuits/Same $keep
echo "with one byte of Sealed15 changed, and the export of Cell57 for that of Cell48:"
printf '\001' | dd of=$keep/Sealed15 bs=1 seek=100001 conv=notrunc status=none; cp $keep/Cell57.full $keep/Cell48.full; rm "$keep"/A*.full
! lean sealed-cell-design/BuiltCircuits/Same $keep > $keep/out; grep differs $keep/out; rm -r "$keep"
