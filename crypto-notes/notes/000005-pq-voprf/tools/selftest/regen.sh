#!/bin/bash
# regen.sh: tools/Regen.lean refuses a trace, a simulator and terms with parameters that are written by hand. Needs a built tree.
set -euo pipefail; cd "$(dirname "$0")/../.."; w=$(mktemp -d); z=.lake/build/lib/lean/Sylvanite/Planted.olean; trap 'rm -rf "$w" "lean/$z"' EXIT
mkdir $w/Sylvanite
for s in tr sim given calling; do
  printf 'import Sylvanite.Gen.Keccak\ndef Sylvanite.Leak.Of.sylvanite_core.keccak.round.%s := 0\n' $s > $w/Sylvanite/Planted.lean
  tools/lk env lean -R $w $w/Sylvanite/Planted.lean -o $z
  ! tools/lk plain lean --run ../tools/Regen.lean Sylvanite.Planted > $w/log || { echo "regen: accepted: $s"; exit 1; }
  grep -q "not generated" $w/log; echo "$s" >> ${PLANTS:-/dev/null}
done
