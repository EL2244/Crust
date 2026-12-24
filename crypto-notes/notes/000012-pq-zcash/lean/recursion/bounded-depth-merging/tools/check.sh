#!/bin/sh
# check.sh DIR [BUILD]: exports the application constraints again and compares them with those in DIR, runs the checks on the files that
# the prototype's run.sh wrote there, and repeats the mechanical check with one row of one matrix emptied. BUILD is the prototype's folder.
D=$(cd "$1" && pwd); S=$(cd "$(dirname "$0")" && pwd); R=${2:-$S/../../../../code/recursion/bounded-depth-merging/build}
x() { f=$1; shift; python3 "$S/../../../build.py" --exe recursion/bounded-depth-merging/tools/$f.lean "$@" 2> /dev/null; }
T=$(mktemp -d) || exit; x ExportCapped $T > /dev/null; for f in $D/p.*; do cmp $f $T/$(basename $f) || exit 1; done; echo "the stored constraints are Lean's"
x CheckCapped $D parts; x CheckChain $D
for r in 1,3,6000 2,0,9000 3,3,40 4,8,3000 5,2,20000 6,3,22000 8,16,600; do
  (cd "$R" || exit; DROP=$r RUSTFLAGS="-C target-cpu=native" cargo run -q --release --bin circuit_files $T > /dev/null)
  echo "row emptied (id, matrix, row) $r: $(x CheckCapped $T parts | grep false | tr '\n' ';')"
done; rm -r "$T"
