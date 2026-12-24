#!/bin/bash
# printed.sh: runs the two programs that print files for the tests of the code, and compares their text with these files:
# Lines.lean with code/moulin/lines/vectors/lean.txt (about three core-hours, on up to six threads), and GraupelTrace.lean
# with circuit.txt and last-stage.txt in code/graupel/fhe/vectors. It also looks for the eight digests of Graupel/Trace/Statement
# in the two tests that hold them. The script prints pass and exits with 0 if all agree.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
lake build +MoulinTracked.Statement.Lines +Graupel.Trace.Printer.Block +Graupel.Trace.Printer.Last > "$work/build.log" 2>&1 ||
  { tail "$work/build.log"; echo fail; exit 1; }
bad=0
lake env lean --run run/GraupelTrace.lean || bad=1
lake env lean --run run/Lines.lean > "$work/lean.txt" && cmp "$work/lean.txt" ../code/moulin/lines/vectors/lean.txt || bad=1
cat ../code/graupel/fhe/src/{circuit,evaluator}/listed.rs | tr -d _ > "$work/tests"
grep -ohE ' [0-9]{30,}' Graupel/Trace/Statement/{Block,Last}.lean > "$work/digests"
found=$(grep -owFf <(tr -d ' ' < "$work/digests") "$work/tests" | sort -u | wc -l)
echo "digests: $found of $(wc -l < "$work/digests") stand in the tests"
[ "$found" = 8 ] && [ "$(wc -l < "$work/digests")" = 8 ] || bad=1
if [ "$bad" = 0 ]; then echo pass; else echo fail; exit 1; fi
