#!/bin/bash
# run.sh DIR [shape..] : closes and checks the block in DIR under each shape (after build.sh main tests four-layer block).
# DIR holds the circuit files c.1 to c.19 and c.65, key, tag, list and input.0, input.1, .., as close-input writes them. A shape is a name in shapes.txt, or
# four-layer-NAME for one in four-layer/shapes.txt. Every input is closed once. CHECKS sets the number of timed checks, times are printed
# only if TIMES is set, and STEP the distance between flipped bytes. Unless STEP is 0, it also checks each layout against the
# circuit, and offers circuit files that must be refused.
D=$(realpath "$1"); shift; cd "$(dirname "$0")/.."; [ -x ../recursive-backend-block-proof/bin/master-table ] || { echo "run build.sh first" >&2; exit 1; }; [ -x bin/block ] || { echo "run build.sh first" >&2; exit 1; }; ulimit -s 65536; export OMP_STACKSIZE=64M; W=${WORK:-bin/run-block}; mkdir -p $W
show() { if [ -n "$TIMES" ]; then cat; else sed 's/, median.*//; s/; warm.*//'; fi; }
../recursive-backend-block-proof/bin/master-table write $D $W/tables > /dev/null
for n in ${@:-$(cut -d' ' -f1 shapes.txt) $(sed 's/^/four-layer-/; s/ .*//' four-layer/shapes.txt)}; do
  P=$W/$n.program
  if [ $n = ${n#four-layer-} ]; then
    s=$(grep "^$n " shapes.txt | cut -d' ' -f2); V=bin/verifier; X=; L=$P.tab
  else
    s=$(grep "^${n#four-layer-} " four-layer/shapes.txt | cut -d' ' -f2); V=bin/four-layer/verifier; X=-four-layer; L=$D/c.65
  fi
  SLOTS=1 XDUMP=$W/layout DEFS=$W/hints $V $D/c.65 $s /dev/null 0 8 $P > $W/$n.log
  read digest rest < <(bin/block$X pack $W/$n.files $P $W/tables $D/key $D/tag)
  echo "$n: $(grep '^slots' $W/$n.log); $rest"
  echo "  $(bin/block$X close $W/$n.files $digest $L 1 $(for i in $D/input.*; do echo $D/list $i $W/$n.string; done) | show)"
  echo "  $(OMP_NUM_THREADS=1 bin/block-check$X time $W/$n.files $digest ${CHECKS:-1} $D/list $W/$n.string | show)"
  [ "$STEP" != 0 ] || continue
  echo "  $(OMP_NUM_THREADS=1 bin/block-check$X flip $W/$n.files $digest $D/list $W/$n.string ${STEP:-61})"
  if [ -z "$X" ]; then
    echo "  layout check: $(python3 tools/layout_check.py $D/c.65 $W/layout $W/hints 65 3 0 | grep -o "'variable flags.*")"
  else
    echo "  layout check: $(python3 ../flat-wallet-proof/layout_check.py $D/c.65 $W/layout $W/hints 65,3 0 | grep -o 'FAULTS.*')"
    head -c $((1984 * 42 * 8)) $D/input.0 > $W/witness; bin/four-layer/prover $D/c.65 $s $W/witness 1 $W/proofs > /dev/null
    echo "  replay: $(python3 four-layer/replay.py $D/c.65 $W/layout $s $W/proofs $P)"
  fi
done
[ "$STEP" != 0 ] || exit 0
offer() { # NAME VERIFIER SUFFIX SHAPE
  TOY=1 $2 $D/c.65 $4 /dev/null 0 8 $W/offered > /dev/null; echo "  $1: $(bin/block-check$3 pack $W/offered.files $W/offered $W/tables $D/key $D/tag)"
}
echo "files that must be refused:"
a=$(head -1 shapes.txt | cut -d' ' -f2); b=$(head -1 four-layer/shapes.txt | cut -d' ' -f2)
offer "commit-first, one bit less ground" bin/verifier-hooks "" ${a/,17,65,/,16,65,}
offer "commit-first, rank 2" bin/verifier-hooks "" ${a%3}2
offer "four-layer, one bit less ground" bin/four-layer/verifier_test -four-layer ${b/,16,65,/,15,65,}
offer "four-layer, rank 2" bin/four-layer/verifier_test -four-layer ${b%3}2
