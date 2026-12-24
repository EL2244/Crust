#!/bin/bash
# lean_agreement.sh [DIR] : compares the Lean verifier with the C++ one (after build.sh main tests four-layer; needs lean and leanc).
# On a small circuit and shape it takes honest proofs, the cheating provers' proofs, and flipped bits in wires and records.
# With a directory of circuit files and inputs, it also runs the Lean layout checker on the block circuit, and takes
# honest and altered proofs of each certified shape. It also tests the prover's table against the relation of the theorems.
# It runs the checker for the four-layer proof on that proof's layouts. Last, it runs Lean's census of counters on the sixteen circuits.
[ -z "$1" ] || D=$(realpath "$1"); cd "$(dirname "$0")/.."; ulimit -s 1000000; export OMP_STACKSIZE=64M
[ -x bin/verifier-hooks ] || { echo "run build.sh first" >&2; exit 1; }
python3 tests/lean/build.py bin/lean || exit 1; [ -x bin/lean/agreement ] || exit 1; W=bin/run-lean; mkdir -p $W; n=2
# The codes after a cheat are Lean's verdicts on its records: 1 grinding, 2 a sent state or a position, 3 a path, and from 4 on
# the first algebraic test that fails (with three trees: 6 the claim on h, 7 the unit test, 8 the helper rounds, 9 and 10 the second table).
# compare NAME SHAPE CIRCUIT PROOFS FLIPS : both verifiers on every record and wire of PROOFS, and on FLIPS altered copies
compare() { python3 tests/lean/compare.py "$@" $W; }
setup() { # SHAPE CIRCUIT
  XDUMP=$W/layout DEFS=$W/hints bin/verifier-hooks $2 $1 /dev/null 0 8 $W/program > /dev/null
  bin/check-hooks $W/program - | cut -d' ' -f2 > $W/pin
}
export TOY=1
python3 ../../shared/flat-proof/sample_circuit.py 30 65 3 $n $W/copies $W/w; python3 tests/lean/flatten.py $W/copies $W/c
for S in 6,6,3012,15,256,1500,4,65,5,7,1,0,0,0,4,4,3,4,1924,14,8,8,175,4,1,4:1,1,0,0,3 \
         6,6,3012,15,256,1500,4,65,5,7,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,4:1,1,0,0,3; do
  echo "shape $S"; setup $S $W/c; bin/lean/agreement layout $S $W/c $W/layout $W/hints
  for e in RV=77 RV=223 CX=20,44,40 CX=21,45,33 GX=8 GX=24; do # faults planted in the loader, as in run.sh
    env $e XDUMP=$W/mutant DEFS=$W/mutant-hints bin/verifier-hooks $W/c $S /dev/null 0 8 > /dev/null
    echo "  loader mutant $e: $(bin/lean/agreement layout $S $W/c $W/mutant $W/mutant-hints)"
  done
  CELLS=$W/cells bin/prover-hooks $W/c $S $W/w 1 $W/proofs > /dev/null; bin/lean/agreement relation $S $W/layout $W/cells $W/w
  bin/prover-hooks $W/c $S $W/w $n $W/proofs > /dev/null; compare honest $S $W/c $W/proofs 150
  for c in 1:0 2:0 3:0 4:0 4:1 4:9 5:0 5:1 5:9 5:7 5:17 6:0 7:0 8:0 9:0 10:0 11:0 12:0 13:0 14:0 15:0 16:0 17:0; do # as in run.sh
    [[ $S = *,0,0,4:* && " 4:9 5:9 5:7 5:17 7:0 8:0 9:0 10:0 14:0 15:0 " = *" $c "* ]] && continue # these act on the second table
    CHEAT=${c%:*} X=${c#*:} bin/prover-hooks $W/c $S $W/w $n $W/cheat > /dev/null && compare "cheat $c" $S $W/c $W/cheat 0
  done
done
four() { # SHAPE CIRCUIT [FAULT]; alter_layout.py reads the kind of layout from the file's name
  XDUMP=$W/dials DEFS=$W/dials-hints bin/four-layer/verifier_test $2 $1 /dev/null 0 8 > /dev/null
  [ -z "$3" ] || (cd "$W" || exit; python3 ../../../flat-wallet-proof/alter_layout.py dials $3 dials)
  bin/lean/agreement four-layer $1 $2 $W/dials $W/dials-hints
}
S=4,6,2883,15,60,700,10,65,4,7,1,0,0,0,7:1,1,0,9,3; echo "four-layer shape $S: $(four $S $W/c)"
echo "  rank 2: $(four ${S%3}2 $W/c)"
[ -n "$D" ] || exit; unset TOY
on_block() { # NAME SHAPE, in a folder of its own
  local W=$W/$1 S=$2; mkdir -p $W; head -c $((1984 * 42 * 8)) $D/input.0 > $W/w
  echo "$1, on the block circuit"; setup $S $D/c.65; bin/lean/agreement layout $S $D/c.65 $W/layout $W/hints
  CELLS=$W/cells bin/prover-hooks $D/c.65 $S $W/w 1 $W/proofs > /dev/null; bin/lean/agreement relation $S $W/layout $W/cells $W/w
  compare honest $S $D/c.65 $W/proofs 20
}
while read name S rows; do on_block $name $S > $W/$name.log < /dev/null & done < shapes.txt
wait; for name in $(cut -d' ' -f1 shapes.txt); do cat $W/$name.log; done
while read name S rows; do echo "four-layer $name, on the block circuit: $(four $S $D/c.65)"; done < four-layer/shapes.txt
S=$(tail -1 four-layer/shapes.txt | cut -d' ' -f2)
for e in glue-term word-slot constant gate-input; do echo "  altered layout, $e: $(four $S $D/c.65 $e)"; done
for id in 1 2 3 4 5 6 7 8 9 10 11 16 17 18 19 65; do
  python3 tools/counter_census.py -c $D/c.$id > $W/certificate; echo "census of circuit $id: $(bin/lean/agreement census $D/c.$id $W/certificate)"
done
for m in prefix free; do
  python3 tests/counter_mutant.py $m $D/c.65 $W/mutant; python3 tools/counter_census.py -c $W/mutant > $W/certificate
  echo "census of mutant $m: $(bin/lean/agreement census $W/mutant $W/certificate)"
done
