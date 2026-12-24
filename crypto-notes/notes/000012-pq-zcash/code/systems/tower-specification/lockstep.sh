#!/bin/bash
# lockstep.sh : the circuit of V with the virtual actions LOCK and STEP, its test in Lean, and proofs of three payments -> lockstep.out
# MATHLIB, LEAN_OUT, LEAN_FLAGS and SCRATCH are as for run.sh. proofs/shared.sh builds the programs.
# The shape has 180 pairs of seeds and agreement 1,883, the least that keep the three rounds at 132 bits for dimension 1,312.
set -eo pipefail; cd "$(dirname "$0")"; H=$PWD; S=$(mkdir -p "${SCRATCH:-data}/lockstep/plain" && cd "${SCRATCH:-data}/lockstep" && pwd)
W=$H/../../shared/wallet-proof/bin; SHAPE=1,25,10,1,180,1883,13,8,15,1,1,0,0,0; ulimit -s 1000000
ID=6e3db379c3639f7b7b8b0a3b173306afdcd67c14d6cef2f39a1d5f0ce02c973d
MATHLIB=${MATHLIB:-../../../lean}; LEAN_OUT=$(realpath -m "${LEAN_OUT:-${SCRATCH:-data}/lean}")
python3 ../proof-tower-machine-checks/build.py "$MATHLIB" "$LEAN_OUT" $LEAN_FLAGS lean/LockStep.lean > /dev/null
cd "$S"
cc -O2 -march=native -c "$H/circuits/witness.c" -o witness.o
c++ -std=c++17 -O2 -march=native "$H/circuits/compile.cpp" witness.o -o compile
cc -O2 -march=native "$H/circuits/fill.c" witness.o -o fill
{
  "$LEAN_OUT/bin/lockstep" text L.txt
  ./compile L.txt L blocks=2552 | sed -n 1p
  "$W/emit" L.circ $SHAPE L.prog L.exp | cut -d, -f1-2
  "$LEAN_OUT/bin/lockstep" check L.circ L.exp L.adv
  "$H/target/release/lockstep" .
  cp reads.rows reads.index plain; cp v.plain plain/v.vars
  "$H/circuits/history/bin/history4096" $ID inputs plain L.vars 3 child.vars
  ./fill L.wit L.tab v.vars child.vars
  "$W/prove" L.circ $SHAPE L.tab 3 L.rec > /dev/null
  "$W/check" L.prog L.rec
  for x in "4 16" "4 0" "3 16" "3 0"; do
    "$LEAN_OUT/bin/lockstep" outer $x O.txt
    calls=$(./compile O.txt O blocks=0 | sed -n 1p | cut -d, -f2)
    echo "without the history proof, C and age $x: $calls"
  done
} > "$H/lockstep.out"
