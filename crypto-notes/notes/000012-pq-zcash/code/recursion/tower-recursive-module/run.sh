#!/bin/bash
# run.sh MATHLIB WORK [STEP ..] : builds everything in WORK, and writes the .out files of this folder (or of the folder OUT).
# MATHLIB is a Lake project in which Mathlib is built. LEAN_FLAGS=--skip-proofs compiles the Lean modules without checking their proofs.
set -e; H=$(cd "$(dirname "$0")"; pwd); M=$(realpath "$1"); mkdir -p "$2"; W=$(realpath "$2"); shift 2
O=${OUT:-$H}; L=$W/lean/bin; B=$W/target/release; J=${JOBS:-$(nproc)}; ulimit -s 1000000
both() { for r in five eight; do echo "$r circuits"; "$@" $r; done; }
lay() { mkdir -p $W/$1; $L/export $1 $W/$1; $B/lay $1 $W/$1; }
check() { $L/check $1 $W/$1; }
chain() { mkdir -p $W/chain-$1; $B/chain $1 $W/$1 $W/chain-$1; }
node() { $L/node $1 $W/$1 $W/chain-$1; }
for step in ${@:-build circuits check controls steps chain node faults times block}; do case $step in
  build) python3 $H/../../systems/proof-tower-machine-checks/build.py $M $W/lean $LEAN_FLAGS --unit systems/recursive-machine-checks $H/lean/{Export,Check,Node,Sound}.lean
    (cd "$H"; CARGO_TARGET_DIR=$W/target cargo build --release -q);;
  circuits) both lay > $O/circuits.out;;
  check) both check > $O/check.out;;
  controls) mkdir -p $W/control; cp $W/eight/p.* $W/control
    for kind in products linear sums; do for f in 0.1 0.5 0.9; do
      $B/lay eight $W/control $kind $f > /dev/null; echo "$kind, $f:" $($L/check eight $W/control)
    done; done > $O/controls.out;;
  steps) $B/steps $W/eight > $O/steps.out;;
  chain) both chain > $O/chain.out;;
  node) both node > $O/node.out;;
  faults) $B/faults $W/eight > $O/faults.out;;
  times) $B/times $W/eight > $O/times.out;;
  block) mkdir -p $W/block; $B/block $W/eight $W/block 4095 $J > $O/block.out;;
esac; done
