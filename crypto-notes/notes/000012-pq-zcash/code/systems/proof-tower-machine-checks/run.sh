#!/bin/bash
# run.sh MATHLIB WORK [STEP ..] : builds everything in WORK, and writes the .out files of this folder. LEAN_FLAGS goes to build.sh.
set -e; H=$(cd "$(dirname "$0")"; pwd); T=$H/../tower-specification; M=$(realpath $1); mkdir -p $2; cd "$2"; shift 2
J=${JOBS:-$(nproc)}; B=lean/bin; ulimit -s 4000000
for step in ${@:-build image test rounds shapes layout proofs compare resident mutants hollow}; do case $step in
  build) bash $H/build.sh $M lean $LEAN_FLAGS; bash $H/image/tools.sh; bash $T/proofs/build.sh; sh $T/circuits/make.sh circuits;;
  image) python3 $H/image/compile.py $H/image/main.txt circuits files > $H/image/main.out
    python3 $H/image/compile.py $H/image/main.txt circuits again > /dev/null; cmp files/image again/image;;
  test) $B/test files/image files $(cat files/digest) > $H/test.out;;
  rounds) $B/rounds files/image | python3 $H/rounds.py > $H/rounds.out;;
  shapes) $B/shapes files/image | cmp - $H/../../../lean/systems/proof-tower-machine-checks/TowerChecks/LevelTable.lean;;
  layout) python3 $H/layout-facts/layout_facts.py files/image > $H/layout-facts/layout_facts.out;;
  proofs) $T/target/release/payments payments; bash $T/proofs/wallets.sh circuits files payments 6144 records $J
    python3 $T/proofs/blocks.py files payments records blocks;;
  compare) python3 $H/compare.py $B/verify files records blocks compare $(( (J + 1) / 2 )) > $H/compare.out;;
  resident) taskset -c 0 python3 $H/resident.py $B/verify files records compare > $H/resident.out;;
  mutants) python3 $H/mutants.py $B/test circuits mutants $(( (J + 1) / 2 )) > $H/mutants.out;;
  hollow) python3 $H/hollow.py $B circuits payments records hollow > $H/hollow.out;;
esac; done
