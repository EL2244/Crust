#!/bin/bash
# run.sh STEP.. : the runs on blocks, with their files in work/. The step build comes first, and ranked before tests and times.
# build; ranked, image, tests, times, lean, programs print ranked/make.out, ranked/image.out, blocks-tests.out, blocks-times.out, lean-input.out and lean-programs.out.
# MATHLIB is a Lake project in which Mathlib is built (by default the folder lean/ of the notes).
set -e; H=$(realpath "$(dirname "$0")"); C=$(realpath $H/../..); W=$H/work; T=$C/systems/tower-specification/proofs/work
L=$(realpath $C/../lean); MATHLIB=${MATHLIB:-$L}; KEEP=${TMPDIR:-/tmp}; unit=short-proofs/recursive-backend-block-proof
gather() { rm -rf "$W/$1"; bash $C/shared/terminal-common/gather.sh $T/files $T/payments $T/blocks $W/$1; }
module() { OUT=$W/module bash $C/recursion/tower-recursive-module/run.sh $MATHLIB $W/module "$@"; }
# the cycle's folder: the eight circuits, and the lists that the module has sealed
cycle() { rm -rf "$W/cycle"; mkdir $W/cycle; ln -s $W/module/eight/{c.*,key,k} $W/module/chain-eight/{spec,tail,tag,0.list,0.assignment} "$@" $W/cycle; }
blocks() { bash $H/blocks.sh $W/"$@"; }
for step; do case $step in
  build) bash $C/systems/tower-specification/proofs/shared.sh > /dev/null
    bash $H/build.sh terminal terminal-hooks terminal-avx2 terminal-avx2-gfni compile-batch compile-batch-hooks compile-top compile-top-hooks compile-ranked \
      compile-ranked-hooks compile-seal compile-seal-hooks check-program check-seal-import check-seal-key
    mkdir -p $W/module $KEEP/lean-module $KEEP/lean-terminal; ln -sfn $KEEP/lean-module $W/module/lean; ln -sfn $KEEP/lean-terminal $W/lean
    module build circuits chain
    python3 $C/systems/proof-tower-machine-checks/build.py $MATHLIB $W/lean $LEAN_FLAGS --unit $unit $L/$unit/Verifier/Tests/{ToyProgramRun,CheckRun}.lean $L/$unit/NodePrograms/Tests/CompiledPrograms.lean;;
  ranked) gather tower; echo "== twelve cores"; OMP_NUM_THREADS=12 bash $H/ranked/make.sh $W/tower 3
    echo "== one core"; OMP_NUM_THREADS=1 bash $H/ranked/make.sh $W/tower 3 | grep 'bytes\|hashing';;
  image) python3 $C/systems/proof-tower-machine-checks/build.py $MATHLIB $KEEP/lean-tower $LEAN_FLAGS $H/ranked/lean/Ranked.lean > /dev/null
    bash $H/ranked/image.sh $T/files $KEEP/lean-tower/bin/ranked $W/image;;
  tests) RECORDS=$T/records blocks tower compare cheats controls children inner-cheats inner-controls merged-cheats merged-controls
    cycle; blocks cycle cycle-cheats cycle-controls;;
  times) export OMP_NUM_THREADS=12; blocks tower top; OMP_NUM_THREADS=1 blocks tower top | sed '1s/$/, one core/'
    blocks tower fast middle slow first-slots slow-top inner-top merged avx2
    module block; cycle $W/module/block/4095.{list,assignment}; blocks cycle cycle cycle-avx2;;
  lean) ulimit -s 1000000
    for v in 24:two 12:three; do echo "== ToyProgramRun.lean ${v%:*} < vectors/${v#*:}-layers.hex"
      $W/lean/bin/toyprogramrun ${v%:*} < $L/$unit/Verifier/Tests/vectors/${v#*:}-layers.hex; done
    gather one; blocks one one-format > /dev/null
    echo "== CheckRun.lean 12, on the tower's fast terminal for 512 payments (one format, one batch)"
    (cd "$W/one"; bash $H/lean-input.sh pack one-format.img list-512.0 table proof.0) | $W/lean/bin/checkrun 12;;
  programs) ulimit -s 1000000; P=$W/programs; mkdir -p $P; run() { local a=$1; shift; for f; do od -An -v -tx1 $f | tr -d ' \n'; echo; done | $W/lean/bin/compiledprograms $a; }
    for r in 512 12288; do echo "== the tower's program for $r payments"
      (cd "$T/files"; $H/bin/compile-batch batch.kf $P/tower-$r 13 tag.bin 16 s $((r / 128)) 14214 > /dev/null); run "lift 1024" $P/tower-$r; done
    seal() { echo "== $1"; $H/bin/compile-seal $2 $P/seal $4 $(od -An -tx1 -v $2/key | tr -d ' \n') $3 > /dev/null
      run seal $P/seal $P/seal.cert $2/c.${3%% *}; }
    seal "the cycle's program" $W/module/eight "17 3 3 18" $W/module/chain-eight/tag
    sh $C/shared/recursive-proof/circuits.sh seeded $P/recursive > /dev/null
    seal "the recursive design's program" $P/recursive "65 3 0 18 54 1 555454444455" $T/files/tag.bin;; # the checkers do not read the tag block
esac; done
