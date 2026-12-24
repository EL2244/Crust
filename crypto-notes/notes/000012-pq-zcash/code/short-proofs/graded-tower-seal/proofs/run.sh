#!/bin/bash
# run.sh MATHLIB WORK [STEP ..] : builds everything in WORK, and writes the .out files of this folder
set -e; H=$(cd "$(dirname "$0")"; pwd); C=$H/../../..; M=$C/systems/proof-tower-machine-checks; T=$C/systems/tower-specification
TOP=$C/short-proofs/short-tower-block; ML=$(realpath $1); mkdir -p $2; cd "$2"; shift 2; J=${JOBS:-$(nproc)}; ulimit -s 4000000
SIZES="1 16 32 64 75 128 512 910 1536 3072 4096 6144 8192 12288 24576 49152"
cpu() { lscpu | sed -n 's/^Model name: *//p'; }
pay() { OMP_NUM_THREADS=1 $PIN $T/proofs/bin/$1 $2 $3 $4 0 $5 part 2>&1 | sed 's/^start [^;]*; //'; }
for step in ${@:-lean files levels sizes test faults proofs cheats quorums wallet costs}; do case $step in
  lean) python3 $M/build.py $ML lean $LEAN_FLAGS --unit shared/recursive-ledger $H/lean/Graded.lean $M/Verify.lean;;
  files) bash $H/files.sh . 2> /dev/null | grep -v '^  ' > $H/files.out; bash $TOP/build.sh tests;;
  levels) python3 $H/top_levels.py $M/image/main.txt 15 28 > levels.tsv; grep '^level' $H/graded.txt | cmp - levels.tsv
    python3 $C/short-proofs/folded-tower-openings/level_bits.py levels.tsv | sed -n 's/ | a .*//p; /^levels/p' > $H/levels.out;;
  sizes) python3 $C/recursion/graded-proof-towers-proofs/program_sizes.py tower > $H/sizes.out;;
  test) [ -x lean/bin/graded ] || { echo "run the lean step first" >&2; exit 1; }; lean/bin/graded tower/image tower $(cat tower/digest) | sed 's/, digest.*//' > $H/test.out;;
  faults) python3 $H/faults.py lean/bin/graded graded faults $(( (J + 3) / 4 )) > $H/faults.out;;
  proofs) bash $H/proofs.sh . > $H/proofs.out;;
  cheats) [ -x lean/bin/verify ] || { echo "run the lean step first" >&2; exit 1; }; for n in 16 910; do
      python3 $H/bounds.py blocks.tower/statement.$n pay.tower/index marked.$n
      for t in cheats bounds; do
        mkdir -p $t.$n; echo "== $t, $n groups"; $TOP/bin/tests $t tower/image marked.$n $t.$n blocks.tower/batch.0
        lean/bin/verify tower/image < $t.$n/queue 2> /dev/null | cmp - $t.$n/verdicts && echo "Lean gives the same $(wc -l < $t.$n/queue) verdicts"
      done
    done > $H/cheats.out;;
  quorums) [ -x $T/proofs/bin/pay16384 ] || { echo "build $T/proofs/bin/pay16384 first" >&2; exit 1; }; { for w in 1 2; do $T/target/graded/release/payments wide.$w payments=14 wide=$w > /dev/null; done
      echo "3 to 16 signers out of 16, two to a group:"; pay pay16384 graded tower wide.1 70 | grep ^payments
      echo "the same two signers in every group; groups 0 to 2 of the first payment:"
      for g in 0 1 2; do $T/proofs/bin/pay16384 graded tower wide.2 $g 1 part 2> /dev/null || true; done; } > $H/quorums.out;;
  wallet) for b in pay4096 pay16384; do [ -x $T/proofs/bin/$b ] || { echo "build $T/proofs/bin/$b first" >&2; exit 1; }; done; P=$T/target/graded/release/payments; $T/target/release/payments young.short payments=32 > /dev/null
    $P young payments=32 > /dev/null; $P young.seal payments=32 branch=2 > /dev/null; $P old payments=8 epochs=1017 oldest=1 filler=300 > /dev/null
    { cpu; for x in "pay4096 circuits short young.short 32" "pay16384 graded tower young 32" "pay16384 seal seal young.seal 32" "pay16384 graded tower old 8"; do
        echo "== $x"; pay $x; set -- $x
        [ $3 = seal -o $4 = old ] || (cd "$3"; OMP_NUM_THREADS=1 $PIN $C/shared/wallet-proof/batch/bin/prove batch.kf ../part 2>&1)
      done; } > $H/wallet.out;;
  costs) { cpu; $PIN python3 $H/costs.py . tower 1 $SIZES; $PIN python3 $H/costs.py . short 1 1 75 910 6144; } > $H/costs1.out
    { cpu; $PIN python3 $H/costs.py . tower 8 16 32 64 128 910 4096; } > $H/costs8.out;;
esac; done
