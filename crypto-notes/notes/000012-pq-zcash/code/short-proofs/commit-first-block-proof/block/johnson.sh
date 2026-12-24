#!/bin/bash
# johnson.sh DIR : proves the block circuit of the 104 kB variant under the shapes of shapes-104.txt, checks the wire, and
# prints the length with the accumulator (after build.sh main tests). The accumulator is not decided here, since the
# master table of block/ has the 81 kB variant's dimensions.
D=$(realpath "$1"); cd "$(dirname "$0")/.."; ulimit -s 65536; export OMP_STACKSIZE=64M; W=bin/run-johnson; mkdir -p $W
[ -x bin/verifier ] && [ -x bin/check ] && [ -x bin/prover-hooks ] && [ -f $D/c.65 ] && [ -f $D/input.0 ] || { echo "run build.sh first" >&2; exit 1; }
read blocks words < <(od -An -tu8 -j16 -N16 $D/c.65)
witness=$((8 * blocks * words)); acc=$(($(stat -c %s $D/input.0) - witness - 64)); head -c $witness $D/input.0 > $W/witness
while read name shape rows; do
  SLOTS=1 bin/verifier $D/c.65 $shape /dev/null 0 8 $W/program > $W/log; pin=$(bin/check $W/program - | cut -d' ' -f2)
  bin/prover-hooks $D/c.65 $shape $W/witness 1 $W/proofs > /dev/null; bin/check $W/program $pin w $W/proofs 0 $W/wire
  echo "$name: $(grep '^slots' $W/log); accumulator $acc B, string $(($(stat -c %s $W/wire) - 32 + acc)) B," \
    "$(bin/check $W/program $pin c $W/wire | head -1 | cut -d' ' -f1)"
done < shapes-104.txt
