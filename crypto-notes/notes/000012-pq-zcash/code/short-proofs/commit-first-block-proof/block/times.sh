#!/bin/bash
# times.sh DIR : the times in times.out (after forge.sh). It needs eight free cores, and pins all but the last part to the first
# core that it may use. A close takes the time to rerandomize, and then either the seal, or the block circuit's table and
# another proof. All provers check their own proofs. The searches for
# positions take a random time, so the medians of the slower shapes move by a tenth or more from one series to the next.
set -eo pipefail; D=$(realpath -e "$1"); cd "$(dirname "$0")/.."; C=block/close-input/target/release/close-input; export TIMES=1 CHECKS=41 STEP=0
[ -x "$C" ] || { echo "run forge.sh first" >&2; exit 1; }
core=$(taskset -cp $$ | sed 's/.*: //; s/[-,].*//'); one() { OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1 taskset -c $core "$@"; }
echo "$(sed -n 's/^model name.*: //p' /proc/cpuinfo | head -1); one core; medians"
one $C inputs "$D" 63
one $C seals "$D" 21 block/seal_shapes.out
one bash block/run.sh "$D"
echo "a list of 4,095 payments"
one $C large bin/struck 4095 15
one bash block/run.sh bin/struck fast middle
echo "eight cores"
OMP_NUM_THREADS=8 bash block/run.sh "$D" | sed -n 's/: slots.*/:/p; s/^ *closed/ closed/p' | paste -d '' - -
