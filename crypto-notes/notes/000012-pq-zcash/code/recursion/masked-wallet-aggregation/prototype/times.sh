#!/bin/sh
# times.sh IMAGE RECORDS TABLE WORK [groups ...] : sizes, times and memory. ONE and EIGHT are prefixes that pin a command to one and to eight cores.
# Each line of the prover is one run in the same process, so the first run also pays for fresh memory.
here=$(cd "$(dirname "$0")" && pwd); image=$1; records=$2; table=$3; work=$4; shift 4
for g in ${@:-1 16 32 64 75 128 910 4096 6144 8192}; do
  d=$work/t$g; runs=$((g > 128 ? 4 : 12)); mkdir -p $d; python3 $here/../circuit/pack.py $image $records $d $g $table
  echo "== $g groups; admission:" $(OMP_NUM_THREADS=8 $EIGHT $work/seal admit $image $d/list $d/records $d/witness); rm "$d/records"
  echo "one core";    OMP_NUM_THREADS=1 $ONE $work/seal prove $image $d/list $d/witness $d/seal $runs
  echo "eight cores"; OMP_NUM_THREADS=8 $EIGHT $work/seal prove $image $d/list $d/witness $d/seal $runs | cut -d'|' -f1
  OMP_NUM_THREADS=1 $ONE $work/seal verify $image $d/list $d/seal 51; rm "$d/witness"
done
