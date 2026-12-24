#!/bin/bash
# times.sh : one-core times of a wallet's proofs for young and for ten-year-old notes, of the relay rule and of signing -> times.out
# IMAGE and CIRCUITS are as for run.sh. T is a prefix for timed commands, such as "taskset -c 2".
set -e; cd "$(dirname "$0")"; S=${SCRATCH:-data}; B=target/release; ulimit -s 65536; export OMP_NUM_THREADS=1
export IMAGE=${IMAGE:-$PWD/proofs/work/files} CIRCUITS=${CIRCUITS:-$PWD/proofs/work/circuits}
$B/payments "$S/young" payments=32 > /dev/null
$B/payments "$S/old" payments=8 epochs=1017 oldest=1 filler=300 > /dev/null
{
  lscpu | sed -n 's/^Model name: *//p'
  for x in young:32 old:8; do $T proofs/bin/pay4096 "$CIRCUITS" "$IMAGE" "$S/${x%:*}" 0 ${x#*:} "$S/${x%:*}/records"; done
  $T proofs/bin/relay "$IMAGE" "$S/young/records"
  $T $B/tests > /dev/null
} > times.out 2>&1
