#!/bin/bash
# history_times.sh : time and peak memory of the history proof on one core, by the number of reads.
# It needs the programs of ../../sets/pruned-epoch-nonspend, built by build.sh there, and GNU time.
set -eo pipefail
cd "$(dirname "$0")/../../sets/pruned-epoch-nonspend"; ulimit -s 65536; export OMP_NUM_THREADS=1
[ -x bin/child-fast-16384 ] || { echo "run build.sh first" >&2; exit 1; }
SHAPE="4 12 0,56,16,19;4,36,16,16;4,25,16,17:8,8 4"
for runs in "0" "103 103" "1027 1027" "4108 4108" "4095 4095 4095 4095"; do
  /usr/bin/time -f "%M" bin/child-fast-16384 $SHAPE t 7 $runs 2>&1 | tr '\n' ' ' |
    sed -E 's/.* rows ([0-9]+):.* min ([0-9.]+) med ([0-9.]+) .* pf ([0-9]+) B.* bad ([0-9]+) .* ms ([0-9]+)[0-9]{3} $/reads \1: least \2 ms, median \3 ms, proof \4 bytes, refused \5, memory \6 MB\n/'
done
