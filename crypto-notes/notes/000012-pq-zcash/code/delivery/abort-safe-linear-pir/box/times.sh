#!/bin/bash
# times for one row of a 1,024 MiB table on one core, three runs of each shape of bytes.sh.  PIN='taskset -c 2' bash times.sh
cd "$(dirname "$0")/bin" || exit; ulimit -s 65536
grep -m1 'model name' /proc/cpuinfo
for run in 1 2 3; do
  echo "# run $run: no check"; $PIN ./code_rows 24000 22528 1 0 1 4 1 1,0,1
  echo "# run $run: code rows (Lemma 3)"; ST=1 $PIN ./code_rows 18848 28672 1 61440 1 4 1 1,5,2,92
  echo "# run $run: two levels (Lemma 3')"; KP=3 NC=15 $PIN ./two_level 24576 22016 86 1 5 1 67 1
  echo "# run $run: self-checking rows (Lemma 4)"; $PIN ./self_checking_rows 44800 12288 140 1 6 1 24 1
done
