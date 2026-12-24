#!/bin/sh
# times of the loop on a window at ten payments a second, on one core, median of three runs: sh time.sh > time.out
cd "$(dirname "$0")" || exit 1; mkdir -p bin
grep -m1 'model name' /proc/cpuinfo | sed 's/.*: //'
for f in "-march=native" "-maes -mpclmul -msse4.2 -mavx2"; do
  gcc -O3 $f trial.c -o bin/trial || exit 1
  t=$(for i in 1 2 3; do bin/trial 384000 4096 2>&1 > /dev/null || exit 1; done) || exit 1
  echo "$t" | sort -n |
    awk -v f="$f" 'NR == 2 { printf "gcc -O3 %s: %s, %.1f s for the 2.25 windows of a day\n", f, $0, 2.25 * $1 }'
done
