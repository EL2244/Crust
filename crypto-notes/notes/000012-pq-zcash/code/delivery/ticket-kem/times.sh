#!/bin/sh
# Builds the four timing programs at the three parameter sets, and prints the median of five runs of each (by its last time). Pin it to one idle core.
cd "$(dirname "$0")" && T=$(mktemp -d) && grep -m1 'model name' /proc/cpuinfo | sed 's/.*: //'
echo 'each line: the median of five runs (proof of work: three single runs)'
median() { for i in 1 2 3 4 5; do "$@" | head -1; done | awk '{ t = 0; for (i = 2; i <= NF; i++) if ($i ~ /^us/) t = $(i - 1); print t, $0 }' | sort -n | sed -n '3s/^[^ ]* //p'; }
for p in ticket scan hashes validate; do
  echo "$p.c"
  for s in "22 5 21" "23 6 22" "23 7 22"; do
    set -- $s
    gcc -O3 -march=native -fno-math-errno -fno-trapping-math -w -DM=$1 -DL=$2 -DLQ=$3 $p.c -o $T/$p -lm || exit 1; median $T/$p 1 300
  done
done
for i in 1 2 3; do $T/validate work | tail -1; done
echo "scan.c, 100 addresses"
for s in "22 5" "23 6" "23 7"; do
  set -- $s
  gcc -O3 -march=native -fno-math-errno -fno-trapping-math -w -DM=$1 -DL=$2 scan.c -o $T/scan -lm || exit 1; median $T/scan 100 5
done
rm -r "$T"
