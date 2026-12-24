#!/bin/bash
# other_fit.sh: folds, outside values and named responses in seven cases, optimised under the other fit of BF and HS (../prototype/commit_time.cpp), beside towers.txt
cd "$(dirname "$0")"; B=$(mktemp -d) || exit; trap 'rm -rf "$B"' EXIT
g++ -O2 -fopenmp -std=c++17 -o $B/optimiser optimiser.cpp || exit 1
grep -E '^(23 . 0.1|24 . 0.3|24 . 3|26.585 . 0.28|29.585 . 0.4|29.585 . 1.09|31.585 . 16) (base=1|jp=1|named=1 orc=1) deep=0 QN' jobs.txt | while read w l t o; do
  x=$($B/optimiser $w $l $t $o BF=0.085e-9 HS=24e-9 2>/dev/null | grep '^W' | cut -d: -f2 | cut -d, -f1)
  y=$(grep -F "W 2^$w $o T $t:" towers.txt | cut -d: -f2 | cut -d, -f1)
  echo "2^$w bits, $t s, ${o%% deep*}: other fit$x, default fit$y"
done
