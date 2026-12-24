#!/bin/sh
# usage: sh run.sh [SECONDS [JOBS]]   writes out/; needs g++; the stored output is of 3600 s a problem
. "$(dirname "$0")/../../keep.sh"
S=${1:-3600}
g++ -O3 -march=native -std=c++17 -o $B/walk walk.cpp; python3 problems.py $B/p > /dev/null
short() { grep -E '^start|^BEST|END' | sed "s#$B/##; s/.* END/END/"; }
# A control has to reach the known count.
reach() { grep -q "^BEST n $2 " $B/$1.txt || { echo "$1 does not reach $2" >&2; exit 1; }; }
controls() {
    for p in control_doubling control_addition; do echo "\$ walk $p, 5 s, no slack"
      $B/walk $B/p/$p 1 5 30 60 walk 0 0 40 1 0 100 100 0 0 20 > $B/$p.txt 2>&1; reach $p 6; sed "s#$B/##" $B/$p.txt; done
    for c in two_doublings,12 full_addition,13 doubling_addition,18; do p=control_${c%,*}; echo "\$ walk $p, 120 s, slack 100"
      $B/walk $B/p/$p 1 120 30 60 walk 0 0 40 1 0 100 100 0 100 20 > $B/$p.txt 2>&1; reach $p ${c#*,}; short < $B/$p.txt; done
}
vary controls.txt controls
P="doubling two_doublings addition doubling_addition one_denominator chain_step add_twice both_projective"
echo $P | tr ' ' '\n' | xargs -P ${2:-1} -I{} sh -c "$B/walk $B/p/{} 1 $S 30 60 walk 0 0 40 1 0 100 100 0 100 20 > $B/{}.txt 2>&1"
walks() { for p in $P; do echo "\$ walk $p, $S s, slack 100"; short < $B/$p.txt; done; }
vary walks.txt walks
