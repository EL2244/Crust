#!/bin/sh
# usage: sh run.sh [JOBS]   writes out/; needs g++ with GMP
. "$(dirname "$0")/../../keep.sh"
g++ -O2 -o $B/rules ../../programs/divstep_rules.cpp; g++ -O2 -o $B/exact exact.cpp -lgmpxx -lgmp; g++ -O2 -o $B/tail tail.cpp -lgmpxx -lgmp
{ for b in 64 384 521; do echo named rules named $b; done
  for b in 32 64 128 384 521; do echo exact exact --+ 011 2^$b 2^$b; done
  for b in 128 384 521; do echo exact exact auto 2021998 2^$b 2^$b; done
  for q in 1 2 3 4; do echo frac rules frac 32 $q; done
  for p in 1 2 3 4 5 6 7 8 9 10; do echo signs rules signs 32 $p; done
  for a in "3 3" "4 2" "5 2" "6 2" "7 2" "8 1" "9 1" "10 1"; do echo period rules period 32 $a; done
  for a in "3 0 3 88" "4 0 2 88" "5 0 1 88" "6 0 1 88" "5 1 1 92" "6 1 1 92" "8 1 1 90" "10 1 1 89"; do echo flip rules flip 32 $a; done
  for r in '--+ 011' '-+--+-+- 11111111' '-+---+-+++ 1111111111 +++-----++' '-----+ 010101 ++++-+'; do for b in 384 521; do echo public rules public $b $r; done; done
  for b in 384 521; do for r in '0 1' '-1 1' '-0.5 0.5'; do echo start rules start $b $r; done; done
  for s in 1 2 3 4 5 6 7 8; do echo tail tail 816 2000000 $s; done
  echo auto rules auto 16; for b in 384 521; do echo auto rules one $b 2021998; done; } | nl -n rz -w 2 -s ' ' > $B/jobs
xargs -P ${1:-1} -L 1 sh -c 'n=$0; o=$1; p=$2; shift 2; { echo "\$ $p $*"; '$B'/$p "$@"; } > '$B'/$o.$n' < $B/jobs
for o in named exact frac signs period flip public start tail auto; do keep $o.txt cat $B/$o.*; done
for p in facts listings sizes; do keep $p.txt python3 $p.py; done
