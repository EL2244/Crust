#!/bin/bash
# bash faults.sh > faults.out : small slices of each code, then cheating provers, each with and without the check that stops it
cd "$(dirname "$0")" || exit 1; bash build.sh || exit 1
[ -x bin/link_test ] || { echo "bin/link_test missing: build failed" >&2; exit 1; }
r() { echo "# $*"; env "$@" 2>/dev/null | grep -v '^  \|^/tmp'; }
W="bin/link_test 11 2048 8 4 0 8 3 0 1 2000"
r BOX=1 $W
r BOX=1 bin/link_test 12 16384 4 4 0 16 4 4 4 3001
r BOX=1 bin/link_test 11 768 64 4 1 9 5 0 0 2000
r BOX=1 bin/link_test 12 3584 128 8 1 11 5 64 0 4096
bad() { env "$@" $W 2>/dev/null | sed -n 's/.*false constraints //p'; }
try() { echo "$4: $(bad FAULT=$1 LIE=$2) false constraints, and $(bad FAULT=$1 LIE=$2 DEL=$3) without check $3"; }
try 1 0 42 'a false hint'
try 8 0 41 'a hint from a broken chain of panels'
try 2 0 36 'a row other than the one coded'
try 3 0 40 'a false digit'
try 4 0 43 'the same, made up for in J'
try 7 0 45 'a false query past row R'
try 5 0 22 'a false export'
try 11 21 21 'a root that is not the root of the tree'
for c in 30 31 35 32 33 36 34 37 38 22 20; do try 9 $c $c "a false digit, made up for in a tree's value and carried to check $c"; done
n=0; for r in phi zeta xi theta 'the opening'; do n=$((n + 1))
  echo "no grinding at $r: $(bad LAZY=$n) false constraints, and $(bad LAZY=$n DEL=1) without check 1"; done
wallet() { n=$1; shift; echo "$n: $(env "$@" $W 2>/dev/null | grep -o 'false con.*\|wallet.*;' | xargs -d '\n')"; }
wallet 'hints of 32 bits' FAULT=10
wallet 'a false hint, made up for in H' FAULT=1 GIVEN=1
wallet 'a false query past row R, made up for in A' FAULT=7 GIVEN=1
wallet 'a false digit, made up for in the value of the public table' FAULT=9 LIE=35 GIVEN=1
W="bin/link_test 11 768 64 4 1 4 4 0 0 2000"
wallet 'a false digit, made up for in a form of the sparse code' FAULT=9 LIE=36 GIVEN=1
try 2 0 36 'a row other than the one coded, in the sparse code'
try 6 0 44 'a false digit, made up for in the values of w[lambda]'
W="bin/link_test 11 768 64 4 1 9 4 0 0 2000"
try 12 0 42 'a false hint of a last group of one panel'
try 13 0 40 'a false digit of the last panel'
