#!/bin/sh
# usage: sh run.sh [JOBS]   writes out/ once every step has succeeded; needs g++ and Python 3; hours of processor time
set -e; export LC_ALL=C
cd "$(dirname "$0")"; J=${1:-1}; B=$(mktemp -d); trap 'rm -rf "$B"' EXIT; O=$B/out; mkdir -p $O out
g++ -O2 -o $B/states states.cpp; g++ -O2 -o $B/graph_degree graph_degree.cpp; g++ -O3 -march=native -w -o $B/descent descent.cpp
$B/states 0 1 2 > $O/states.txt 2> /dev/null
$B/graph_degree 32003 1 < $O/states.txt > $O/degrees.txt; $B/graph_degree 65521 2 < $O/states.txt > $B/second; tail -1 $B/second >> $O/degrees.txt
for s in 1 2 3 4 5 6; do python3 hide.py 5 $s $B/hidden.txt FFHHH > /dev/null; $B/descent $B/hidden.txt 5 0 1 2> /dev/null | grep -m 1 FOUND || { echo "control $s is missed" >&2; exit 1; }; done > $O/controls.txt
python3 entries.py 5 $B/e < $O/states.txt
# out/five.txt: for each entry of degree at most 32, its number, degree, state and the last line of the descent; equal files are run once.
# The five entries made of F and two of t, e, w = e + t differ by linear changes; entry 109 stands for them, in 120 parts (out/five-109.txt).
awk '/h=/ { n++; if ($1 <= 32 && $3 !~ /^[{](t|e|w),(e|w|l0-c12),F[}]$/) printf "%03d\n", n }' $O/degrees.txt > $B/todo
for n in $(cat $B/todo); do echo "$(md5sum < $B/e/$n.txt | cut -c 1-32) $n"; done > $B/sums
sort -u -k 1,1 $B/sums | xargs -P $J -L 1 sh -c $B'/descent '$B'/e/$1.txt 5 0 1 2>&1 | grep -m 1 -E "^END|FOUND" > '$B'/$0.end'
while read h n; do echo "$n $(grep h= $O/degrees.txt | sed -n "$(expr $n + 0)p") : $(sed 's/.*part 0.1: //; s/ seconds.*//' $B/$h.end)"; done < $B/sums > $O/five.txt
seq 0 119 | xargs -P $J -I{} sh -c "$B/descent $B/e/109.txt 5 {} 120 2>&1 | grep -m 1 -E '^END|FOUND' > $B/part.{}"
for i in $(seq 0 119); do sed 's/ seconds.*//' $B/part.$i; done > $O/five-109.txt
cp $O/* out
