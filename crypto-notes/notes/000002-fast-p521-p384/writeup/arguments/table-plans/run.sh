#!/bin/sh
# usage: sh run.sh [JOBS]   writes out/; needs g++
. "$(dirname "$0")/../../keep.sh"
g++ -O2 -o $B/anneal anneal.cpp; g++ -O2 -o $B/columns columns.cpp
for n in 4 6 8 9 12 16; do python3 seeds.py $n 1 > $B/one$n; done
for n in 4 8 12; do python3 seeds.py $n 2 > $B/two$n; done
{ echo tables anneal 1 10 15 1 1 1.5 0.2
  for s in 1 2 3 4 5 6 7 8 9 10 11 12; do echo tables anneal $s 64 31 1 1 2 0.3; done
  for s in 1 2 3 4; do echo tables anneal $s 256 63 1 1 2 0.3; done
  for n in 4 6 8 9 12 16; do echo trees columns one$n 1 500 1 20000 1.5 0.1; done
  for n in 4 8 12; do echo columns columns one$n 0.8 500 1 20000 1.5 0.1; echo columns columns two$n 0.8 500 1 40000 1.5 0.1; done
} | cat -n > $B/jobs
xargs -P ${1:-1} -L 1 sh -c 'cd '$B'; n=$0; shift; { echo "\$ $*"; ./"$@"; } > job$n' < $B/jobs
while read n o rest; do cat $B/job$n >> $B/$o.txt; done < $B/jobs
for o in tables trees columns; do keep $o.txt cat $B/$o.txt; done
keep executed.txt python3 execute.py
