#!/bin/sh
# sh run.sh > gates.out: the tests. sh run.sh time > times.out: the times, best on one pinned core.
cd "$(dirname "$0")" || exit 1
[ -x ./gates ] && [ -x ./gates32 ] || { echo "run build.sh first" >&2; exit 1; }
set -e
if [ "$1" = time ]; then
  grep -m1 'model name' /proc/cpuinfo
  for i in 1 2 3; do ./gates time; done
  ./gates32 time
  echo 'first proof of a new process, 21 processes: least, median, greatest (us)'
  for i in $(seq 21); do ./gates first; done > first.tmp
  for f in 2 4; do cut -d' ' -f$f first.tmp | sort -n | sed -n '1p;11p;21p' | xargs echo $(cut -d' ' -f$((f - 1)) first.tmp | head -1); done
  rm first.tmp
else
  ./gates test 40
  ./gates cheat 1200
  ./gates misuse 100
  ./gates restarts 100000
  out=$(./gates32 test 4)
  echo "$out" | sed -n '1,4p;/^honest/p'
fi
