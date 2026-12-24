#!/bin/bash
# times.sh [build|run] : times both provers on one core, on paths of depth 13; run writes times.out. With no argument it does both.
# PIN is a prefix for each timed command (default: taskset -c 0). A note-year is 103 rows.
cd "$(dirname "$0")"; mkdir -p ../bin; ulimit -s 65536; export OMP_NUM_THREADS=1 OMP_STACKSIZE=64M
O="-std=gnu++17 -O3 -fno-strict-aliasing -fno-aggressive-loop-optimizations -fopenmp -w -Wno-narrowing -Wno-psabi"
BUILDS="reference:gfni reference:avx2 fast:gfni fast:avx2 fast:sse4"
flags() {
  case $1 in
    gfni) echo "-march=native -mprefer-vector-width=512" ;;
    avx2) echo "-DPORT -march=x86-64-v3 -mpclmul" ;;
    sse4) echo "-DPORT -DW16 -march=x86-64-v2 -mpclmul -mbmi2" ;;
  esac
}
w() { for q in $pids; do wait $q || exit 1; done; pids=; }
if [ "$1" != run ]; then
  for b in $BUILDS; do
    p=${b%:*}; i=${b#*:}
    g++ $O $(flags $i) -DROWS4096 -Icommon -I$p common/child.cpp -o ../bin/time-$p-$i-4096 & pids="$pids $!"
    g++ $O $(flags $i) -Icommon -I$p common/child.cpp -o ../bin/time-$p-$i-16384 & pids="$pids $!"
    [ $i = avx2 ] && w
  done
  w
fi
[ "$1" = build ] && exit
[ -x ../bin/time-fast-gfni-4096 ] || { echo "run times.sh build first" >&2; exit 1; }
PIN=${PIN:-taskset -c 0}
S4096="4 10 0,44,15,20;4,32,14,16;4,24,13,18 4"; S16384="4 12 0,56,16,19;4,36,16,16;4,25,16,17:8,8 4"
# one PROVER ISA FORMAT REPEATS NOTES READS : one line of times
one() {
  s=S$3; $PIN ../bin/time-$1-$2-$3 ${!s} u $4 $5 $6 | awk -v h="$1 $2 $3" '$NF == 0 { print h, $4, $6, $8, $10, $12 }'
}
{
  echo "processor:$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2); one core; $(g++ --version | head -1)"
  echo "prover isa format rows cold min med MB    (ms; cold is the first proof of a process; MB is the peak memory)"
  for b in $BUILDS; do
    p=${b%:*}; i=${b#*:}
    for x in "41 1 0" "41 1 103" "21 2 103" "15 1 515" "11 1 1030" "7 2 1030" "7 3 1030" "7 4 1023"; do one $p $i 4096 $x; done
    for x in "41 1 0" "41 1 103" "11 1 1030" "7 4 1030" "5 4 2060" "5 4 4095"; do one $p $i 16384 $x; done
  done
  echo "equal row counts, different contents: notes x reads, seed, then as above"
  for x in "41 1 206" "41 2 103" "21 1 1030" "21 2 515" "11 1 2060" "11 2 1030" "11 4 515"; do
    for s in 1 2 3; do echo -n "$(echo $x | awk '{ print $2 "x" $3 }') $s "; SEED=$s one fast gfni 4096 $x; done
  done
} > times.out
