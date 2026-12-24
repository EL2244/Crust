#!/bin/bash
# run.sh DIR test|tables|cheats|prepare|sizes [PATTERN] : builds in DIR, makes 32 wallet proofs for each set and K, and runs the tests or the lines of runs.txt.
# Sizes go to stdout and times to stderr. JOBS: processes at once. RUNS: runs of each line. RUN: a prefix for each run, such as taskset. BLAKE2B_CHAIN=1: the oracles as chains.
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; d=$(cd "$1" && pwd); export d RUN; ulimit -s 262144
need() {   # set K
  [ -x $d/$1/block ] || sh $here/build.sh $1 $d/$1 2> /dev/null || exit 1
  [ -f $d/$1/$2/records ] || bash $here/../flat-releases/releases.sh $1 $2 32 $d/$1/$2 > /dev/null 2>&1 || exit 1
  [ -f $d/$1/$2/program ] || $d/$1/program $([ $1 = a-s0 ] && echo $(($2 / 64 + 6)) || echo $(($2 / 32 + 13))) $d/$1/$2/program > /dev/null || exit 1
}
if [ $2 = test ]; then
  for x in "base base-16" "base cube-16" "base mult-16" "middle middle-16" "w w-16" "w w-half-16" "w R-72411-16" "pins pins-16" "a R-61337-16" "a-s0 R-43391-16"; do
    set -- $x; need $1 256; echo "== $1"; $d/$1/block $2 faults 400 -- $d/$1/256/program $d/$1/256/records 15 2> /dev/null
  done
  need base 128; echo "== two types, and one type on the same entry"
  $d/base/block base-16,base-128/4 faults 200 -- $d/base/256/program $d/base/256/records 40 $d/base/128/program $d/base/128/records 20 2> /dev/null
  $d/base/block base-16,base-128/4 -- $d/base/256/program $d/base/256/records 60 2> /dev/null
  need base 512; echo "== three types"
  $d/base/block base-128/4 faults 100 -- $d/base/256/program $d/base/256/records 30 $d/base/128/program $d/base/128/records 20 $d/base/512/program $d/base/512/records 10 2> /dev/null
  exit
fi
if [ $2 = tables ]; then
  for x in "base 128" "base 256" "base 512" "middle 256" "w 128" "w 256" "w 512" "pins 256" "a 256" "a-s0 256" "base-key-narrow 256" "base-pins-narrow 256" "middle-key-wide 256" "middle-pins-narrow 256"; do
    set -- $x; need $1 $2; echo "== $1, K = $2"; $d/$1/test_tables $d/$1/$2/program $d/$1/$2/records 4; echo -n "with rows left out, "; DROP=5000 $d/$1/test_tables $d/$1/$2/program $d/$1/$2/records
  done; exit 0
fi
if [ $2 = cheats ]; then
  for x in "base base-16,base-256/4" "base cube-16" "base mult-16" "middle middle-16" "w w-16" "w R-72411-16,R-72411-192" "w R-72411-192" "a R-61337-16,R-61337-80"; do
    set -- $x; need $1 256; [ -x $d/$1-cheats/block ] || CHEATS=1 sh $here/build.sh $1 $d/$1-cheats 2> /dev/null
    echo "== $1"; $d/$1-cheats/block $2 cheats 40 -- $d/$1/256/program $d/$1/256/records 15 2> /dev/null
  done
  need base 128; echo "== two types"; $d/base-cheats/block base-128/4 cheats 20 -- $d/base/256/program $d/base/256/records 17 $d/base/128/program $d/base/128/records 5 2> /dev/null
  exit
fi
l=$d/list.$$; grep -v '^#' $here/runs.txt | grep -E "${3:-.}" > $l; while read s k e n; do need $s $k; done < $l
[ $2 = prepare ] && exit
for r in $(seq ${RUNS:-1}); do sed "s/$/ $r/" $l; done | xargs -P ${JOBS:-1} -L 1 sh -c '$RUN $d/$0/block $2 -- $d/$0/$1/program $d/$0/$1/records $3 > $d/out-$0-$1-$2-$3-$4 2>&1'
echo "# One core,$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2). Of ${RUNS:-1} runs, the one with the median time of proving; records and verifier take the least of nine" >&2
while read s k e n; do   # of several runs, the one with the median time of proving; runs that RUN marks NOISY are left out
  f=$d/out-$s-$k-$e-$n; g=$(grep -L NOISY $f-?); g=${g:-$f-?}; echo "$s, K = $k, $n payments, $(grep ^entry $f-1)"
  echo "$s, K = $k, $n payments, entry $e: $(grep -h ^time: $g | sort -n -k3 | sed -n $((($(echo $g | wc -w) + 1) / 2))p)" >&2
done < $l
