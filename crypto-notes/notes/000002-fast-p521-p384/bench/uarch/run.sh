#!/bin/sh
# run.sh OUTDIR [PART...]: builds the programs, runs nine processes of each part, three at a time, each free to look
# for a quiet core in its set, and joins them into OUTDIR/*.csv.  10 to 20 minutes for all parts.
# PART: sweep ssbd forms loads partial once shared mxcsr small (default all).  Environment: SETS (processor sets, default "0-1 2-3 4-5"),
# SEEDS, CALLS, NAME (of the processor, default from /proc/cpuinfo).
set -e
src=$(dirname "$0"); out=${1:?output directory}; shift; raw=$out/raw; mkdir -p "$raw"
bin=${BIN:-$out}
[ -n "$BIN" ] || for p in reload mxcsr; do ${CC:-cc} -O2 "$src/$p.c" -o "$bin/$p"; done
name=${NAME:-$(sed -n 's/^model name[^:]*: //p' /proc/cpuinfo | head -1 | tr , ' ') model $(sed -n 's/^model[[:space:]]*: //p' /proc/cpuinfo | head -1)}
calls=${CALLS:-12000}
one() { # part seed set
  case $1 in
  sweep) taskset -c $3 $bin/reload $2 $calls plain,index,public 54:402:6 ;;
  ssbd)  taskset -c $3 $bin/reload $2 $calls plain 54:402:6 ssbd ;;
  forms) taskset -c $3 $bin/reload $2 $calls ${FORMS:-all} 90:270:12 ;;
  loads) taskset -c $3 $bin/reload $2 $calls plain,index,movslq_vst,movb,movw,movbe,movbe_rsi,movbe_vst,kmovb,kmovb_kst,kmovw,kmovq 78:240:6 ;;
  shared) WANT=shared taskset -c $3 $bin/reload $2 $((12 * calls)) plain,index,index_only,index_self,add,mulx,vmovq_gpr,public 96:174:78 ;;
  partial) PARTIAL=1 taskset -c $3 $bin/reload $2 $calls plain,pop 78:234:6 ;;
  once)  PASSES=1 RUNS=1 taskset -c $3 $bin/reload $2 $((5 * calls)) plain,store_rsi,index,old_words 54:402:12 ;;
  mxcsr) taskset -c $3 $bin/mxcsr $2 $((8 * calls)) all ;;
  small) c=${3%%[-,]*}; taskset -c $c $bin/mxcsr $2 300 frame
         taskset -c $c $bin/reload $2 0 all 0:0:1; taskset -c $c $bin/reload $2 0 all 0:0:1 ssbd ;;
  esac > $raw/$1${TAG:-}-$2.csv
}
for part in ${@:-sweep ssbd forms loads partial once shared mxcsr small}; do
  set -- ${SEEDS:-1 2 3 4 5 6 7 8 9}
  while [ $# -gt 0 ]; do
    for c in ${SETS:-0-1 2-3 4-5}; do [ $# -gt 0 ] && { one $part $1 $c & shift; }; done
    wait
  done
  python3 "$src/aggregate.py" "$name" $raw/$part*.csv > $out/$part.csv
done
