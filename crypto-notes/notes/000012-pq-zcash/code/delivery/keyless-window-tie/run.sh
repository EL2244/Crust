#!/bin/bash
# run.sh DIR release | three | ten | epoch-three | epoch-ten | join | plain : the tie at full size. Sizes and verdicts go to
# standard output, and times to standard error. "plain" proves both windows without Protocol S.
export OMP_WAIT_POLICY=passive; K=$(cd "$(dirname "$0")"; pwd); S=$K/hash/shapes.txt; T="python3 $K/steps/tie.py"; mkdir -p $1; cd "$1" || exit
[ -x "$K/bin/window" ] || { echo "run build.sh first" >&2; exit 1; }
window() { # shape, load, release, folder, seed
  mkdir -p $4; ( TIMEFORMAT='blocks, tables and inputs: %U user, %S system'; time $K/bin/window $S $1 $4 $2 0 none 0 $5 )
  $T prove $1 $3 $4; OMP_NUM_THREADS=1 $K/bin/wallet $S $1 $3 $4
  printf 'reading only Words: '; WORDS_ONLY=1 OMP_NUM_THREADS=1 $K/bin/wallet $S $1 $3 $4; }
epoch() { $T prove $1 r/$1 $1 $2; OMP_NUM_THREADS=1 $K/bin/epoch-tie check $1 r/$1 $1; }
run() { case $2 in
  release) $T release-small r three ten epoch-three epoch-ten;;
  three) window three 3 r/three w3 1;;
  ten) window ten 10 r/ten w10 1;;
  epoch-three) epoch $2 3686400;;
  epoch-ten) epoch $2 12288000;;
  join) for i in 1 2 3 4; do JOIN=1 window three 3 r/three j$i $i > /dev/null 2>&1; rm j"$i"/*.in.* j"$i"/{B0,X}.in 2> /dev/null; done
    $T join r joined three:j1 three:j2 three:j3 three:j4;;
  plain) for s in three ten; do $T release $s p/$s; done; window three 3 p/three p3 1; window ten 10 p/ten p10 1;;
esac; }
run $1 $2
[ $2 = release ] || echo "machine: $(sed -n 's/^model name.*: //p' /proc/cpuinfo | head -1), ${OMP_NUM_THREADS:-$(nproc)} threads, peak memory $(cat peak) MB" >&2
