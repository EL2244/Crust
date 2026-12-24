#!/bin/bash
# run.sh : calls.out (sizes, errors, planted faults). run.sh times : times.out, on one core. run.sh search : shapes.out
cd "$(dirname "$0")"; ulimit -s 65536; export OMP_STACKSIZE=64M; T=$(mktemp -d) || exit; trap 'rm -rf "$T"' EXIT
[ "$1" = search ] && { python3 shapes.py > shapes.out; exit; }
bash build.sh $T || exit 1
for b in folds seeds commit_time; do [ -x $T/$b ] || { echo "build failed: $b" >&2; exit 1; }; done
L=("folds|4 10 0,44,15,20;4,32,14,16;4,24,13,18" "folds|2 11 0,43,16,18;4,34,14,20;4,26,13,14" "seeds|2 11 43,16,20,9,12,5;29,14,18,4,8,10"
   "seeds|2 11 44,16,18,10,8,5;28,14,19,4,8,10" "folds|4 12 0,43,17,18;4,31,16,17;4,24,15,14" "seeds|4 12 43,17,20,10,14,6;26,15,18,5,12,10"
   "seeds|4 12 43,17,20,10,10,6;26,16,17,5,8,11")
if [ "$1" = times ]; then
  export OMP_NUM_THREADS=1
  for r in 0 "82 82 82 82" "256 256 256 255" "768 768 768 768" "1023 1023 1023 1023"; do for x in "${L[@]:0:4}"; do
    echo "$x | $($T/${x%|*} ${x#*|} 4 t 21 $r | cut -d' ' -f3- | sed 's/ pf .* check/ check/')"; done; done > times.out
  $T/commit_time 128 24576 524288 128 196608 1572864 128 786432 6291456 64 397312 3342336 64 12288 1048576 32 13568 1179648 \
    128 4096 2097152 96 5504 4194304 64 224 212992 >> times.out
  exit
fi
for x in "${L[@]}"; do
  p=$T/${x%|*}; s=${x#*|}; echo "== $x"; OPS=$T/ops SHV=1 $p $s 4 e $T/c 1 103
  [ ${x%|*} = seeds ] && { python3 shapes.py check "$s" && python3 determined.py $T/ops || exit 1; }
  for r in 0 103 "300 200 7" "1023 1023 1023 1023"; do $p $s 4 t 1 $r | cut -d' ' -f3- | sed 's/ ms (with.* pf / proof /; s/ check .*//'; done
  [ ${x%|*} = seeds ] && { $p $s 4 c 103; $p $s 4 n | tail -n 4; }
done > calls.out
