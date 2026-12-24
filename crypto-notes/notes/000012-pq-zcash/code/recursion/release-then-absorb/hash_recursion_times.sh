#!/bin/sh
# Times the two-to-one merge of the BLAKE3 wallet proof in both shapes of Appendix C, on one core.
# Build ../../shared/blake3-proof first. The output is in hash_recursion_times.out.
B=${BIN:-$(dirname "$0")/../../shared/blake3-proof/target/release}
export RAYON_NUM_THREADS=1
LEAF=11,49,1,1,8,0,512,6,12,48,18,4,12,28,19
grep -m1 'model name' /proc/cpuinfo
for P in 12,52,1,0,0,0,512,6,11,70,19,5,11,32,17 12,52,1,0,0,0,400,6,14,39,19,5,13,24,21; do
  echo "shape $P"
  for run in 1 2 3; do
    o=$("$B/aggregate" $LEAF 2:1:0:2:2:$P 3:2:1:2:2:$P 2>/dev/null) || { echo "aggregate failed" >&2; exit 1; }
    echo "$o" | grep '^bits' | sed 's/ Count.*//'
  done
done
