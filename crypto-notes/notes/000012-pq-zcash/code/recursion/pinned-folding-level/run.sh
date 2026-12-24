#!/bin/sh
# Rewrites certify.out, tests.out, wallet.out and steps.out. With the argument "times" it only rewrites the last two.
cd "$(dirname "$0")" || exit 1
# Without the last flag, the compiler uses these instructions elsewhere too. The faster transform turns VPCLMULQDQ on for itself.
export RUSTFLAGS="-C target-cpu=native -C target-feature=-gfni,-vpclmulqdq" RAYON_NUM_THREADS=1
shape() { awk -v a="$1" -v b="$2" '$1 == a && (b == "" || $2 == b) { print $3 }' shapes.txt; }
(cd prover && cargo build --release -q) || exit 1
if [ "$1" != times ]; then
  python3 certify.py > certify.out
  (cd prover && RAYON_NUM_THREADS= cargo test --release -- --test-threads 1 2>/dev/null) | grep '^test ' | grep -v ' 0 passed' | sed 's/; finished.*//' > tests.out
fi
machine=$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2)
B=prover/target/release
{ echo "one core of$machine"
  for f in 0 1; do
    echo "== two signatures, faster transform $f"; FAST=$f $B/wallet 2 $(shape two)
    echo "== one signature, faster transform $f"; FAST=$f $B/wallet 1 $(shape one)
  done
  echo "== two signatures, the changes one at a time and together, without the pin"; $B/wallet 2 $(shape change)
} > wallet.out
{ echo "one core of$machine"
  for v in baseline F L; do for f in 0 1; do
    echo "== $v, faster transform $f"
    FAST=$f REPS=9 $B/steps $(for s in two one merge fast shrink deep; do shape $s $v; done)
  done; done
} > steps.out
