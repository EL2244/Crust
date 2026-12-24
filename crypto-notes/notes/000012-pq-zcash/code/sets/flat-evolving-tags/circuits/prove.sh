#!/bin/sh
# The same tests on the prover's circuit builder (with argument test), and proofs on one core.
cd "$(dirname "$0")" && export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1 && cargo build -q --release || exit 1
B=${CARGO_TARGET_DIR:-target}/release/proved
if [ "$1" = test ]; then for q in 0 1 2 3; do "$B" test $q || exit 1; done; exit; fi
grep -m1 'model name' /proc/cpuinfo
for a in "slot 0 30 16" "slot 0 36 22" "slot 1308 30 16" "slot 1308 36 22" "catchup 1 16 0" "catchup 1 22 0" "catchup 2 16 0" "catchup 2 22 0" "catchup 3 16 0" "catchup 3 22 0" \
  "catchup 5 16 0" "catchup 5 22 0" "catchup 7 16 0" "catchup 1 17 1" "catchup 1 23 1" "catchup 3 17 1" "catchup 3 23 1" "catchup 7 17 1" "catchup 5 23 1"; do "$B" $a || exit 1; done
