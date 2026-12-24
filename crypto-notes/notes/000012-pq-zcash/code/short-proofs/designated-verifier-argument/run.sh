#!/bin/sh
# Builds and runs everything but the full-size evaluation. With the argument 'full' it runs only that, which needs 12 GB and about three core-hours.
# With 'times' it writes times.out, on one core.
set -e
cd "$(dirname "$0")"
export OMP_STACKSIZE=64M
ulimit -s 65536
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
gcc -O3 -march=native -fopenmp -D_GNU_SOURCE eval.c -o "$T/eval" -lm
gcc -O3 -march=native kernels.c -o "$T/kernels" -lm
case "$1" in
full) "$T/eval" 65536 4096 5000 > eval_full.out ;;
times)
  [ -n "$LEAF" ] || (cd ../../shared/blake3-proof && RUSTFLAGS="-C target-cpu=native" cargo build -q --release -p prover)
  export OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1
  { grep -m1 'model name' /proc/cpuinfo
    for i in 1 2 3; do
      "$T/eval" 8192 16 20 2>&1 >/dev/null
      "$T/kernels" 28 2>&1 >/dev/null
      "${LEAF:-../../shared/blake3-proof/target/release/leaf}" 10,49,1,1,8,0,224,6,13,35,18,4,12,25,18 2>/dev/null > "$T/leaf"
      grep -q ' verify .* ms bytes ' "$T/leaf"
      sed -E 's/.* verify ([0-9.]+) ms bytes ([0-9]+) .*/wallet_verify_ms \1\nwallet_bytes \2/' "$T/leaf"
    done; } > times.out ;;
*)
  { "$T/eval" 1024 64 200; echo; "$T/eval" 1024 64 200 1; echo; "$T/eval" 64 8 20 0 1; } > eval.out
  "$T/kernels" 26 > kernels.out
  for p in session product_gates block_sizes figures; do python3 $p.py > $p.out; done ;;
esac
