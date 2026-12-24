#!/bin/bash
# Builds block_sizes and writes block_sizes.out (sizes) and block_sizes_times.out (three runs on two blocks).
# Usage: bash run.sh [DIR]. K processes make the payments. PIN is put before the timed runs, as in PIN="taskset -c 2".
S=$(cd "$(dirname "$0")" && pwd); B=$(realpath -m "${1:-build}")
bash "$S/../lattice-node-design/build.sh" "$B" none || exit 1; cd "$B" || exit 1
g++ -std=gnu++17 -O3 -march=native -DFASTMUL -w -fno-strict-aliasing -Inode -DREAL -DLGE=12 -DGAP=128 -DXG_=64 \
  "$S/block_sizes.cpp" kernels.o mask_kernels.o slot-kem/target/release/libslot_kem.a \
  -lcrypto -lgmpxx -lgmp -lpthread -ldl -o block_sizes || exit 1
ulimit -s unlimited
K=${K:-8} ./block_sizes 1638 2208 1 16 75 128 500 910 1638 | grep -E "^(hand-off|BLOCK|appended|control)" > "$S/block_sizes.out"
{ echo "machine: $(lscpu | sed -n 's/^Model name: *//p'), one core"
  for run in 1 2 3; do K=1 $PIN ./block_sizes 128 2208 75 128 | grep "^TIME"; done; } > "$S/block_sizes_times.out"
