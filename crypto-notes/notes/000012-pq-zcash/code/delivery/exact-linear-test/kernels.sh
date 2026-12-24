#!/bin/sh
# Builds kernels.c and prints the median rate of five runs: sh kernels.sh > kernels_time.out. BLAKE3 names the folder of BLAKE3's C sources.
cd "$(dirname "$0")" || exit 1; mkdir -p bin; B=${BLAKE3:?}
clang -O3 -march=native -I"$B" kernels.c "$B"/blake3.c "$B"/blake3_dispatch.c "$B"/blake3_portable.c "$B"/*_unix.S -o bin/kernels || exit 1
for i in 1 2 3 4 5; do bin/kernels > bin/pass$i || { cat bin/pass$i >&2; exit 1; }; done
for i in 1 2 3 4 5; do cat -n bin/pass$i; done | sort -k1,1n -k3,3n | awk 'NR % 5 == 3 { print $2, $3, $4 }'
