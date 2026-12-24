#!/bin/sh
# clang; the kernels use AVX-512 intrinsics (IFMA, VNNI)
cd "$(dirname "$0")" || exit 1; mkdir -p bin
for x in *.c; do clang -O3 -march=native -mprefer-vector-width=512 -ffp-contract=off -w "$x" -o "bin/${x%.c}" -lm -lpthread || exit 1; done
