#!/bin/sh
cd "$(dirname "$0")" || exit 1
CC="gcc -O3 -march=native -w -I../../shared/keccak-batch -I../../shared/binary-kernels"
$CC prover/main.c -o prover/layers && $CC prover/replay.c -o prover/replay &&
$CC prover/plain.c -o prover/plain && $CC opening/opening.c -o opening/opening -lm &&
$CC checks/embeddings.c -o checks/embeddings && $CC -shared -fPIC reference/gf384.c -o reference/gf384.so || exit 1
