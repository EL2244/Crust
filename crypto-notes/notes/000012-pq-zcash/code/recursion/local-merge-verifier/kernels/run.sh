#!/bin/sh
# sh run.sh prints the checks (kernels.out), and sh run.sh times prints the rates (kernels_times.out).
cd "$(dirname "$0")" || exit 1
mkdir -p bin
for f in forest binary prime; do
    clang -O3 -march=native $f.c -o bin/$f && bin/$f "$@" || exit 1
done
