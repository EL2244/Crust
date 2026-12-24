#!/bin/sh
# Writes every .out file but runs_times.out, which holds the output of "python3 runs.py time".
set -e
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
cc -O3 -march=native -fopenmp-simd -shared -fPIC -o kernels.so kernels.c -lm
for p in codes params blocks samples rejection rules runs; do python3 -B $p.py > $p.out; done
