#!/bin/sh
set -e
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
gcc -O3 -march=native -shared -fPIC ../../commitments/field-challenge-stateless-balance/integer_core.c fixed_point_kernel.c -o integer_core.so
python3 constants.py > constants.out
python3 baseline_size.py search > baseline_size.out
python3 runs.py honest > honest.out
python3 runs.py rules > rules.out
python3 runs.py time > time.out
python3 costs.py > costs.out
