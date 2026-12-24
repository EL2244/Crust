#!/bin/sh
# writes every .out file of this folder
set -e
cd "$(dirname "$0")"
export PYTHONHASHSEED=0
python3 constants.py > constants.out
cd checks
python3 schemes.py 0 40 > schemes.out
python3 forger.py 0 20 > forger.out
python3 length_adaptive.py 0 40 > length_adaptive.out
for f in verifier_calls length_deterministic pinned_steps cell_sums consistency few_signatures finite_sizes; do python3 $f.py > $f.out; done
