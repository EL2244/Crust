#!/bin/sh
# Shapes, then sizes and verifier calls, round errors and rejection tests. "sh run.sh times" prints timings.
set -e
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1
run() { cargo run --release -q -- "$@"; }
shapes() { awk -v p="$1" 'NR > 1 && $1 ~ p { print $1 ":" $5 }' "$2"; }
if [ "$1" = times ]; then run times $(shapes '^(2|8|16)$' search.out); exit; fi
run search 2,3,4,5,6,7,8,9,10,11,12,13,14,15,16 19 > search.out
run search 2,8,16 18,19,20,21,22 > budgets.out
run sizes $(shapes . search.out) > sizes.out
python3 rounds.py > rounds.out
run tests $(shapes '^(2|16)$' search.out) > tests.out
