#!/bin/sh
# count.sh: ../results/operations.csv and ../results/ice-lake/routine-bounds.csv.  Needs a processor with AVX-512 IFMA, and objdump.
set -eu
cd "$(dirname "$0")"
. ./build.sh
cat routines.txt counted.txt > "$T/list"
"$T/replay" "$T/list" -t > "$T/trace"
python3 count.py "$T/trace" > "$R/operations.csv"
python3 count.py excess "$R/operations.csv" "$R/ice-lake/routines.csv" > "$R/ice-lake/routine-bounds.csv"
