#!/bin/sh
# run.sh DIR : the check on V and S, with their first records, and the planted faults
cd "$(dirname "$0")"
python3 check.py "$1/V.prog" "$1/records" 0
python3 check.py "$1/S.prog" "$1/records" "$(od -An -tu4 -j12 -N4 "$1/V.prog")"
python3 mutants.py "$1/V.prog"
