#!/bin/bash
# run.sh : layer table, list-test bits and least round error of every shape
set -e
export LC_ALL=C
cd "$(dirname "$0")"; S=$(ls -v ../shapes/*-*.txt)
python3 shape_table.py $S > shape_table.out
python3 ../../../shared/terminal-layers/list_test_bits.py < shape_table.out > list_test_bits.out
T=$(mktemp -d); trap 'rm -r "$T"' EXIT
printf '%s\n' $S | xargs -P "$(nproc)" -I{} sh -c 'python3 round_errors.py "$1" > "$2/${1##*/}"' - {} "$T"
for f in $S; do echo "$(basename $f .txt): $(tail -1 "$T/${f##*/}")"; done > round_errors.out
! grep FAIL round_errors.out
