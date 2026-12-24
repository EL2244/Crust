#!/bin/bash
# usage: run.sh [name]. Writes NAME.out beside each program (all programs, or the one named). Needs python3 with numpy.
cd "$(dirname "$0")" || exit 1; only=$1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
x(){ f=$1; shift; [ -z "$only" ] || [ "$only" = "$f" ] || return 0; for a in "$@"; do python3 $f.py $a || exit 1; done > $f.out; ran=1; }
x bounds ""
x locator/individual_degree "5 2 4 240" "7 2 4 240" "5 3 4 160" "7 3 4 160" "5 4 4 60" "7 4 4 60" "5 3 3 160" "5 4 3 60" "5 3 2 160"
x locator/greedy_set "big 6 4 7 80" "big 5 3 3 2000" "small 4 3 3 20" "small 4 1 4 20"
x locator/binary_offsets "2 1 1 5 160" "3 1 1 6 80" "3 2 1 8 60" "2 1 1 3 160" "3 2 1 5 80"
x locator/degree_budget "2 1 1 5 1200" "2 1 1 4 1200" "2 1 1 3 1200" "3 1 1 6 600" "3 1 1 5 600" "3 1 1 4 600" "3 2 1 8 320" "3 2 1 7 320" "3 2 1 6 320" "3 2 1 5 320" "4 2 2 10 80" "4 2 2 9 80" "4 2 2 8 120" "4 2 2 7 120" "4 2 2 6 120" "3 2 0 7 600" "3 2 0 6 600" "3 2 0 5 600"
x locator/binary_pipeline "16 120" "8 200" "7 200" "6 200"
x locator/four_copies ""
x locator/matroid_union "5 4 2 2 3 320" "2 4 2 2 3 320" "3 4 2 2 4 200" "3 4 4 0 4 200"
x locator/cell_norms "cell 2000" "7 2 4 0 1600" "5 3 4 0 1600" "7 3 4 0 800" "7 2 3 0 1200" "7 2 4 1 1600"
x locator/wide_cell "5 2 4 1600" "5 3 4 800" "7 3 4 1200" "5 3 3 800"
x locator/state_vectors "5 4" "7 4" "5 3" "7 3"
x calls/second_locator ""
x calls/call_states L "S 3 2 5 2 4 QC QQCC QCQC CQCQ" "S 5 1 5 2 4 QC QQCC QCQC" "S 7 1 4 2 4 QQQC QCQQ" "S 5 1 3 2 8 QQC QQQC QCQQ" "N 3 2 5 2 4 QC QQC" "S 3 2 5 2 4 QCC"
x calls/empty_cell ""
x calls/reprogramming ""
x calls/recorded_picture "150 5 1" "150 5 2" "150 4 1" "150 4 2" "150 3 2"
x calls/pinching "1 ccc" "2 qcqc" "3 qqcqc" "4 qcqq"
x calls/progress "1 ccc" "2 qcc" "3 qqcc" "4 cqcc" "5 qcqc"
x calls/hidden_points 1 2 3
[ -n "$ran" ] || { echo "no program $only" >&2; exit 1; }
