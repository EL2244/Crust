#!/bin/bash
# run.sh MOULIN WORK: builds the printed C of MOULIN (the folder moulin) in WORK, runs the plays and compares with expected.txt
H=$(cd "$(dirname "$0")" && pwd); export MOULIN=$(cd "$1" && pwd) OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1; O=$2; [ -n "$O" ] || exit 2
mkdir -p "$O"; [ -e "$O/coord.so" ] || timeout --foreground -k 5 900 bash "$MOULIN/tests/build.sh" "$O" || exit 1; ulimit -s 1000000
timeout --foreground -k 5 1500 python3 "$H/honest.py" "$O" > "$O/honest.txt" 2> "$O/honest.log" &
(timeout --foreground -k 5 1500 python3 "$H/past.py" "$O" 2> "$O/past.log"; timeout --foreground -k 5 300 python3 "$H/coin.py") > "$O/past.txt"; wait
cat "$O/honest.txt" "$O/past.txt" | diff - "$H/expected.txt" && echo PASSED
