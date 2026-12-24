#!/bin/sh
# run.sh build | test | MACHINE: builds; then tests; then times, into ../results/MACHINE/.
# JOBS: processes for the tests, TIMERS: for the timings; LINES_CHANGED: in each formula; REQUIRE: backends that have to run.
set -eu
cd "$(dirname "$0")"
small=../../../code/small
export OUT=${OUT:-$PWD/../../build/ablations/catalogue} JOBS=${JOBS:-$(nproc)}
mkdir -p $OUT
case $(uname -m) in x86_64) asm=$small/asm/machine_x86_64.S;; aarch64|arm64) asm=$small/asm/machine_aarch64.S;; *) asm=;; esac
${CC:-cc} -O2 -std=gnu99 -fno-jump-tables -Wall -Wextra -fPIC -shared -I$small/c -o $OUT/machine.so machine.c $small/c/*.c $asm
[ $1 != build ] || exit 0
check() { python3 "$@" > $OUT/$2-$1.txt || { grep -v ^ok $OUT/$2-$1.txt; exit 1; }; echo "$1 $2: $(tail -n 1 $OUT/$2-$1.txt)"; }
check formulas.py test
check formulas.py changed ${LINES_CHANGED:-8}
check layouts.py test
[ $1 != test ] || exit 0
result=${RESULTS:-../results}/$1
mkdir -p $result
for what in formulas layouts; do
  for i in 1 2 3 4 5; do JOBS=${TIMERS:-2} python3 $what.py time > $OUT/$what-$i.csv; done
done
python3 rows.py $OUT/formulas-[1-5].csv > $result/catalogue.csv
python3 rows.py $OUT/layouts-[1-5].csv > $result/catalogue-layouts.csv
{ head -n 1 $OUT/test-formulas.py.txt
  awk '/^ok/ { n++; r += $3 + $5; a += $7; b += $9 } END { print n " formulas pass: " r " runs, " a " ordinary and " b " exceptional inputs" }' $OUT/test-formulas.py.txt
  awk '/^ok/ { a += $3; b += $5 } END { print a " of " b " changed lines fail" }' $OUT/changed-formulas.py.txt
  cat $OUT/test-layouts.py.txt; } > $result/catalogue-tests.txt
