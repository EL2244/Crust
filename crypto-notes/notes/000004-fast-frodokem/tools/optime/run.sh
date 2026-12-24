#!/bin/bash
# run.sh [FORM...] > raw/CPU.txt: builds optime if it is missing and times the forms (all by default), each on the
# quietest core. A form gets up to four tries while a tenth of a loop's 24,000 samples have a busy sibling thread.
set -euo pipefail
cd "$(dirname "$0")"
if [ ! -x out/optime ]; then
  mkdir -p out
  python3 gen.py "$(uname -m)" > out/loops.S
  cc -O2 -Wall optime.c out/loops.S -o out/optime -lm
fi
echo "# $(lscpu | sed -n 's/^Model name: *//p')"
for form in ${@:-$(out/optime)}; do
  for _ in 1 2 3 4; do
    lines=$(taskset -c "$(python3 ../../bench/quiet.py)" out/optime "$form")
    awk '!/^#/ && $NF > 2400 { exit 1 }' <<< "$lines" && break
  done
  echo "$lines"
done
