#!/bin/sh
# run.sh NAME CPU: the five programs, three processes each, on processor number CPU.  Prints rows for arm.csv: NAME, form, instructions, cycles (of the median process).
# First the tests have to fail on code with planted faults (limbs48.py plants its own).
set -e
cd "$(dirname "$0")"; t=$(mktemp)
for p in scalar384 neon384; do FAULT=text python3 $p.py >/dev/null; done
for k in 1 2 3; do FAULT=$k python3 words521.py 2>&1 | grep -q '^wrong'; done
for i in 1 2 3; do for p in row scalar384 limbs48 neon384 words521; do taskset -c $2 python3 $p.py >> $t; done; done
python3 -c '
import collections, sys
rows = collections.defaultdict(list)
for form, n, cycles in (l.split(",") for l in open(sys.argv[2])):
    rows[form].append((float(cycles), n))
for form, v in rows.items():
    print(sys.argv[1], form, *sorted(v)[1][::-1], sep=",")' "$1" $t
rm $t
