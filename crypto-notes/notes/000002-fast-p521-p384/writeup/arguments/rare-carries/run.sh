#!/bin/sh
# usage: sh run.sh [count]   writes out/; "count" also runs count.py
. "$(dirname "$0")/../../keep.sh"
for p in rates chosen; do keep $p.txt python3 $p.py; done
keep rates.json python3 rates.py json
[ "${1:-}" != count ] || keep count.txt python3 count.py
