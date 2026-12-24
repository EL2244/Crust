#!/bin/sh
# sh times.sh > times.out
cd "$(dirname "$0")" || exit 1
grep -m1 "model name" /proc/cpuinfo | sed 's/.*: /one core of /'; python3 --version
for s in balance_two balance_sum; do python3 $s.py 2>&1 >/dev/null || exit 1; done
