#!/bin/sh
# turns.sh RESULT.csv PROGRAM [ARGUMENT]...: runs a program that times its forms through turns.h in PROCESSES processes (9),
# JOBS at a time (1) on the cores of CORES (best of one memory node), and writes the rows. WINDOW, ROUNDS, L2: see turns.h.
set -eu
result=$1; shift; raw=$(mktemp -d); trap 'rm -rf "$raw"' EXIT
[ -n "${WINDOW:-}" ] || [ "$(lscpu | sed -n 's/^Thread(s) per core: *//p')" != 1 ] || export WINDOW=0
cores=$(echo ${CORES:-$(taskset -pc $$ | sed 's/.*: //')} | tr ' ' ,)
seq ${PROCESSES:-9} | xargs -P ${JOBS:-1} -I% sh -c 'out=$0; taskset -c "$@" > $out' $raw/% $cores "$@"
grep -h '^# window' $raw/* | sort | uniq -c >&2
mkdir -p "$(dirname "$result")"; python3 "$(dirname "$0")/turns.py" $raw/* > "$result"
