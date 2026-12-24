#!/bin/sh
# run.sh MACHINE: the pieces of routines.txt, timed on this machine into ../results/MACHINE/routines.csv.
# PROCESSES (5); WINDOW: as for ../turns.sh; RESULTS.
set -eu
cd "$(dirname "$0")"
. ./build.sh
mkdir -p "$R/$1"
sed -E 's/^\tadox/\tadcx/' $S/asm/machine_x86_64.S > "$T/spoilt.S"; build spoilt "$T/spoilt.S"      # a control, which has to be refused
"$T/spoilt" routines.txt -t 2>&1 > /dev/null | grep -q "wrong results"
[ -n "${WINDOW:-}" ] || [ "$(lscpu | sed -n 's/^Thread(s) per core: *//p')" != 1 ] || WINDOW=0
case ${WINDOW:-} in "") flags= ;; 0) flags=-A ;; *) flags="-w $WINDOW" ;; esac
for i in $(seq ${PROCESSES:-5}); do # a copy gets other physical pages
    cp "$T/replay" "$T/copy$i" && "$T/copy$i" routines.txt $flags > "$T/$i.csv"
done
python3 rows.py "$T"/*.csv > "$R/$1/routines.csv"
