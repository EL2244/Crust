#!/bin/sh
# run.sh MACHINE: see README.md.  SEEDS, SECONDS_EACH, WORK, RESULTS; pin it to quiet cores, one thread of each.
cd "$(dirname "$0")" && OMP_NUM_THREADS=1 PYTHONHASHSEED=0 exec python3 run.py "$1" --seeds "${SEEDS:-3}" --seconds "${SECONDS_EACH:-150}" ${WORK:+--work "$WORK"} ${RESULTS:+--out "$RESULTS"}
