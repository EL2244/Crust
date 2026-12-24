#!/bin/bash
# run.sh TRIALS : every adversary program under each extractor, TRIALS trials a cell, then controls with one test switched off
# arguments of the programs: program, trials, switches, seed, eps, ell, zero bits [, six rates of lies at the node above]
cd "$(dirname "$0")"; T=$(mktemp -d) || exit; g++ -O2 -w extractor.cpp -o $T/cap || exit 1; g++ -O2 -w -DNODE_ABOVE extractor.cpp -o $T/node_above || exit 1; s(){ cut -d'|' -f1,2; }
for off in 0 8192; do for p in $(seq 0 23); do $T/cap $p $1 $off $p 100 16 2 | s; done; done
for p in $(seq 0 23); do $T/node_above $p $1 8192 $p 100 16 2 .3 .3 .2 .3 .2 .8 | s; done
echo controls
for c in "4 1" "4 8" "4 16" "9 32" "8 64" "17 512" "19 2048" "23 4097" "4 128" "1 256" "4 258" "5 1024"; do set -- $1 $c; $T/cap $2 $1 $3 1 100 16 2 | s; done
for c in "40960 0 0 0 0 .5 .9" "24576 0 .5 0 0 0 .5" "139264 .6 0 0 0 0 .9" "73728 0 .5 0 0 0 .5"; do set -- $1 $c; $T/node_above 0 $1 $2 1 100 16 2 $3 $4 $5 $6 $7 $8 | s; done
echo "escapes from the key reader over their bound: key queries on the second link, then (control) on the first"
for off in 0 4; do $T/cap 16 $((4*$1)) $off 1 100 16 2 | grep -o 'esc [0-9]*\.[0-9]*'; done; rm -r "$T"
