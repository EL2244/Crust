#!/bin/sh
# builds the C programs and writes every .out file but times.out
cd "$(dirname "$0")" && sh build.sh || exit 1
set -e
each() { p=$1; shift; for a in "$@"; do echo "== $(basename $p) $a"; python3 $p $a; done > ${p%.py}.out; }
for p in counts checks/switch_toy checks/two_coin_switch; do python3 $p.py > $p.out; done
checks/embeddings > checks/embeddings.out
{ prover/layers 2 12 3 0 1 400; prover/layers 3 24 3 1 1 100; } > prover/layers.out
opening/opening 5 0 > opening/opening.out
each checks/verifier.py "0 12 0 3" "1 12 0 5 11" "1 24 1 4" "1 3 1 1" "2 2 0 2" "2 3 1 6 1"
each reference/protocol.py "1 0" "2 1"
