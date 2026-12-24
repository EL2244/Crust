#!/bin/sh
# Writes the outputs of the programs that take arguments.
set -e; cd "$(dirname "$0")"; p=python3
{ $p eras.py A; $p eras.py B safe old past short close keep undo; for x in C D E F; do $p eras.py $x; done; } > eras.out
{ $p ledger.py; $p ledger.py 600 rule; $p ledger.py 100 id j a leafb Bc ypos; } > ledger.out
$p release_pattern.py 100 rule noreq nolm nostm prefix etak sfix ypos y1 > release_pattern.out
for n in 0 1 2 3 4 5; do $p masked_proof_toy.py $n; done > masked_proof_toy.out
