#!/bin/bash
# rerun.sh: after Dump/dump.sh: translates the assembly, and regenerates all that follows from it; stops where a stage fails
# ifma.sh comes first: the numbers of the bases follow from its table
set -e; cd "$(dirname "$0")"; python3 text.py ../../../../code/small/asm machine_x86_64.S machine.S
x=proofs/NistP/Small/X86
J=${J:-8} T=3600 ${GO:-../local.sh} -s $x -s proofs/NistP/Small/Check -s proofs/NistP/Small/Dump -s proofs/tools -g $x -g proofs/NistP/Small/Check/IfmaSpans.lean -g proofs/NistP/Small/Check/IfmaTurns.lean -g proofs/NistP/Small/Check/IfmaClasses.lean \
  -r 'set -e; lake build invx stubx smallx arithx stagex lanex crosscheck difftest > /dev/null; for s in ifma mulx avx2 invert model; do bash NistP/Small/X86/$s.sh; done'
python3 calls.py; python3 strict.py
python3 ../Methods/x86.py
