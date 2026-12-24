#!/bin/bash
# rerun.sh: after Dump/dump.sh: regenerates what follows from the C text
set -e; cd "$(dirname "$0")"; x=proofs/NistP/Small/Text; python3 joins.py
J=${J:-4} T=3600 ${GO:-../local.sh} -s code/small -s $x -s proofs/NistP/Small/Check -s proofs/NistP/Small/Dump -s proofs/tools -s proofs/NistP/Small/Whole -g $x -g proofs/NistP/Small/Whole -r 'lake build smallc stagex > /dev/null; python3 NistP/Small/Text/gen.py | grep -v ": PROVED"; test ${PIPESTATUS[0]} = 0 && python3 NistP/Small/Whole/gen.py'
python3 ../Whole/x86.py
python3 ../Whole/a64.py; python3 ../Whole/ends.py; python3 ../Whole/detected.py; python3 ../Whole/spare.py
