#!/bin/sh
# scripted pairs, then the lines that move under mutants: sh pairs.sh > pairs.out
cd "$(dirname "$0")" || exit 1; b=$(python3 pairs.py) || exit 1; printf '%s\n' "$b"
for m in "loose noa mk.noa" "loose padconst chkconst" keyconst "loose nomask"; do echo "mutants: $m"; o=$(python3 pairs.py $m) || exit 1; printf '%s\n' "$o" | grep -vxF "$b" | cut -c1-120; done
