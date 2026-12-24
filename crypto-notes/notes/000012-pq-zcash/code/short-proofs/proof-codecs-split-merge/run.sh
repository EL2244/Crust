#!/bin/sh
# all counts of this folder
set -e
cd "$(dirname "$0")"
python3 model.py > model.out
python3 rounds.py < shapes.txt > rounds.out
python3 ../../shared/row-tails/wire.py < shapes.txt > wire.out
python3 limits.py > limits.out
for r in 3 1; do python3 search.py $r; done > search.out
for a in "3 6096 3910" "3 6288 2990" "1 3904 1779"; do echo variant, blocks, calls $a; python3 merge_shape.py $a; done > merge_shape.out
{ for r in 3 1; do echo same circuits; HS=1 python3 pairs.py $r; done
  echo split merge; HS=1 ONE=2172 python3 pairs.py 3
  echo thin release; REL=3248 python3 pairs.py 3; REL=2048 python3 pairs.py 1
  for r in 3 1; do echo 128 bits a round; python3 pairs.py $r 128; done; } > pairs.out
python3 release_times.py > release_times.out
