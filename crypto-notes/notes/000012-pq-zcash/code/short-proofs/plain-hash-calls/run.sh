#!/bin/sh
# all counts of this folder, in about four minutes
set -e
cd "$(dirname "$0")"
python3 figures.py > figures.out
python3 calls.py > calls.out
python3 nullifier.py > nullifier.out
for v in 3 1; do python3 shapes.py $v; done > shapes.out
python3 sizes.py < shapes.out > sizes.out
python3 ../proof-codecs-split-merge/rounds.py < shapes.out > rounds.out
