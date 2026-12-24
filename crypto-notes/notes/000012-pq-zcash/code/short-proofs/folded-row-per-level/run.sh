#!/bin/sh
# rounds and wire lengths of the shapes in shapes.txt
set -e
cd "$(dirname "$0")"
for p in tail_rounds wire; do python3 ../../shared/row-tails/$p.py < shapes.txt > $p.out; done
