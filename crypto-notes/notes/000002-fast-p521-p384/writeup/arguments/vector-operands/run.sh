#!/bin/sh
# usage: sh run.sh   writes out/; squares.py needs numpy and scipy
. "$(dirname "$0")/../../keep.sh"
for p in eleven eighteen fold384 starts384 squares; do keep $p.txt python3 $p.py; done
