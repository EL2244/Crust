#!/bin/sh
# usage: sh run.sh   writes out/; rows.py needs numpy and scipy
. "$(dirname "$0")/../../keep.sh"
for p in doubles lanes rows; do keep $p.txt python3 $p.py; done
