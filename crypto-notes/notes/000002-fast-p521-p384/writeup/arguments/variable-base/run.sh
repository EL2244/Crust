#!/bin/sh
# usage: sh run.sh   writes out/
. "$(dirname "$0")/../../keep.sh"
for p in facts; do keep $p.txt python3 $p.py; done
