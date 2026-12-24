#!/bin/sh
# usage: sh run.sh   writes out/
. "$(dirname "$0")/../../keep.sh"
for p in catalogue trees orders weights; do keep $p.txt python3 $p.py; done
