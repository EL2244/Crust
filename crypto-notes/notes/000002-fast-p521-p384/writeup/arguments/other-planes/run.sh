#!/bin/sh
# usage: sh run.sh   writes out/; needs sympy
. "$(dirname "$0")/../../keep.sh"
for p in programs; do keep $p.txt python3 $p.py; done
