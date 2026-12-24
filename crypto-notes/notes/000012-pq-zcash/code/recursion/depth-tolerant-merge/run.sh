#!/bin/sh
# builds everything, makes the leaves, and rewrites the .out files; it stops at the first failure
cd "$(dirname "$0")"
set -e
sh build.sh
[ -f leaves/4095 ] || sh leaves.sh
for p in bounds margins hiding seal_params; do python3 $p.py > $p.out; done
for p in leaf_test seal_test node_test program_test; do bin/$p > $p.out 2> /dev/null; done
sh graphs.sh
