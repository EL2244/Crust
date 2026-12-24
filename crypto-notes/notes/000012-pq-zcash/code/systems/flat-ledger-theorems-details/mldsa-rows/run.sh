#!/bin/sh
# Writes the outputs of the three programs on the three sets.
set -e; cd "$(dirname "$0")"; for t in test_rows test_ball tables; do for s in 44 65 87; do python3 $t.py $s; done > $t.out; done
