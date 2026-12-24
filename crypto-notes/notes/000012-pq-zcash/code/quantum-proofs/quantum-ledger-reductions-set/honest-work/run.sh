#!/bin/bash
# bash run.sh : rewrites honest_work.out and bounds.out from count.out, count_block.out and the data files in shared/flat-oracles
set -e; cd "$(dirname "$0")"; for p in honest_work bounds; do python3 $p.py > $p.out; done
