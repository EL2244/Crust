#!/bin/bash
# writes NAME.out beside each program
set -e
cd "$(dirname "$0")"
python3 learning_loop.py 120 > learning_loop.out
python3 hostile_steps.py 240 > hostile_steps.out
python3 designs_and_sums.py > designs_and_sums.out
