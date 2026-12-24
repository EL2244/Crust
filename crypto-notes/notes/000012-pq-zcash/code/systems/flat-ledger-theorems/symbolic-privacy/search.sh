#!/bin/sh
# Random hostile scripts under the rules, with and without soundness of proofs.
set -e
cd "$(dirname "$0")"
export PYTHONHASHSEED=0
python3 run.py 6000 steps=240 halt=1
python3 run.py 2500 steps=200 uns=1 s0=6000
