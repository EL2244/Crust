#!/bin/bash
# mulx.sh: the bases of mulx384 and mulx521, their certificates and lanes (in the Lake directory, after Dump/dump.sh and text.py)
set -e; cd "$(dirname "$0")"; for f in mulx384 mulx521; do bash cut.sh $f 2 0 1 5 10 12 301; done
python3 mulx.py; bash stages.sh mulx*.stages
