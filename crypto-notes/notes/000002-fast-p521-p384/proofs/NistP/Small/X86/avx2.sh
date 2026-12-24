#!/bin/bash
# avx2.sh: the bases of avx2384 and avx2521, their certificates and lanes (in the Lake directory, after Dump/dump.sh and text.py)
set -e; cd "$(dirname "$0")"; for f in avx2384 avx2521; do bash cut.sh $f 2 0 1 5 10 12 301; done
python3 avx2.py; rm *.fn.factors; bash stages.sh Avx2*/*.stages
