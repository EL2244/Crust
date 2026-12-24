#!/bin/sh
# usage: sh run.sh   writes out/
. "$(dirname "$0")/../../keep.sh"
python3 counted.py "$B"; export COUNTED=$B/counted.so
for p in recoder chains triplings batches paths; do keep $p.txt python3 $p.py; done
