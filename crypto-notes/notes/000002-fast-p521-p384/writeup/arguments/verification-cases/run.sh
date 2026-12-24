#!/bin/sh
# usage: sh run.sh   writes out/
. "$(dirname "$0")/../../keep.sh"
keep cases.txt python3 cases.py
python3 ../verification-counts/counted.py "$B"; export COUNTED=$B/counted.so
keep shares.txt python3 shares.py
