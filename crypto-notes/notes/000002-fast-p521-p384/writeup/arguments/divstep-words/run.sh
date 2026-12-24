#!/bin/sh
# usage: sh run.sh   writes out/; needs g++
. "$(dirname "$0")/../../keep.sh"
g++ -O2 -o $B/sizes sizes.cpp
sizes() { for k in 2 3 4 5 6 7 8; do for h in $((k - 1)) $k $((k + 1)) $((k + 2)); do $B/sizes 13 $k $h; done; done; }
keep sizes.txt sizes
keep words.txt python3 words.py
