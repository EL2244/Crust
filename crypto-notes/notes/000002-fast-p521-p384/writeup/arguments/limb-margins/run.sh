#!/bin/sh
# usage: sh run.sh   writes out/; needs g++, numpy and scipy
. "$(dirname "$0")/../../keep.sh"
for p in multiple binade; do keep $p.txt python3 $p.py; done
g++ -O2 -o $B/random random.cpp
keep random.txt $B/random 30
