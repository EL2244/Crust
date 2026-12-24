#!/bin/sh
set -e
cd "$(dirname "$0")"
g++ -O2 -std=c++17 sample_toy.cpp -o sample_toy
while read a; do ./sample_toy $a; done < sample_jobs.txt
