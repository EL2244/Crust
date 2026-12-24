#!/bin/sh
set -e
cd "$(dirname "$0")"
g++ -O2 -std=c++17 staggered_toy.cpp -o staggered_toy
while read a; do ./staggered_toy $a; done < toy_jobs.txt
