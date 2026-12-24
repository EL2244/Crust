#!/bin/sh
# Builds pcp, runs its tests and one period at each full parameter set. Times go to standard error.
set -e
cd "$(dirname "$0")"
python3 params.py --header > params.h
${CXX:-g++} -std=gnu++20 -O3 -march=native -mprefer-vector-width=512 pcp.cpp -o pcp -lquadmath
./pcp test
./pcp run one
./pcp run packed
