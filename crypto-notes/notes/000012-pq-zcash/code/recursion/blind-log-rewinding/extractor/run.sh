#!/bin/sh
set -e
cd "$(dirname "$0")"
g++ -std=c++17 -O2 extractor.cpp -o extractor
while read -r line; do ./extractor $line; done < cases.txt
