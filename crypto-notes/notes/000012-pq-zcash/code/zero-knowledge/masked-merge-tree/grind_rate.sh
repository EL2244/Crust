#!/bin/bash
# grind_rate.sh : builds and runs grind_rate.cpp three times on one core
cd "$(dirname "$0")" || exit; grep -m1 'model name' /proc/cpuinfo; T=$(mktemp -d) || exit; trap 'rm -r "$T"' EXIT; g++ -O2 -march=native grind_rate.cpp -o "$T/g" || exit; for i in 1 2 3; do "$T/g" || exit; done
