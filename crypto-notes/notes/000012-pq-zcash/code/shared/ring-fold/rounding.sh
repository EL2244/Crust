#!/bin/sh
# prints rounding.out
cd "$(dirname "$0")" || exit
trap 'rm -f rounding_test2 rounding_test1' EXIT
for limb in 2 1; do
  g++ -O3 -march=native -std=gnu++17 -w -DQQ=68719476389ULL -DNR=2 -DLOGN=11 -DKAPPA=8 -DLIMB=$limb rounding_test.cpp -o rounding_test$limb || exit
done
python3 rounding_bound.py || exit
for limb in 2 1; do
  ./rounding_test$limb || exit
done
