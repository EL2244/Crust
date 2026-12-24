#!/bin/sh
# Builds the two programs, runs their tests and computes the figures. With "time", prints median times instead.
set -e
cd "$(dirname "$0")"
mkdir -p bin
for p in shake aes; do ${CXX:-clang++} -std=c++20 -O2 -march=native -Ilib $p/main.cpp -o bin/$p; done
if [ "$1" = time ]; then bin/shake time; bin/aes time; exit; fi
bin/shake > shake.out
bin/aes > aes.out
python3 figures.py > figures.out
