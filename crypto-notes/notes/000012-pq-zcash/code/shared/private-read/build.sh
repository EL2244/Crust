#!/bin/sh
cd "$(dirname "$0")" && clang -O3 -march=native -ffp-contract=off -w -fPIC -shared read.c -o libread.so -lm -lpthread
