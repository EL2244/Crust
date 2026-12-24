#!/bin/sh
cd "$(dirname "$0")" && clang -O3 -march=native -mprefer-vector-width=512 -ffp-contract=off -w -fPIC -shared short_read.c -o libshort.so -lm -lpthread && sh ../private-read/build.sh
