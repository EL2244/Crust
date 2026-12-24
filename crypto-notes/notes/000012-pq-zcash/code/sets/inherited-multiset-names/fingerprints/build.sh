#!/bin/sh
cd "$(dirname "$0")" || exit 1
gcc -O3 -march=native paths.c -o paths -lm
