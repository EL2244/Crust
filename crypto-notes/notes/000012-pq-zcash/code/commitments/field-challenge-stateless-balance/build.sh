#!/bin/sh
cd "$(dirname "$0")" || exit
gcc -O3 -shared -fPIC integer_core.c -o integer_core.so
