#!/bin/bash
# build.sh OUT [GEN] [CFLAGS]: lib.so (entries and procedures) and coord.so for world.py, from the printed code
set -e; H=$(cd "$(dirname "$0")" && pwd); G=${2:-$H/../gen}; mkdir -p $1; cp -r $G/c $G/rust $1/; touch $1/inplace
${CC:-gcc} ${3:--O2} -w -fPIC -shared -I$1/c $H/lib.c -o $1/lib.so; gcc -O2 -fopenmp -w -fPIC -shared -I$1/c $H/../caller/coord.c -o $1/coord.so
