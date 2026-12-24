#!/bin/bash
# build.sh OUT [GEN] [CFLAGS]: lib.so (entries and procedures), coord.so for world.py, and core.so, thaw.so for stage.py, from the printed code (CORE, BATCHCOORD: the prints of the coordinator and of its code for batches)
set -e; H=$(cd "$(dirname "$0")" && pwd); G=${2:-$H/../gen}; R=${CORE:-$H/../gen-phase}; mkdir -p $1; cp -r $G/c $G/rust $1/; touch $1/inplace; F="-O2 -w -fPIC"
${CC:-gcc} ${3:--O2} -w -fPIC -shared -I$1/c $H/lib.c -o $1/lib.so; gcc $F -I$R -c $H/../caller/core.c -o $1/core.o; gcc -shared $1/core.o -o $1/core.so
gcc $F -I${BATCHCOORD:-$H/../gen-batch} -c $H/../caller/batchcoord.c -o $1/batchcoord.o
gcc $F -fopenmp -shared -I$1/c -I$H/../caller $H/thaw.c $1/core.o $1/batchcoord.o -o $1/thaw.so; gcc $F -fopenmp -shared -I$1/c $H/../caller/coord.c $1/core.o $1/batchcoord.o -o $1/coord.so
