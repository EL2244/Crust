#!/bin/sh
# tables, certificates, signer, table checks and a short run; 'build.sh runs' adds the long runs
set -e; cd "$(dirname "$0")"; mkdir -p build
CC="gcc -O3 -march=native -Wall -Wextra"
for s in full small; do python3 tables.py $s > table_$s.h 2> tables_$s.out; $CC -DSET='"table_'$s'.h"' signer.c -o build/$s -lm; done
python3 key_law.py > key_law.out
python3 sizes.py > sizes.out
python3 alternatives.py > alternatives.out
python3 bounds.py > bounds.out
{ build/full cells; build/full 0.7192:0.7886; build/full lines; build/full broken; } > checks.out
build/full 1 20 10 0 1464
if [ "$1" = runs ]; then python3 runs.py > runs.out; fi
