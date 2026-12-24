#!/bin/bash
# parts.sh MOULIN BUILD OUT: parts.c on both programs. BUILD: that of binary/Makefile.
set -e; K=$(dirname "$(realpath "$0")"); M=$1; B=$(realpath "$2"); mkdir "$3"; cd "$3"; I=$M/binary/gen/$([ $(uname -m) = aarch64 ] && echo a64 || echo x64); C="gcc -std=gnu99 -O1 -w -I$M/caller $K/parts.c $([ -e $B/core.o ] && echo -DQUORUM || :)"
$C -DPARTY -idirafter $B/names -idirafter $I $B/{glue,image,checks,tests}.o -o party
if [ -e $B/core.o ]; then $C $B/{coord,core,phase,batchcoord,batch}.o -fopenmp -o coord; else $C $B/{coord,image}.o -fopenmp -o coord; fi
$C -DGLUE -I$M/gen/c -o glue; ./party; ./coord; ./glue
