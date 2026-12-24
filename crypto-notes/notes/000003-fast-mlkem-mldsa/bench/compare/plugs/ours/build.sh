#!/bin/bash
# build.sh CODE: the library of this note, as its Makefile builds it
set -e
make -s -j$J -C $1 OUT=$CMP/build/ours
CFLAGS=-I$1/include plug-link ours $CMP_ARCH plug.c $CMP/build/ours/libfastpq.a
