#!/bin/bash
# build.sh SRC: the assembly as committed (x86-64 only)
set -e; H=$(dirname $(realpath $0)); want formosa x86 || exit 0; export CC=$CMP/cc/gcc14-x86; D=$(mktemp -d)
for s in $1/asm/ml{kem,dsa}/avx2/*.s; do $CC -c -o $D/$(basename $s .s).o $s; done
CFLAGS="-I$1/src/include $XF" plug-link formosa x86 $H/plug.c $D/*.o; rm -rf "${D:?}"
