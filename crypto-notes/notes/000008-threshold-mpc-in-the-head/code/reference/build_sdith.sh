#!/bin/sh
# Builds verify.c against the SDitH 3.0 reference code, in a temporary directory.
# Usage: build_sdith.sh TREE SET OUT, with SET as in schemes/sdith.py (sdith-fast, ...)
set -eu
tree=$1
table=CAT1_$(echo "${2#sdith-}" | tr a-z- A-Z_)_PARAMETERS
here=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cmake -S "$tree" -B "$build" -DBUILD_TESTING=OFF -DBUILD_KATS=OFF > /dev/null
cmake --build "$build" --target vole > /dev/null
cc -O2 -DSDITH_SET="$table" -I "$tree/src" "$here/verify.c" \
    "$build/libvole.a" "$build"/lib/*/*.a -lm -o "$3"
