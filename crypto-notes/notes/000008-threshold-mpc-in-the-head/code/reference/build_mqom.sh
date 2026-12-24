#!/bin/sh
# Builds verify.c against the MQOM 3.0 reference code, in a temporary copy of its tree. If OUT ends
# in .so, it builds a shared library of that code and coins.c.
# Usage: build_mqom.sh TREE SET OUT, with SET as in schemes/mqom.py (mqom-gf16-fast-ct, ...)
set -eu
tree=$1
variant=cat1_$(echo "${2#mqom-}" | tr - _)
here=$(cd "$(dirname "$0")" && pwd)
out=$(cd "$(dirname "$3")" && pwd)/$(basename "$3")
case $out in
    *.so) ours="-shared $here/coins.c" ;;
    *) ours=$here/verify.c ;;
esac
copy=$(mktemp -d)
trap 'rm -rf "$copy"' EXIT
cp -R "$tree"/. "$copy"
printf 'ours: libhash $(OBJS)\n\t$(CC) $(CFLAGS) %s $(OBJS) $(LIB_HASH) -o %s\n' "$ours" "$out" > "$copy/ours.mk"
make -s -C "$copy" -f Makefile -f ours.mk MQOM3_VARIANT="$variant" CC='cc -fPIC' ours > /dev/null
