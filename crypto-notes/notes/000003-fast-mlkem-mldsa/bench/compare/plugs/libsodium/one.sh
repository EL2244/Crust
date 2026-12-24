#!/bin/bash
# one.sh SRC NAME ARCH COMPILER "CFLAGS" ["CONFIGURE OPTIONS"]; CFLAGS - keeps the library's default (-O3 and its hardening flags)
set -e; SRC=$1 NAME=$2 A=$3 C=$4 FL=$5; want $NAME $A || exit 0; H=$(dirname $(realpath $0)); export CC=$CMP/cc/$C-$A
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT; cd "$D"; [ $A = x86 ] && T=x86_64-linux-gnu || T=aarch64-linux-gnu
[ "$FL" = - ] && FL="-O3"
[ -n "$LTO" ] && { FL="$FL -flto"; export LDFLAGS=--ld-path=$CMP/cc/llvm/ld.lld; }   # LTO=1, clang only
CFLAGS="$FL -ffunction-sections" $SRC/configure --host=$T --disable-shared --enable-static --with-pic $6 > log 2>&1 || { tail -20 log; exit 1; }
make -j4 -C src > log 2>&1 || { tail -20 log; exit 1; }
I="-I$SRC/src/libsodium/include -I$D/src/libsodium/include -I$D/src/libsodium/include/sodium -I$SRC/src/libsodium/include/sodium"; unset LDFLAGS
if [ -n "$LTO" ]; then $CC $FL -fPIC $I -B$CMP/cc/llvm -fuse-ld=lld -Wl,--lto-O3,-mllvm,-function-sections -r -nostdlib -o all.o $H/plug.c $(find src -name '*.o'); plug-link $NAME $A all.o
else CFLAGS="$I" plug-link $NAME $A $H/plug.c $D/src/libsodium/.libs/libsodium.a; fi
 grep '^CFLAGS =' Makefile
