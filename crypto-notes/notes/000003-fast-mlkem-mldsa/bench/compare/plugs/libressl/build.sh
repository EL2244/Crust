#!/bin/bash
# build.sh LIBRESSL_SRC     NAME, CCN, OPT may be set.
set -e
H=$(cd "$(dirname "$0")" && pwd); S=$(realpath "$1"); : ${NAME:=libressl} ${CCN:=gcc15} ${OPT:=-O3} ${J:=4}
for a in ${ARCHS:-x86 arm}; do
  CC=$CMP/cc/$CCN-$a; T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
  (cd "$T"; $S/configure --host=$([ $a = arm ] && echo aarch64 || echo x86_64)-linux-gnu --disable-shared --with-pic --disable-hardening --disable-tests CC=$CC CFLAGS="$OPT -fPIC -ffunction-sections" >/dev/null
   make -s -C include >/dev/null; make -s -j$J -C crypto >/dev/null 2>&1)
  CC=$CC CFLAGS="-I$T/include -I$S/include" plug-link $NAME $a $H/plug.c $T/crypto/.libs/libcrypto.a
  rm -rf "${T:?}"
done
