#!/bin/bash
# build.sh GCRYPT_SRC GPG_ERROR_SRC x86|arm NAME
# env: CCN (gcc14, gcc15, clang22), OPT (library flags), LTO=1, MIX ("file:compiler:flags ..": files of cipher/ built by another compiler), DEFS (plug flags)
set -e
S=$(realpath $1); E=$(realpath $2); A=$3; NAME=$4; want $NAME $A || exit 0; P=$(dirname $(realpath $0)); W=${CMP:?}/build/gcrypt-build; C=$CMP/cc; CCN=${CCN:-gcc14}
export CC=$C/$CCN-$A CC_FOR_BUILD=gcc; OPT=${OPT:--O2}; H=; [ $A = arm ] && H=--host=aarch64-linux-gnu
I=$W/gpg-error-$A; mkdir -p $W
[ -f $I/lib/libgpg-error.a ] || (mkdir -p $I/b; cd "$I/b"; CC=$C/gcc14-$A CFLAGS="-O2 -fPIC -ffunction-sections" $E/configure $H --prefix=$I --enable-static --disable-shared --disable-nls --disable-doc --disable-tests --disable-languages --enable-install-gpg-error-config && make -j4 install) > $I.log 2>&1
D=$W/$A-$(echo $CCN $OPT $LTO | tr -c 'a-zA-Z0-9\n' _); F="$OPT -fPIC -ffunction-sections -fvisibility=hidden -fno-delete-null-pointer-checks"
[ -f $D/src/.libs/libgcrypt.a ] || (mkdir -p $D; cd "$D"; [ $A = x86 ] && H="--host=x86_64-linux-gnu --build=x86_64-pc-linux"
  PKG_CONFIG_LIBDIR=$I/lib/pkgconfig GPGRT_CONFIG=$I/bin/gpgrt-config CFLAGS="$OPT -fPIC -ffunction-sections" $S/configure $H --with-libgpg-error-prefix=$I --enable-static --disable-shared --disable-doc ${LTO:+--enable-ciphers=aes}
  M=(); [ -n "$LTO" ] && M=("CFLAGS=$F -flto -ffat-lto-objects")
  for d in compat mpi cipher random; do make -j4 -C $d "${M[@]}"; done; make -j4 -C src libgcrypt.la "${M[@]}") > $D.log 2>&1
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; mkdir $T/o; (cd "$T/o"; ar x $D/src/.libs/libgcrypt.a)
one(){ rm "$T/o/$2.o"; $C/$1-$A -DHAVE_CONFIG_H -I$D -I$D/src -I$S/src -I$S/cipher -I$D/mpi -I$S/mpi -I$I/include $F $3 -c $S/cipher/$2.c -o $T/$2.o; }
for m in $MIX; do IFS=: read f c o <<< "$m"; one $c $f "$o"; done
if [ -n "$LTO" ]; then case $CCN in clang*) X="--ld-path=$C/llvm/ld.lld";; *) X="-flto=4 -flinker-output=nolto-rel";; esac
  $CC $F -flto $X -r -nostdlib -o $T/all.o $T/o/*.o; else ar rcs $T/all.a $T/o/*.o; fi
CFLAGS="$OPT $DEFS -I$D/src -I$I/include" plug-link $NAME $A $P/plug.c $T/*.[oa] $I/lib/libgpg-error.a
