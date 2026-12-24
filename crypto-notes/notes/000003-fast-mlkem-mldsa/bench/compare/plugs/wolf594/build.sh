#!/bin/bash
# build.sh SRC [VARIANT..]   SRC: the unpacked release (./autogen.sh is run if needed).  No variant: all that variants.txt lists.
# variants.txt: NAME|ARCH|COMPILER|KIND (fast or distro)|configure options|CFLAGS|CCASFLAGS|plug flags
set -eo pipefail
SRC=$(realpath $1); shift; D=$(dirname $(realpath $0)); W=$CMP/build/wolfssl-build; J=${J:-8}
[ -f $SRC/configure ] || (cd "$SRC" && ./autogen.sh)
BASE="--enable-cryptonly --enable-static --disable-shared --disable-examples --disable-crypttests --disable-rsa --disable-dh"
FAST="$BASE --enable-mlkem=yes,cache-a --enable-mldsa"
FASTD="-DWC_DILITHIUM_CACHE_MATRIX_A -DWC_DILITHIUM_CACHE_PRIV_VECTORS -DWC_DILITHIUM_CACHE_PUB_VECTORS"
DISTRO="--enable-distro --enable-ech --enable-hpke --enable-jni --enable-jobserver=no --enable-memcached --enable-quic --enable-qt --enable-pkcs11 --enable-writedup --disable-asm --disable-crl-monitor --disable-examples --disable-crypttests"
part(){ # plug flags, output: one object with only the plug's symbols left global
  $CC -O2 $cf $pf $1 -w -I. -I$SRC -c -o plug.o $D/plug.c
  ${P}nm plug.o | awk '$2=="T"{print $3}' > keep
  ${P}ld -r --unique=.text --unique=.rodata --unique=.data -o all.o plug.o src/.libs/libwolfssl.a; ${P}objcopy --keep-global-symbols=keep all.o $2; }
one(){ IFS='|' read -r name arch cc kind conf cf caf pf <<<"$1"; want $name $arch || return 0
  host=x86_64-linux-gnu; P=; [ $arch = arm ] && { host=aarch64-linux-gnu; P=aarch64-linux-gnu-; }
  case $kind in fast) conf="$FAST $conf"; cf="$cf $FASTD";; *) conf="$DISTRO $conf";; esac
  cf="$cf -fPIC -ffunction-sections -fdata-sections"
  b=$W/$name-$arch; rm -rf "${b:?}"; mkdir -p "$b"; ( cd "$b"; CC=$CMP/cc/$cc-$arch
    $SRC/configure --host=$host $conf --with-pic CC=$CC CCAS=$CMP/cc/gcc14-$arch CFLAGS="$cf -Wno-error" CCASFLAGS="$caf -fPIC" > configure.log 2>&1
    make -j$J src/libwolfssl.la > make.log 2>&1
    part "" part.o; part -DKEM_SEED_ONLY seed.o )
  plug-link $name $arch $b/part.o | tail -n +2
  case $name in *-tuned*) plug-link ${name/-tuned/-seed} $arch $b/seed.o | tail -n +2;; esac
}
grep -v '^#' ${V:-$D/variants.txt} | while read -r l; do n=${l%%|*}; [ $# = 0 ] || [[ " $* " == *" $n "* ]] || continue; one "$l" </dev/null; done
