#!/bin/bash
# build.sh SRC NAME TARGET..   SRC: unpacked OpenSSL source.  NAME: openssl, openssl35, openssl-evp, openssl-shipped (TARGET x86, arm) or openssl-tuned (TARGET: a CPU)
set -eo pipefail; S=$(realpath $1); N=$2; shift 2; P=$(dirname $(realpath $0))
for t in "$@"; do a=$t; o=$N; c=clang22; F=; D=; KEM=; KC=
  case $N in
    *-shipped) c=gcc14; D="-DPQ_EVP=1 -DPCT=1";;
    *-evp) D="-DPQ_EVP=1 -DPCT=1";;
    *-tuned) o=$N.$t; m=$t; case $t in neoverse*) a=arm; F=-mcpu=$m;; *) a=x86; F=-march=$m;; esac
      case $t in graniterapids|emeraldrapids|sapphirerapids|icelake-server) KEM=-mprefer-vector-width=512;; esac
      case $t in neoverse-v2|neoverse-n1) KC=gcc15;; znver1) KC=gcc14;; esac;;
  esac
  T=linux-x86_64; X=; [ $a = arm ] && T=linux-aarch64 X=aarch64-linux-gnu-
  B=${CMP:?}/build/$o-$a; rm -rf "${B:?}"; mkdir -p "$B"; cd "$B"; export CC=$CMP/cc/$c-$a
  AR=${X}ar RANLIB=${X}ranlib perl $S/Configure $T no-shared no-module no-dso no-tests no-apps no-docs no-autoload-config -fPIC -ffunction-sections $F > log
  make -j${J:-8} build_generated >> log 2>&1; C=$(sed -n 's/^CFLAGS=//p' Makefile)
  [ -z "$KEM" ] || make CFLAGS="$C $KEM" crypto/ml_kem/libcrypto-lib-ml_kem.o >> log 2>&1
  [ -z "$KC" ] || make CC=$CMP/cc/$KC-$a CNF_CFLAGS="$(sed -n 's/^CNF_CFLAGS=//p' Makefile | sed 's/-Qunused-arguments//')" crypto/ml_kem/libcrypto-lib-ml_kem.o >> log 2>&1
  make -j${J:-8} libcrypto.a >> log 2>&1
  CFLAGS="-I$B/include -I$S/include $D $F" plug-link $o $a $P/plug.c $B/libcrypto.a | tail -n +2
done
