#!/bin/bash
# all.sh GCRYPT_SRC GPG_ERROR_SRC : every build
B="$(dirname $(realpath $0))/build.sh $1 $2"
for a in x86 arm; do $B $a gcrypt; DEFS=-DSHIPPED $B $a gcrypt-shipped; done
t(){ m=$1; shift; for x in "$@"; do a=x86; o=-march; case $x in neoverse*) a=arm; o=-mcpu;; esac; n=$x; CCN=gcc15 LTO=1 OPT="-O3 $o=$n" MIX="${m//CPU/$n}" $B $a gcrypt-tuned.$x; done; }
t "kyber:clang22:-mprefer-vector-width=512 dilithium:clang22:-mprefer-vector-width=512" graniterapids emeraldrapids sapphirerapids icelake-server cascadelake
t "kyber:clang22: dilithium:clang22:" znver5 znver4 znver3 znver2 znver1
t "kyber:clang22:-mcpu=CPU+nosve dilithium:clang22: keccak:clang22:" neoverse-v2 neoverse-v1
t "kyber:clang22: keccak:clang22:" neoverse-n1
