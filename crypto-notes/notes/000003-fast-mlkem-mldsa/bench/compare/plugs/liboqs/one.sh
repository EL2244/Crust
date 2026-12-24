#!/bin/bash
# one.sh SRC NAME ARCH COMPILER DIST CPU SSL [LTO]
#   COMPILER gcc14|gcc15|clang22; DIST ON|OFF (OQS_DIST_BUILD); CPU a -march/-mcpu name or -; SSL no | mem (OpenSSL on, liboqs's SHA-3) | sha3 (OpenSSL's SHA-3)
#   OSSL=dir holds ARCH/{include,lib}: a static OpenSSL.  XF= more C flags. PART=file (with LTO) writes the object and links nothing.
set -e; SRC=$1 NAME=$2 A=$3 C=$4 DIST=$5 CPU=$6 SSL=$7 LTO=$8; want $NAME $A || exit 0; H=$(dirname $(realpath $0)); export CC=$CMP/cc/$C-$A
D=$CMP/build/liboqs-$NAME-$A; rm -rf "${D:?}"; mkdir -p $D
[ $A = x86 ] && P=x86_64 M=-march || P=aarch64 M=-mcpu
F="-ffunction-sections $XF"; O=
if [ $CPU != - ]; then
  if [ $DIST = ON ]; then F="$F $M=$CPU"; else O="-DOQS_OPT_TARGET=$CPU"
    # what the library's own detection would set on that CPU
    T=$($CC $M=$CPU -dM -E - </dev/null)
    for p in ADX:ADX AES:AES AVX:AVX AVX2:AVX2 AVX512F:AVX512 VPCLMULQDQ:VPCLMULQDQ BMI:BMI1 BMI2:BMI2 FMA:FMA PCLMUL:PCLMULQDQ POPCNT:POPCNT SSE:SSE SSE2:SSE2 SSE3:SSE3; do grep -q "define __${p%:*}__ " <<<"$T" && O="$O -DOQS_USE_${p#*:}_INSTRUCTIONS=ON"; done
    for p in FEATURE_AES:AES FEATURE_SHA2:SHA2 FEATURE_SHA3:SHA3 NEON:NEON; do grep -q "define __ARM_${p%:*} " <<<"$T" && O="$O -DOQS_USE_ARM_${p#*:}_INSTRUCTIONS=ON"; done
  fi
fi
if [ -n "$LTO" ]; then F="$F -flto"; case $C in gcc*) F="$F -ffat-lto-objects";; *) XO="$XO -DCMAKE_EXE_LINKER_FLAGS=--ld-path=$CMP/cc/llvm/ld.lld";; esac; fi
case $SSL in no) O="$O -DOQS_USE_OPENSSL=OFF";; mem) O="$O -DOQS_USE_OPENSSL=ON";; sha3) O="$O -DOQS_USE_OPENSSL=ON -DOQS_USE_SHA3_OPENSSL=ON";; esac
L=; [ $SSL = no ] || { L=$OSSL/$A/lib/libcrypto.a; O="$O -DOPENSSL_ROOT_DIR=$OSSL/$A -DOPENSSL_INCLUDE_DIR=$OSSL/$A/include -DOPENSSL_CRYPTO_LIBRARY=$L"; }
cmake -S $SRC -B $D -GNinja -DCMAKE_SYSTEM_NAME=Linux -DCMAKE_SYSTEM_PROCESSOR=$P -DCMAKE_C_COMPILER=$CC -DCMAKE_ASM_COMPILER=$CC -DCMAKE_BUILD_TYPE=Release -DBUILD_SHARED_LIBS=OFF -DOQS_BUILD_ONLY_LIB=ON \
  -DOQS_DIST_BUILD=$DIST -DOQS_MINIMAL_BUILD="KEM_ml_kem_512;KEM_ml_kem_768;KEM_ml_kem_1024;SIG_ml_dsa_44;SIG_ml_dsa_65;SIG_ml_dsa_87" -DCMAKE_C_FLAGS="$F" $O $XO > $D/log 2>&1 || { tail -30 $D/log; exit 1; }
if [ -n "$LTO" ]; then   # one relocatable object after link-time optimisation, so that every layout links the same code
  ninja -C $D -k0 > $D/log2 2>&1 || true
  case $C in gcc*) R="-flinker-output=nolto-rel -flto-partition=one";; *) R="-B$CMP/cc/llvm -fuse-ld=lld -Wl,--lto-O3,-mllvm,-function-sections";; esac
  [ $CPU = - ] || R="$R $M=$CPU"
  $CC -O3 -fPIC $F $R -I$D/include -fvisibility=default -r -nostdlib -o $D/all.o $H/plug.c $(find $D/src -name '*.o' | grep -v /internal.dir/)
  if [ -n "$PART" ]; then $P-linux-gnu-objcopy -w -L 'OQS_*' -L 'oqs_*' -L 'PQCP_*' -L 'pqcrystals_*' -L 'Keccak*' -L 'sha*' -L 'SHA*' -L 'keccak*' -L 'aes*' $D/all.o $PART; else plug-link $NAME $A $D/all.o $L; fi
else
  ninja -C $D > $D/log2 2>&1 || { tail -30 $D/log2; exit 1; }
  CFLAGS="-I$D/include" plug-link $NAME $A $H/plug.c $D/lib/liboqs.a $L
fi
rm -rf "${D:?}"
