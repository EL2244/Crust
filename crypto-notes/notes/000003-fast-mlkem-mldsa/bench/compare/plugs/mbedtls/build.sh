#!/bin/bash
# build.sh SRC x86|arm [NAME]   SRC: the unpacked Mbed TLS 4.2.0 tree with its submodules.  CCN, OPT, CFG and PLUGFLAGS override the choices.
set -e; S=$(realpath $1)/tf-psa-crypto; A=$2; N=${3:-mbedtls}; H=$(dirname $(realpath $0))
CCN=${CCN:-clang22}; OPT=${OPT:--O3}; CFG=${CFG:-$H/user_config.h}; export CC=$CMP/cc/$CCN-$A
O=${CMP:?}/build/$N-$A; rm -rf "${O:?}"; mkdir -p "$O"; cd "$O"
X=; [ $A = arm ] && X="-DCMAKE_SYSTEM_NAME=Linux -DCMAKE_SYSTEM_PROCESSOR=aarch64"
cmake $S $X -DCMAKE_BUILD_TYPE=None -DCMAKE_C_FLAGS="$OPT -fPIC -ffunction-sections" -DENABLE_TESTING=OFF -DENABLE_PROGRAMS=OFF -DTF_PSA_CRYPTO_FATAL_WARNINGS=OFF -DTF_PSA_CRYPTO_USER_CONFIG_FILE=$CFG > cmake.log
make -j${J:-4} tfpsacrypto > make.log
L=$(find $O -name libtfpsacrypto.a | head -1)
if [ $A = arm ]; then   # gcc 14 compiles the ML-DSA file faster on Arm
  mkdir g; (cd g; CC=$CMP/cc/gcc14-arm cmake $S $X -DCMAKE_BUILD_TYPE=None -DCMAKE_C_FLAGS="$OPT -fPIC -ffunction-sections" -DENABLE_TESTING=OFF -DENABLE_PROGRAMS=OFF -DTF_PSA_CRYPTO_FATAL_WARNINGS=OFF -DTF_PSA_CRYPTO_USER_CONFIG_FILE=$CFG > cmake.log; make pqcp > make.log)
  aarch64-linux-gnu-ar r $L $(find g -name wrap_mldsa_native.c.o)
fi
CFLAGS="-I$S/include -I$S/drivers/builtin/include -I$S/drivers/pqcp/include -I$S/drivers/pqcp/src -I$S/drivers/everest/include -DTF_PSA_CRYPTO_USER_CONFIG_FILE='\"$CFG\"' $PLUGFLAGS" plug-link $N $A $H/plug.c $L
