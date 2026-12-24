#!/bin/bash
# one.sh TREE NAME ARCH COMPILER "FLAGS" KECCAK [nolto]
#   TREE the unpacked release; KECCAK auto (the library's default for FLAGS), none, or a comma list of headers under src/fips202/native
# Each parameter set is built on its own (no multi-level build), with -O3 -flto as in the project's benchmarks.
set -e; T=$1/mldsa NAME=$2 A=$3 C=$4 FL=$5 KX=$6; want $NAME $A || exit 0; H=$(dirname $(realpath $0)); export CC=$CMP/cc/$C-$A
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT; [ $A = x86 ] && N=x86_64 OC=objcopy || N=aarch64 OC=aarch64-linux-gnu-objcopy
F="-O3 -fomit-frame-pointer -fPIC -ffunction-sections -fvisibility=hidden $FL $XF -I$T -I$T/src -DMLD_CONFIG_NAMESPACE_PREFIX=mldsa -DMLD_CONFIG_USE_NATIVE_BACKEND_ARITH -DMLD_CONFIG_USE_NATIVE_BACKEND_FIPS202 -DMLD_CONFIG_NO_RANDOMIZED_API"
if [ $KX != auto ]; then for h in ${KX//,/ }; do [ $h = none ] || echo "#include \"fips202/native/$h\""; done > $D/kx.h; F="$F -DMLD_CONFIG_FIPS202_BACKEND_FILE=<kx.h> -I$D"; fi
R=; if [ -z "$7" ]; then F="$F -flto"; case $C in gcc*) F="$F -ffat-lto-objects"; R="-flinker-output=nolto-rel -flto-partition=one";; *) R="-B$CMP/cc/llvm -fuse-ld=lld -Wl,--lto-O3,-mllvm,-function-sections";; esac; fi
for L in 44 65 87; do
  mkdir $D/$L; i=0
  for s in $T/src/*.c $T/src/fips202/*.c $T/src/native/$N/src/*.[cS] $T/src/fips202/native/$N/src/*.[cS]; do i=$((i+1)); echo "$CC $F -DMLD_CONFIG_PARAMETER_SET=$L -c -o $D/$L/$i.o $s"; done | sed "s/<kx.h>/'<kx.h>'/" | xargs -P4 -d'\n' -n1 sh -c
  $CC $F -fvisibility=default -DMLD_CONFIG_PARAMETER_SET=$L -DL$L -c -o $D/$L/plug.o $H/plug.c
  $CC $F $R -r -nostdlib -o $D/$L.o $D/$L/*.o
  $OC -w -L 'mldsa_*' -L 'sha3_*' $D/$L.o
done
plug-link $NAME $A $D/*.o
