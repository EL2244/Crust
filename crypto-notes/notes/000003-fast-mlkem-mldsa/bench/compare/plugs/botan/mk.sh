#!/bin/bash
# mk.sh SRC NAME x86|arm CC MODE [FLAGS..] : one build. CC gcc14|gcc15|clang22; MODE amal (minimized, amalgamation) | plain (minimized) | lto (minimized, -flto, into one object) | shipped (default configuration)
# KNS=1 (plain, lto): the scalar Keccak files are compiled with -fno-slp-vectorize and outside LTO.
# PART=dsa|rest stops at part.o and the archive (a build with ML-DSA by another compiler; its namespace is renamed so that both link).
# DROP=module,.. leaves CPU-specific modules out.
set -e; S=$1 N=$2 A=$3 C=$4 M=$5; shift 5; want ${N%.[dr]} $A || exit 0; F="$*"; P=$(dirname $(readlink -f $0)); W=$PWD/b-$N-$A; rm -rf "${W:?}"; mkdir -p "$W"; cd "$W"
case $C in gcc*) cc=gcc X=$CMP/cc/g++$(echo $C | cut -c4-)-$A;; *) cc=clang X=$CMP/cc/clang22++-$A;; esac
mods=ml_kem,ml_dsa,sha2_64,system_rng,cpuid
[ $A = x86 ] && cpu=x86_64 mods=$mods,sha2_64_avx2,sha2_64_avx512,sha2_64_x86,keccak_perm_avx512,keccak_perm_bmi2 || { cpu=aarch64 mods=$mods,sha2_64_armv8; }
for d in $(echo $DROP | tr , ' '); do mods=$(echo $mods | sed "s/,$d//"); done
O="--minimized-build --enable-modules=$mods --without-stack-protector"; D=
case $M in amal) O="$O --amalgamation";; shipped) O=;; lto) F="$F -flto";; esac
[ "$PART" = dsa ] && F="$F -DBotan=BotanDsa" D=-DONLY_DSA; [ "$PART" = rest ] && D=-DNO_DSA
python3 $S/configure.py --quiet --os=linux --cpu=$cpu --cc=$cc --cc-bin=$X --disable-shared-library --build-targets=static --without-documentation $O --extra-cxxflags="-fPIC -ffunction-sections $F" >cfg.log
make -j4 libs >make.log 2>&1
if [ -n "$KNS" ]; then grep -E ' -c .*keccak_perm(_bmi2)?\.cpp' make.log | sed 's/ -c / -fno-slp-vectorize -fno-lto -c /' | bash; rm libbotan-3.a; ar crs libbotan-3.a build/obj/lib/*.o 2>/dev/null; fi
if [ -n "$PART" ]; then $X -std=c++20 -O3 -fPIC -ffunction-sections $D $F -Ibuild/include/public -c $P/plug.cc -o part.o
elif [ $M = lto ]; then $X -std=c++20 -O3 -fPIC -ffunction-sections $F -Ibuild/include/public -c $P/plug.cc -o plug.o
  $X -O3 -fPIC -ffunction-sections $F $([ $cc = gcc ] && echo -flinker-output=nolto-rel -flto-partition=one || echo --ld-path=$CMP/cc/llvm/ld.lld) -nostdlib -r -o all.o plug.o $(find build/obj/lib -name '*.o'); CXX=$X plug-link $N $A all.o
else CXX=$X CFLAGS="-std=c++20 -O3 $D $F -Ibuild/include/public" plug-link $N $A $P/plug.cc libbotan-3.a; fi
