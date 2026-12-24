#!/bin/bash
# build.sh SRC [NAME ARCH CC "FLAGS" "CMAKE OPTIONS"]   SRC: the unpacked source. With SRC alone, every build in builds.txt.
set -e; H=$(cd "$(dirname "$0")" && pwd); S=$(cd "$1" && pwd); T=${CMP:?}/cc
one(){ n=$1 a=$2 cc=$3 fl=$4 op=$5; want $n $a || return 0; cxx=$(echo $cc | sed 's/gcc/g++/;s/clang22/clang22++/'); b=$CMP/build/$n-$a; x=
 [ $a = arm ] && x="-DCMAKE_SYSTEM_NAME=Linux -DCMAKE_SYSTEM_PROCESSOR=aarch64"
 rm -rf "${b:?}"; cmake -S $S -B $b -GNinja -DCMAKE_BUILD_TYPE=Release -DCMAKE_POSITION_INDEPENDENT_CODE=ON -DBUILD_SHARED_LIBS=OFF -DBUILD_TESTING=OFF -DBUILD_LIBSSL=OFF -DBUILD_TOOL=OFF -DDISABLE_GO=ON -DDISABLE_PERL=ON -DENABLE_SOURCE_MODIFICATION=OFF $x $op \
  -DCMAKE_C_COMPILER=$T/$cc-$a -DCMAKE_CXX_COMPILER=$T/$cxx-$a -DCMAKE_ASM_COMPILER=$T/$cc-$a -DCMAKE_C_FLAGS="-ffunction-sections -fdata-sections $fl" -DCMAKE_CXX_FLAGS="-ffunction-sections -fdata-sections $fl" > $b.log
 ninja -C $b crypto >> $b.log
 CC=$T/$cc-$a CFLAGS="-O3 -DNDEBUG -I$S/include -I$S $fl" plug-link $n $a $H/plug.c $(find $b -name libcrypto.a); rm -rf "${b:?}"; }
if [ -n "$2" ]; then one "$2" "$3" "$4" "$5" "$6"; else grep -v '^#' $H/builds.txt | while IFS='|' read n a cc fl op; do one $n $a $cc "$fl" "$op" < /dev/null; done; fi
