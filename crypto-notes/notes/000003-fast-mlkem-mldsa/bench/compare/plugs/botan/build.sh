#!/bin/bash
# build.sh SRC [botan|botan-tuned|botan-shipped].. : builds in the current directory
S=$(readlink -f $1); shift; M=$(dirname $(readlink -f $0))/mk.sh
mix(){ N=$1; shift; want $N arm || return 0; PART=dsa $M $S $N.d arm gcc15 amal "$@" && PART=rest $M $S $N.r arm clang22 amal "$@" && CXX=$CMP/cc/g++15-arm plug-link $N arm b-$N.[dr]-arm/part.o b-$N.[dr]-arm/libbotan-3.a; }
for n in ${@:-botan botan-tuned botan-shipped}; do case $n in
botan) DROP=keccak_perm_avx512 $M $S botan x86 clang22 amal & mix botan; wait;;
botan-tuned)
  printf '%s\n' znver3 znver2 znver1 | xargs -P4 -I{} sh -c "$M $S botan-tuned.{} x86 clang22 amal -march={}"
  [[ $CMP_CPU = *rapids || $CMP_CPU = *lake* ]] && PART=dsa $M $S v3.d x86 clang22 amal -march=x86-64-v3 -madx
  printf '%s\n' graniterapids emeraldrapids sapphirerapids icelake-server cascadelake | xargs -P4 -I{} sh -c "want botan-tuned.{} x86 || exit 0; PART=rest $M $S botan-tuned.{}.r x86 clang22 amal -march={} && CXX=$CMP/cc/clang22++-x86 plug-link botan-tuned.{} x86 b-v3.d-x86/part.o b-botan-tuned.{}.r-x86/part.o b-v3.d-x86/libbotan-3.a b-botan-tuned.{}.r-x86/libbotan-3.a"
  for b in znver5 znver4; do KNS=1 DROP=keccak_perm_avx512 $M $S botan-tuned.$b x86 clang22 lto -march=$b; done
  for b in neoverse-v2 neoverse-v1; do $M $S botan-tuned.$b arm clang22 amal -mcpu=$b & done; mix botan-tuned.neoverse-n1 -mcpu=neoverse-n1; wait;;
botan-shipped) for a in x86 arm; do $M $S botan-shipped $a gcc14 shipped; done;;
esac; done
