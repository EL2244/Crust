#!/bin/bash
# build.sh OUT: the tools in OUT/tools and the adapters OUT/@/BUILD-SET.so (entries and shell) and OUT/@/BUILD-SET-parts.so (procedures).
# BUILDS (binary gcc clang; plain is a control, see parts.py), SETS (44 65 87). TARGET=aarch64 builds for that processor on another, with gcc-aarch64-linux-gnu.
# On macOS only BUILDS=binary, without the shell. CC, CLANG, HARDEN: other compilers and flags. CODE: another copy of ../../code for the entries and the shell.
set -e; H=$(dirname "$(realpath "$0")"); K=$H/../../../../tools/ct; G=${CODE:-$H/../../code}; mkdir -p "$1"; O=$(realpath "$1"); T=${TARGET:-$(uname -m)}
A=$([ $T = aarch64 ] && echo a64 || echo x64); X=$([ $T = $(uname -m) ] || echo $T-linux-gnu-); export CC=${CC:-${X}gcc}
HARDEN=${HARDEN:-$(sed -n 's/^HARDEN = //p' $G/shell/Makefile)}
make -s -C $K OUT=$O/tools
one() { local b=$1 s=$2 d=$O/build/$1-$2 cc=$CC inc=$G/$2/c; mkdir -p $d; python3 $H/parts.py $s $d
  if [ ${OS:-$(uname)} = Darwin ]; then set -- -DSET=$s -DLIB=binary -I$inc -I$G/shell $H/adapter.c $d/parts-mac.s
    bash $K/link.sh $O $b-$s "$@"; bash $K/link.sh $O $b-$s-parts -DPARTS -I$d "$@"; return; fi
  case $b in
  binary) inc=$G/$s/$A; $CC -c $G/$s/$A/image.s -o $d/code.o; $CC -c $d/parts-$A.s -o $d/parts.o;;
  plain) inc=$G/$s/x64; $CC -c $d/plain.s -o $d/code.o; $CC -c $d/parts-plain.s -o $d/parts.o;;
  gcc|clang) [ $b = gcc ] || cc="${CLANG:-clang} --target=$T-linux-gnu"
    $cc $HARDEN -ffreestanding -g -c $G/$s/c/mldsa.c -o $d/code.o; $cc $HARDEN -ffreestanding -g -c $d/parts.c -o $d/parts.o;;
  esac
  $CC $HARDEN -g -DSET=$s -I$inc -c $G/shell/shell.c -o $d/shell.o
  ${X}objcopy $(for e in keygen sign sign_mu quick quick_mu; do echo --redefine-sym mldsa_$e=via_$e; done) $d/shell.o
  set -- -DSET=$s -DLIB=$b -I$inc -I$G/shell $H/adapter.c
  bash $K/link.sh $O $b-$s "$@" $d/code.o $d/shell.o -Wl,--wrap=getrandom,--wrap=syscall,--wrap=pthread_getattr_np
  bash $K/link.sh $O $b-$s-parts -DPARTS -I$d "$@" $d/parts.o; }
for b in ${BUILDS-binary gcc clang}; do for s in ${SETS-44 65 87}; do one $b $s & p+=" $!"; done; done
for x in $p; do wait $x; done
