#!/bin/bash
# valgrind.sh [x86_64|aarch64]: prints the prefix of the Valgrind of ../../tools/ct/valgrind, whose memcheck follows secrets through all condition flags.
# It is built at first use, from the source and with the compilers of the pinned nixpkgs, into $SYLV_TC (default ~/.cache/sylvanite).
set -euo pipefail
cd "$(dirname "$0")"; set -- ${1:-x86_64}; kit=../../../../tools/ct/valgrind
case $1 in
x86_64) cc=$(../pkg gcc.out)/bin host= ;;
aarch64) cc=$(../pkg pkgsCross.aarch64-multiplatform.buildPackages.gcc)/bin host=aarch64-unknown-linux-gnu;;
esac
src=$(../pkg valgrind.src); T=${SYLV_TC:-$HOME/.cache/sylvanite}
out=$T/valgrind-$1-$({ echo $src $cc; cat valgrind.sh $kit/{build.sh,*.edit}; } | sha256sum | cut -c1-12)
mkdir -p $T; exec 9> $T/valgrind-$1.lock; flock 9
if [ ! -e $out/built ]; then
  rm -rf "$out"
  PLAIN=1 PATH=$cc:$PATH NIX_HARDENING_ENABLE= bash $kit/build.sh $src $out --without-mpicc ${host:+--host=$host} CC=${host:+$host-}gcc >&2
  # The suppressions for the C library name it under /lib.
  sed -i -E 's,obj:(/usr)?/lib,obj:*/lib,' $out/libexec/valgrind/default.supp
  touch $out/built
fi
echo $out
