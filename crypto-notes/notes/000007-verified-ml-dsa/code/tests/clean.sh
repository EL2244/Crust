#!/bin/bash
# clean.sh OUT SET binary|c [FILE]: clean.c on the binary (image.s, or FILE beside it), or on the C with the flags of the shell's Makefile,
# as it is and as other compilers than gcc and clang read it, each with barriers.c.
set -e; H=$(dirname "$(realpath "$0")"); O=$1; G=$H/../$2; mkdir -p $O; A=$([ $(uname -m) = aarch64 ] && echo a64 || echo x64)
try() { gcc -O2 -w -Wl,-z,noexecstack $H/clean.c "$@" -o $O/clean; for odd in "" odd; do echo -n "$S "; (ulimit -t 10; $O/clean $odd); done; }
case $3 in
binary) S="$2 binary"; try -I$G/$A $G/$A/${4:-image.s} -DWORK=$(awk '/^entry/ {printf "%s,", $4}' $G/$A/image.spec);;
c) for f in "" "-ffreestanding -U__GNUC__"; do S="$2 c $f"; f="-w -I$G/c $(sed -n 's/^HARDEN = //p' $H/../shell/Makefile) $f"
  gcc $f $H/barriers.c -o $O/barriers; $O/barriers; gcc $f -c $G/c/mldsa.c -o $O/mldsa.o; try -I$G/c $O/mldsa.o; done;;
esac
