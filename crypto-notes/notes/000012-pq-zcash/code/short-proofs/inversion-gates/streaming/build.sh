#!/bin/sh
# sh build.sh [core|fpu] builds stream (prover, verifier and tests as a native program) and the Cortex-M4 images pass1.elf and pass2.elf.
# The argument selects where the compression keeps its state. LLD names an ARM-capable ld.lld.
# sh build.sh image OUT FLAGS [FLAGS2] builds one more image. Its build digest is that of the sources under FLAGS2, if given.
set -e
cd "$(dirname "$0")"
T="clang --target=thumbv7em-none-eabi -mcpu=cortex-m4"
C="$T -mfloat-abi=soft -O2 -ffreestanding -fomit-frame-pointer -w"
words() { sha256sum | cut -c1-64 | sed 's/......../0x&,/g'; }
spec=$(words < spec.txt)
digest() { ($C -E -P $1 -DSPEC=$spec -DBUILD=0 stream.c; cat kernels.s) | words; }
image() { $C $2 -DSPEC=$spec -DBUILD=$(digest "${3:-$2}") -c stream.c -o "$1.o" && ${LLD:-ld.lld} -T device.ld "$1.o" kernels.o -o "$1" && rm "$1.o"; }
if [ "$1" = image ]; then image "$2" "$3" "$4"; exit; fi
python3 gen_asm.py ${1:-core} > kernels.s
$T -mfpu=fpv4-sp-d16 -mfloat-abi=softfp -c kernels.s -o kernels.o
image pass1.elf -DPROT=0
image pass2.elf -DPROT=1
# The native program takes the digest of pass1.elf, so that the two give the same proofs.
native="gcc -O2 -DX86 -w -DSPEC=$spec -DBUILD=$(digest -DPROT=0)"
$native stream.c -o stream
$native -shared -fPIC recover.c -o recover.so
