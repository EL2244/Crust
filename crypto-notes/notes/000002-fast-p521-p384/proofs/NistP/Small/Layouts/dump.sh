#!/bin/bash
# dump.sh: for each layout of fastp_init_with and each field, the lines that differ from Dump/FIELD.txt: FIELD-LAYOUT.txt, .img (needs what Dump/dump.sh needs)
set -e; D=$(dirname $(realpath $0)); cd "$D/../../../../code/small"; t=$(mktemp -d)
src() { ls c/*.c | grep -v curve.c; ls asm/*_$1.S; }
sed 's/fastp_init(&storage, &w, bits, cpu);/fastp_init_with(\&storage, \&w, bits, cpu, atoi(getenv("M")));/; s/#include <stdio.h>/&\n#include <stdlib.h>/' $D/../Dump/dump.c > $t/d.c
cc -O1 -std=c99 -D_DEFAULT_SOURCE -DFIXED= -Ic -Iasm -o $t/x $t/d.c $(src x86_64); aarch64-linux-gnu-gcc -static -O1 -std=c99 -D_DEFAULT_SOURCE -DFIXED= -Ic -Iasm -o $t/a $t/d.c $(src aarch64)
rm -f "${D:?}"/*-?.txt "${D:?}"/*.img "${D:?}"/More/*-?.txt; mkdir -p $D/More
for m in 1 2 3 4 5; do (M=$((256 * m)) $t/x && M=$((256 * m)) qemu-aarch64 $t/a) > $t/$m & p="$p $!"; done; for x in $p; do wait $x; done
python3 $D/cut.py $t; rm -r "$t"
