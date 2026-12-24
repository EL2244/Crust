#!/bin/sh
# layout.sh DIR CC FLAGS..: what the library is made of (ELF). DIR holds its objects, built without optimisation.
set -e
o=$1 cc=$2; shift 2
fail() { echo "layout: $*"; exit 1; }
same() { [ "$(echo $2)" = "$(echo $3)" ] || fail "$1: $(echo $2)"; }
same "files" "$(ls -A c asm)" "asm: abi.h elf.inc machine_aarch64.S machine_x86_64.S macho.inc c: avx2.c chains.h comb.c comb.h cpu.c
  curve.c fastp.h formulas.c ifma.c layouts.c machine.c machine.h modulus.c neon.c p384.c p521.c public.h routines.h windows.c words.h"
same "headers outside c/" "$($cc "$@" -MM c/*.c | tr ' ' '\n' | grep '\.h$' | grep -v '^c/[a-z]*\.h$')" ""
$cc "$@" -Werror -fsyntax-only c/*.c
$cc -r -nostdlib -o $o/all $o/*.o
symbols() { readelf -sW $o/all | awk "$1 { print \$8 }" | sort -u; }
same "exported" "$(symbols '$5 != "LOCAL" && $6 == "DEFAULT" && $7 != "UND"')" "$(grep -o 'fastp_[a-z_0-9]*(' c/fastp.h | tr -d '(' | sort)"
same "shared names without the prefix" "$(symbols '$5 != "LOCAL" && $7 != "UND" && $8 !~ /^fastp_/ && $5 != "Bind" && NF == 8')" ""
same "imported" "$(symbols '$7 == "UND"' | grep -vxE 'getauxval|prctl|mem(cmp|cpy|move|set)|strlen|__stack_chk_(fail|guard)|_GLOBAL_OFFSET_TABLE_')" ""
# No global state, no constructors, and no code but in .text.
same "sections" "$(readelf -SW $o/all | sed 's/^ *\[ *[0-9]*\]//' |
  awk '$7 ~ /X/ && $1 != ".text" || $7 ~ /W/ && $1 !~ /^\.data\.rel\.ro/ && $5 !~ /^0*$/ { print $1 }')" ""
# Compilers may give a static function the meaning that its name has in the C library.
for f in $(symbols '$4 == "FUNC" && $5 == "LOCAL"'); do printf '#if __has_builtin(%s)\n#error\n#endif\n' $f; done |
  $cc -E -xc - > /dev/null || fail "a function has the name of a builtin"
echo "layout: ok"
