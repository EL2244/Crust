#!/bin/bash
# a64.sh PART..: the AArch64 model and parser on the files of this library, each test with a control; the parts are the cases below. It fails if a test does.
# CC is GCC for AArch64; RUN, if set, runs its programs, such as 'qemu-aarch64 -cpu max,sve=off'.
arch=a64; . "$(dirname "$0")/common.sh"; export CC=${CC:-$([ $(uname -m) = aarch64 ] || echo aarch64-linux-gnu-)gcc}
command -v $CC > /dev/null && [ $(uname -m) = aarch64 -o -n "$RUN" ] || { echo "a64.sh needs $CC, and an AArch64 machine or RUN"; exit 2; }
[ "$RUN" ] && ${RUN%% *} --version | head -n 1 || grep -m1 -E 'CPU part|model name' /proc/cpuinfo; as --version | head -n 1; ! command -v clang > /dev/null || clang --version | head -n 1
python3 $here/a64_forms.py $asm/aarch64/*.S > $t/forms; python3 $here/lists.py a64 > $t/lines
cross() { $BIN/xcheck64 --each --cc=$CC -I$asm/include ${F:-$asm/aarch64/*.S} > $t/c; r=$?
  awk '/FAILED|^ / {print} / instructions,/ {n += $2; b += $4; d += $(NF-1)} END {print "parser and GNU as:", n, "instructions,", b, "bytes of data,", d, "differ"}' $t/c; return $r; }
for part; do case $part in
processor) processor $t/lines;;
assemblers) cross || e=1; echo -n 'GNU as, LLVM for ELF and for Mach-O: '; python3 $here/a64_formats.py || e=1
  for c in cross "python3 $here/a64_formats.py"; do F=$asm/aarch64/kem_neon.S; [ "$c" = cross ] && WRAP=$CC || WRAP=clang
    wrong mnemonic '0,/sqdmulh/s//sqrdmulh/' $c; wrong register '0,/v17\./s//v18./' $c; wrong immediate '0,/(shl v.*#)/s//\11+/' $c; wrong offset '0,/, #32\]/s//, #64]/' $c
    wrong element '0,/\.h\[1\]/s//.h[2]/' $c; wrong condition '0,/b\.ne /s//b.eq /' $c; wrong data '0,/\.short /s//.short 1+/' $c; done;;
extensions) python3 $here/extensions.py a64 || e=1; python3 $here/extensions.py a64 sha3=armv8-a > /dev/null && e=1 || echo '  control seen: sha3 without SHA3';;
table) table;;
*) echo "no part $part"; e=2;;
esac; done; exit $e
