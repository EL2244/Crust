#!/bin/bash
# x86.sh PART..: the x86-64 model and parser on the files of this library, each test with a control; the parts are the cases below. It fails if a test does.
[ $(uname -m) = x86_64 ] || { echo "x86.sh needs an x86-64 machine"; exit 2; }
arch=x86; . "$(dirname "$0")/common.sh"
grep -m1 'model name' /proc/cpuinfo; as --version | head -n 1; ! command -v clang > /dev/null || clang --version | head -n 1
python3 $here/x86_forms.py $asm/x86_64/*.S > $t/forms; python3 $here/lists.py x86 > $t/lines; python3 $here/lists.py x86 near > $t/near
cross() { r=0; for f in ${F:-$asm/x86_64/*.S}; do $BIN/crosscheck --format=$* -I$asm/include $f || r=1; done > $t/c
  awk -v o="$*" '/FAILED|^ / {print} / instructions,/ {n += $2; b += $4; d += $(NF-1)} END {print o ":", n, "instructions,", b, "bytes of data,", d, "differ"}' $t/c; return $r; }
for part; do case $part in
processor) processor $t/near;;
assemblers) for o in 'elf --cc=gcc' 'elf --lld' macho; do cross $o || e=1; F=$asm/x86_64/kem_avx512.S; WRAP='gcc clang'
    wrong mnemonic '0,/vpsubw/s//vpaddw/' cross $o; wrong register '0,/%zmm17/s//%zmm18/' cross $o; wrong immediate '0,/vpsraw \$([0-9])/s//vpsraw $1+\1/' cross $o
    wrong displacement '0,/ 128\(%r/s// 192(%r/' cross $o; wrong mask '0,/\{%k1\}\{z\}/s//{%k1}/' cross $o; wrong condition '0,/jne /s//je /' cross $o
    wrong data '0,/\.(byte|short|long|quad) /s//&1+/' cross $o; F=; done;;
extensions) python3 $here/extensions.py x86 || e=1
  python3 $here/extensions.py x86 avx512y=generic64+ibt+popcnt+bmi+bmi2+avx2 > /dev/null && e=1 || echo '  control seen: avx512y without AVX-512';;
table) table;;
*) echo "no part $part"; e=2;;
esac; done; exit $e
