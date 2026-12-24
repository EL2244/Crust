#!/bin/bash
# model.sh > model.txt: tests of the model on neon.S: the parser against GNU as, and each form of instruction against qemu-aarch64 (not a processor), or by RUN.
# The forms of SVE are read for any length, and run at 128 and 256 bits.  For amd64: the mnemonics whose time is assumed (listed.py).
set -eo pipefail; cd "$(dirname "$0")"/../../..; export PATH=$PWD/.lake/build/bin:$PATH; lake build xcheck64 difftest64 > /dev/null; cd NistP/GoSmall/Asm; t=../../../../../000015-processor-model/test/a64; d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
python3 ../../Machine/A64/test/forms_of.py neon.S > $d/all; grep -v ' [zp][0-9]' $d/all > $d/0; grep ' [zp][0-9]' $d/all > $d/128; cp $d/128 $d/256
printf '#!/bin/sh\nexec %s -march=armv8-a+sve2 "$@"\n' $(which aarch64-linux-gnu-gcc) > $d/aarch64-linux-gnu-gcc; chmod +x $d/aarch64-linux-gnu-gcc      # neon.S names no extension
PATH=$d:$PATH xcheck64 --vl=any -I$t/../include neon.S | tee $d/log; grep -q " 0 differences" $d/log
for vl in 0 128 256; do
  python3 $t/gen.py $d/$vl $d/stubs.s $vl; aarch64-linux-gnu-gcc -O1 -static -fno-builtin -o $d/run $t/run.c $d/stubs.s
  ${RUN:-qemu-aarch64 -cpu max,sve-default-vector-length=$((vl ? vl / 8 : 16))} $d/run $((vl ? 400 : 16)) 1 | difftest64 $d/$vl $vl any | tail -1 | tee $d/log; grep -q "not modelled 0,.*forms with differences 0" $d/log
done
echo ${RUN:-$(qemu-aarch64 --version | head -1 | cut -d' ' -f1-3)}; python3 listed.py; sha256sum neon.S ifma.S avx2.S
