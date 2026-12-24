#!/bin/bash
# model.sh > model.txt: tests of the model on machine.S: the parser against GNU as, and each form of instruction against qemu-aarch64 (not a processor), or by RUN.
# The forms of SVE are read for any length, and run at 128 and 256 bits.
set -eo pipefail; cd "$(dirname "$0")"/../../..; export PATH=$PWD/.lake/build/bin:$PATH; lake build xcheck64 difftest64 > /dev/null; cd NistP/Small/A64; t=../../../../../000015-processor-model/test/a64; d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
python3 ../../Machine/A64/test/forms_of.py machine.S | grep -v '^bti\|^nop\|s3_3\| L' > $d/all; grep -v ' [zp][0-9]' $d/all > $d/0; grep ' [zp][0-9]' $d/all > $d/128; cp $d/128 $d/256
o=aarch64-linux-gnu-objdump; printf '#!/bin/sh\n%s "$@" | sed -E "s/(, sp, x[0-9]+), lsl/\\1, uxtx/"\n' $(which $o) > $d/$o; chmod +x $d/$o      # beside sp, objdump writes uxtx as lsl
PATH=$d:$PATH xcheck64 --vl=any -march=armv8.5-a+sve2 -I../../Machine/include machine.S > $d/log || true; sed "s/is not at its instruction/marks the end of a text, where the model has a trap/" $d/log; [ $(grep -c "_to is not at\|text_end[0-9]* is not at" $d/log) = $(grep -o "[0-9]* diff" $d/log | cut -d" " -f1) ]      # marks of ends, at which the model has a trap
for vl in 0 128 256; do
  python3 $t/gen.py $d/$vl $d/stubs.s $vl; aarch64-linux-gnu-gcc -O1 -static -fno-builtin -o $d/run $t/run.c $d/stubs.s
  ${RUN:-qemu-aarch64 -cpu max,sve-default-vector-length=$((vl ? vl / 8 : 16))} $d/run $((vl ? 400 : 16)) 1 | difftest64 $d/$vl $vl any | tail -1 | tee $d/log; grep -q "not modelled 0,.*forms with differences 0" $d/log
done
echo ${RUN:-$(qemu-aarch64 --version | head -1 | cut -d' ' -f1-3)}; sha256sum machine.S
