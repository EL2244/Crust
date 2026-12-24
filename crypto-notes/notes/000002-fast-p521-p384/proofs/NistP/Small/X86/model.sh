#!/bin/bash
# model.sh [N] > model.txt: the parser against the assemblers, and the model against this processor on the forms that machine.S and the stubs use (N states a form)
set -eo pipefail; cd "$(dirname "$0")"/../../..; export PATH=$PWD/.lake/build/bin:$PATH; lake build stubx crosscheck difftest > /dev/null; cd NistP/Small/X86; t=../../Machine/X86/test; w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
for f in $(sed -n 's/^FASTP_LOCAL fastprun_//p' machine.S); do [ ! -e ../Dump/$f.txt ] || stubx write $f ../Dump/$f.txt $w/stubs_$f.S; done
for cc in gcc clang; do for s in $w/stubs_*.S; do crosscheck --cc=$cc -I../../Machine/include machine.S $s || true; done; done | sed "s|$w/||" | tee $w/log; [ $(grep -c " 0 differences" $w/log) = $((2 * $(ls $w/stubs_*.S | wc -l))) ]; [ $(grep -vc " 0 differences" $w/log) = 0 ]
python3 $t/used_forms.py machine.S $w/stubs_*.S > $w/forms.txt; grep -m1 'model name' /proc/cpuinfo; $t/difftest.sh $w/forms.txt ${1:-256} | tail -3; sha256sum machine.S
