#!/bin/sh
# Rewrites times.S (from the text of Small/X86/text.py), the stage file, the certificates and the modules Mul* from Parts.txt and the files *.in.
set -e; cd "$(dirname "$0")"
[ -n "$TEXT" ] || python3 ../cut.py ${MACHINE:-../../Small/X86/machine.S} Lfastp521_times_adx times.S
python3 stages.py > mul.stages
rm -rf mul Mul*.lean; python3 ../../../tools-machine/stage.py lean mul.stages -o .
sed -i -e '/^def table/{e cat Parts.txt' -e '}' -e 's/code.core_2.fn\]/code.core_2.fn, some dig, some group, some look]/' -e 's/^import NistP.Word.Table/&\nimport Std.Data.HashMap/' MulCode.lean
for f in *.lean.in; do cp $f ${f%.in}; done
python3 ../../../tools-kernel/intree.py NistP.Routines.Adx521.MulTop
