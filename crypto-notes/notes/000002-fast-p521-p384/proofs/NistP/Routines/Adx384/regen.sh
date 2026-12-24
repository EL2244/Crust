#!/bin/sh
# Writes the cut texts, stages, certificates and generated modules from MACHINE (symx and stagex on PATH).
set -e; cd "$(dirname "$0")"
for r in base times; do
  python3 ../cut.py "${MACHINE:-../../Small/X86/machine.S}" Lfastp384_${r}_adx $r.S $(sed -n "s/.*R(384_${r}_adx, .*, \([0-9]*\)).*/\1/p" "${CODE:-../../../../code/small}/c/routines.h")
done
python3 gen_base.py
python3 gen.py
python3 table.py | cmp - ../../../../formulas/catalogue/shipped/odd-63-jacobian.formula
