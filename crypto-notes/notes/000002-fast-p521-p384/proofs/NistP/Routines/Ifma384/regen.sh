#!/bin/sh
# Rewrites the generated files of this directory; needs symx and stagex on PATH.  STAGED is the file that 'STAGES=FILE go run ./gen asm' writes.
set -e
cd "$(dirname "$0")"
python3 -c "import json, sys; json.dump([p for p in json.load(open(sys.argv[1])) if '384' in p['Label'] and (p['Kind'] != 'sums' or 2 in p['Forms'])], open('pieces.json', 'w'))" "$STAGED"
for r in 384_comb 384_times; do
  stack=$(sed -n "s/.*R($r,.* \([0-9]*\)).*/\1/p" ${CODE:-../../../../code/small}/c/routines.h)
  python3 ../cut.py ${MACHINE:-../../Small/X86/machine.S} Lfastp$r fastp$r.S $stack
done
rm -f Base*.lean Times[0-9]*.lean CombLink*.lean TimesLink*.lean TimesDigits*.lean
python3 model.py
python3 comb_model.py
python3 gen_times.py
python3 gen_comb.py
