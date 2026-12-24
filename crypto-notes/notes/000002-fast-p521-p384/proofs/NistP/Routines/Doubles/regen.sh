#!/bin/sh
# regen.sh [MACHINE.S]: writes open.S, the results of the symbolic executor (symx in PATH) and the modules, in the form that the kernel checks
set -e; cd "$(dirname "$0")"
rm -f Stage/*.lean *Data.lean *Plan.lean *x[0-9]*.lean open.con open.fn
python3 text.py "${1:-../../../../code/small/asm/machine_x86_64.S}" > open.S
for f in *.lean.in; do cp $f ${f%.in}; done
python3 gen.py; symx open.jobs open open.S > /dev/null; python3 gen.py lean; rm -f open.probes open.stages
python3 ../../../tools-kernel/intree.py NistP.Routines.Doubles.Main
