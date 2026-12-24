#!/bin/sh
# Writes routine.S, the contracts, the certificates, Code.lean and Top.lean from the code, and splits them for the kernel.
cd "$(dirname "$0")" && python3 text.py "${CODE:-../../../../../code/small}/asm/machine_aarch64.S" && rm -f Code*.lean Top*.lean && python3 gen.py && python3 ../../../../tools-kernel/intree.py NistP.Routines.A64.P384Sve.Top
