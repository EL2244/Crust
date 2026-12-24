#!/bin/sh
# lint_small.sh: lint_loads.py on the x86-64 assembly of the C and Rust implementations, from the entries for secrets.  The counts by rule have to be those of
# results/lint-small.txt, nothing may be left beyond lint_small.allow, and two copies with a planted fault have to be reported.
set -e
cd "$(dirname "$0")"; asm=../../code/small/asm; mkdir -p build
lint() { cc -shared -nostdlib -Wa,-L -I$asm -o build/lint.so $1; python3 lint_loads.py build/lint.so --entry 'fastp_run_(ifma|avx2|mulx)' $2; }
lint $asm/machine_x86_64.S | awk '/^[a-z]/ {n[$1]++} /read/ {print $1, "instructions"} END {for (r in n) print r, n[r]}' | sort | diff - results/lint-small.txt
lint $asm/machine_x86_64.S "--allow lint_small.allow"
sed '0,/movq 96(,%rcx,1), %r12/s//movq 96(%rcx), %r12/' $asm/machine_x86_64.S > build/fault.S
lint build/fault.S "--allow lint_small.allow" | grep -c '^load'
sed 's/movl $0x1fbf,/movl $0x1f80,/' $asm/machine_x86_64.S > build/fault.S
lint build/fault.S "--allow lint_small.allow" | grep -c '^mxcsr.*vpm'
