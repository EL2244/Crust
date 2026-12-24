#!/usr/bin/env python3
"""stamps.py < machine_x86_64.S: puts time stamps behind the labels at which phases of the routines for [k]P begin,
and exports the kernels of the chain on P-384."""
import re, sys
PHASE = {"": 1, "_lanes": 2, "_table": 2, "_look": 3, "_planes": 3, "_chain": 4, "_start": 4, "_window": 4, "_add": 5, "_end": 0}
STAMP = """	movq %rax, stamp_saved(%rip); movq %rdx, stamp_saved+8(%rip); movq %rcx, stamp_saved+16(%rip)
	lfence; rdtsc; lfence
	movq stamp_at(%rip), %rcx; movl %eax, (%rcx); movl %edx, 4(%rcx); movq $PHASE, 8(%rcx); leaq 16(%rcx), %rcx; movq %rcx, stamp_at(%rip)
	movq stamp_saved(%rip), %rax; movq stamp_saved+8(%rip), %rdx; movq stamp_saved+16(%rip), %rcx
"""
for line in sys.stdin:
    if re.fullmatch(r"Lfastp384_times\w*_column:\n", line): sys.stdout.write(STAMP.replace("PHASE", "6"))  # before the loop
    sys.stdout.write(line)
    lanes = re.fullmatch(r"Lfastp(?:384_times(?:_two|_merged|_table)?|521_windows)(|_lanes|_look|_chain):\n", line)
    words = re.fullmatch(r"Lfastp384_times_adx(|_table|_planes|_start|_window|_add|_end):\n", line)
    if m := lanes or words: sys.stdout.write(STAMP.replace("PHASE", str(PHASE[m[1]])))
    elif re.fullmatch(r"\tjne Lfastp384_times\w*_column\n", line): sys.stdout.write(STAMP.replace("PHASE", "4"))
    elif re.fullmatch(r"Lifma\d+routine_back:\n", line): sys.stdout.write(STAMP.replace("PHASE", "0"))
print(".globl Ltimes384double, Ltimes384add")
