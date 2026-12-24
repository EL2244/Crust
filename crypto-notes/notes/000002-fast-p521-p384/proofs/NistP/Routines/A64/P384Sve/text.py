#!/usr/bin/env python3
"""text.py ASM: routine.S, the routine as it stands in machine_aarch64.S, with labels where the pieces begin and end.
paciasp and autiasp, at the entry and the return, are read as nop.  The theorem is about routine.S; the check linked (Small/RoutineA64/Linked.lean) has to find it in the machine's text, which Small/A64/text.py compares with the source byte by byte."""
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
s = re.sub(r'(?s)/\*.*?\*/', '', open(sys.argv[1]).read())
name = 'fastp384_core_mul_sve2_int'
code, pool = re.search(r'(?s)\nL%s:\n(.*?)\nL%s_to:.*?(Ltimes384s_pool:.*?)\n\s*\.text' % (name, name), s).groups()
l = [x.strip().replace('address ', 'FASTP_ADR ').replace('hint #25', 'nop').replace('hint #29', 'nop') for x in code.split('\n') if x.strip() and not x.strip().startswith('.cfi')]
l = [re.sub(r'^adr (x\d+, L\w+)$', r'FASTP_ADR \1', x) for x in l]
raw = [x.strip() for x in code.split('\n') if x.strip() and not x.strip().startswith('.cfi')]
assert [i for i, x in enumerate(raw) if 'hint' in x] == [0, raw.index('ret') - 1] and raw[0] == 'hint #25' and raw[raw.index('ret') - 1] == 'hint #29' and not re.search(r';|//|^\s*#', code + pool, re.M)
def mark(label, after, pattern, more=0):
    if label + ':' in l: return
    i = l.index(after + ':') if after else 0
    while not re.fullmatch(pattern, l[i]): i += 1
    l.insert(i + more, label + ':')
T = 'Ltimes384s_'
mark(T + 'recode', '', 'ptrue.*', 1); mark(T + 'cut', '', r'ldp x4, x5, \[x2.*'); mark(T + 'digits', T + 'cut', r'ldu?r q.*'); mark(T + 'recoded', '', r'stp xzr, xzr, \[x1, #48\]', 1); mark(T + 'table', '', 'mov x0, x3'); mark(T + 'tabled', T + 'table', 'mov x3, #8')
mark(T + 'limb_end', T + 'limb', 'add x1, x1, #8'); mark(T + 'start', T + 'limb', 'cbnz.*', 1); mark(T + 'started', T + 'start', 'sub x27, x28, #63')
mark(T + 'double_end', T + 'double', 'sub x3, x3, #1'); mark(T + 'seam', T + 'double', 'cbnz.*', 1); mark(T + 'seam_end', T + 'seam', 'add x27, x27, #1')
mark(T + 'end', T + 'seam', 'cbnz.*', 1); mark(T + 'ended', T + 'end', 'add x1, x3, #256'); mark(T + 'join_end', T + 'join', 'add x1, x1, #64')
stack = sum(int(a) << 12 * bool(b) for a, b in re.findall(r'sub sp, sp, #(\d+)(, lsl)?', code))
line = lambda x: x if x.endswith(':') or x.startswith('FASTP') else '  ' + x
open(here + '/routine.S', 'w').write(('#include "fastp_asm_a64.h"\n/* Written by text.py; do not edit. */\n#@ vl %s\n  .arch_extension sve\n  .arch_extension sve2\nFASTP_TEXT times_sve\n  .p2align 6\nL%s:\n#@ stack %d\n' % ('any', name, stack) +
    '\n'.join(map(line, l)) + '\nFASTP_RODATA times_sve\n  .p2align 4, 0x0\n' + '\n'.join(line(x.strip()) for x in pool.split('\n') if x.strip()) + '\n').replace('Lfastp', 'Lm_fastp').replace('Ltimes', 'Lm_times'))
