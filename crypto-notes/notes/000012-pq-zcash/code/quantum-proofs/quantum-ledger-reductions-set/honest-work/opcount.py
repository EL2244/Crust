#!/usr/bin/env python3
# opcount.py IN.s OUT.s : adds exact operation counters to x86-64 assembly from GCC (AT&T syntax).
# Every basic block adds its weight to three MMX registers, which neither GCC nor the C library uses here and which touch no flags.
#   mm3  instructions
#   mm4  words: each instruction counts the 64-bit words that it acts on, and as many again for a memory operand
#   mm5  gates: two-input bit operations, by the table GATES; moves, shifts, shuffles, jumps and memory are wires
# Calls of memcpy, memmove, memset and memcmp, and rep-prefixed instructions, add words by their length.
import re, sys

# Gates per bit of an instruction's width; 1 for any instruction not listed. The patterns of shifts and shuffles in these programs are public.
GATES = [
    (r'v?mov|kmov|v?p?shuf|v?perm|v?p?broadcast|v?p?extr|v?p?insr|vinsert|v?p?unpck|kunpck|v?palign|valign|v?ps[lr][la]|vpro[lr]|vpsh[lr]d|vpmov|kshift|'
     r'sh[lr]|sa[lr]|ro[lr]|bswap|c[lqw]t|cdq|cqo|j|call|ret|push|pop(?!cnt)|leave|nop|notrack|prefetch|sfence|endbr|vzero|rep', 0),
    (r'v?pternlog', 2),                                   # two gates for a function of three bits, as in XOR3 and chi
    (r'v?gf2p8affineinv', 30), (r'v?gf2p8affine', 16),    # 64 AND and 64 XOR per byte; 113 more for the inverse
    (r'v?gf2p8mul', 18),                                  # 64 AND and 77 XOR per byte
    (r'v?pclmul', 64),                                    # 64 x 64 AND and XOR per 128 bits
    (r'v?pmul[lh]r?[su]?w|v?pmadd', 96),                  # 16-bit products, at 6 gates per pair of bits
    (r'v?pmulld', 192), (r'v?pmulu?dq', 96), (r'v?pmullq|i?mul', 384), (r'i?div', 640),
    (r'popcnt|tzcnt|lzcnt|bs[fr]|pdep|pext|vpopcnt', 8),
    (r'add|sub|adc|sbb|cmp|lea|inc|dec|neg|v?padd|v?psub|v?pcmp|v?pmin|v?pmax|v?pavg|v?psad', 5),   # a full adder
    (r'v?(add|sub|mul|div|sqrt|cvt|u?comi|fm|fnm)', 384), # floating point, in timers only
]
GATES = [(re.compile(p), g) for p, g in GATES]
COPY = {'memcpy': 2, 'memmove': 2, 'memcmp': 2, 'memset': 1}   # accesses per word

def weight(op, args):
    width = 512 if '%zmm' in args else 256 if '%ymm' in args else 128 if '%xmm' in args else 64
    per_bit = next((g for p, g in GATES if p.match(op)), 1)
    if op in ('imull', 'mull'): per_bit //= 4             # a 32-bit product
    memory = 0 if '(' not in args or op.startswith(('lea', 'nop', 'prefetch')) else 64 if '{1to' in args or 'broadcast' in op else width
    return 1, (width + memory) // 64, per_bit * width

def by_length(register, accesses, log_bytes):
    "Code that charges a run whose length, in items of 2^log_bytes bytes, is in a register."
    out = ['movq %s, %%mm0' % register, 'psrlq $%d, %%mm0' % (3 - log_bytes)] + ['paddq %mm0, %mm4'] * accesses
    return ['\t' + x + '\n' for x in out]

def instrument(lines):
    out, table, block, total, text = [], [], [], [0, 0, 0], True
    def flush():
        if total[0]:
            k = len(table); table.append(tuple(total))
            at = 1 if block[0].split()[:1] == ['endbr64'] else 0
            block[at:at] = ['\tpaddq .Lopcount+%d(%%rip), %%mm%d\n' % (24 * k + 8 * i, 3 + i) for i in range(3)]
        out.extend(block); block.clear(); total[:] = [0, 0, 0]
    for line in lines:
        s = line.split('#')[0].strip()
        if s.startswith(('.text', '.section', '.data', '.bss', '.pushsection', '.popsection', '.previous')):
            flush(); text = s.startswith('.text') or '.text' in s.split(',')[0]
        if not text or not s or s.startswith('.') and not s.endswith(':'):
            (block if total[0] else out).append(line); continue
        if s.endswith(':'):
            if not re.match(r'\.L(FB|FE|FSB|EH|VL|BB|BE|BI|CFI|VU)', s): flush()
            (block if total[0] else out).append(line); continue
        op, args = (s.split(None, 1) + [''])[:2]
        target = args.split('@')[0]
        if op in ('call', 'jmp') and target in COPY: block.extend(by_length('%rdx', COPY[target], 0))
        if op.startswith('rep') and args[:4] in ('movs', 'stos'):
            block.extend(by_length('%rcx', 1 + (args[0] == 'm'), 'bwlq'.index(args[4])))
        if '%mm' not in args:
            for i, w in enumerate(weight(op, args)): total[i] += w
        block.append(line)
        if op.startswith(('j', 'call', 'ret', 'notrack')): flush()
    flush()
    out.append('\t.section .rodata\n\t.balign 8\n.Lopcount:\n')
    out.extend('\t.quad %d, %d, %d\n' % t for t in table)
    return out

if __name__ == '__main__':
    open(sys.argv[2], 'w').writelines(instrument(open(sys.argv[1]).readlines()))
