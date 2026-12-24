#!/usr/bin/env python3
"""kernels.py > ../results/tuning/kernels.csv: static counts of the assembly of the C and Rust implementations.

A row covers the text from one label to the next or to a return (part "piece", of 16 instructions or more) or a loop, from its label to the last jump back to it.
Calls are not followed; the last column names them. Lines are counted as written, before macros and directives are assembled.
vector: instructions on vector registers other than loads, stores, register copies and zeroing, that is, those that need a vector port
madd:   the multiplications and multiply-adds among them;  products: scalar multiplications (mul, mulx, imul; mul, umulh, madd);
carries: adc, sbb, adcx, adox; adc(s), sbc(s)
"""
import collections, itertools, os, re

ASM = os.path.dirname(os.path.abspath(__file__)) + '/../../code/small/asm/machine_'
MACROS = 'function endfunction text rodata late gap'.split()      # of asm/*.inc: no instruction that runs
COLUMNS = 'instructions vector madd loads stores copies products carries'.split()


def x86(op, r):
    a = re.split(r',\s*(?![^()]*\))', r)
    if re.search(r'%[xyz]mm', r):
        move = re.match(r'vmov(dq|ap|up|q$|d$|s[sd]$|ddup|s[hl]dup)|vp?broadcast', op)
        if move and '(' in a[0] and '{' not in a[-1]: return ['loads']
        if '(' in a[-1] and re.match(r'v?mov|vextract', op): return ['stores']
        if re.match(r'vmov(dq|ap|up)', op) and '{' not in a[-1]: return ['copies']
        if re.match(r'vp?xor', op) and a[0] == a[1]: return []
        return ['vector', 'madd'] if re.match(r'vpmadd52|vpmulu?dq|vmulpd|vfn?m(add|sub)', op) else ['vector']
    if re.match(r'mulx|i?mul[ql]?$', op) and a[0][0] != '$': return ['products']
    if re.match(r'adc|sbb|adox', op): return ['carries']
    if op.startswith('mov') and a[0][0] != '$': return ['loads' if '(' in a[0] else 'stores' if '(' in a[-1] else 'copies']
    return []


def a64(op, r):
    if op.startswith('ld'): return ['loads']
    if op.startswith('st'): return ['stores']
    if re.match(r'[vz]\d', r) or op == 'umov':
        if op in ('mov', 'movprfx') and '[' not in r: return ['copies']
        if op == 'movi' and r.endswith('#0'): return []
        return ['vector', 'madd'] if re.match(r'[us]ml[as]l|[us]mull|mul$|ml[as]$|mad$|msb$|sqr?dm', op) else ['vector']
    if op in ('mul', 'umulh', 'smulh', 'madd', 'msub', 'mneg', 'umull', 'smull', 'smaddl', 'smsubl', 'umaddl'): return ['products']
    if re.match(r'adcs?$|sbcs?$', op): return ['carries']
    return ['copies'] if op == 'mov' else []


def row(lines, kind):
    c, calls = collections.Counter(), collections.Counter()
    for l in lines:
        if l.endswith(':'): continue
        op, _, r = re.sub(r'^(\{\w+\} +)+', '', l).partition(' ')      # encoding prefixes
        c.update(['instructions'] + kind(op, r.strip()))
        if op in ('call', 'callq', 'bl'): calls[r.strip()] += 1
    return [c[k] for k in COLUMNS] + [' '.join(f'{n}*{f}' for f, n in calls.items())]


def lines(arch):
    """Labels and instructions, repeated blocks written out; None where a function ends."""
    text = re.sub(r'/\*.*?\*/', '', open(ASM + arch + '.S').read(), flags=re.S)
    text = re.sub(r'\.rept (\d+)\n(.*?)\.endr', lambda m: m[2] * int(m[1]), text, flags=re.S)
    for l in text.split('\n'):
        l = ' '.join(l.split())
        if l in ('ret', '.cfi_endproc'): yield from [l] * (l == 'ret') + [None]
        elif l and l[0] not in '#.' and l.split()[0] not in MACROS: yield l


print('architecture,label,part,' + ','.join(COLUMNS) + ',calls')
for arch, kind in (('x86_64', x86), ('aarch64', a64)):
    text = list(lines(arch))
    labels = [i for i, l in enumerate(text) if l and l.endswith(':')]
    back = {re.split(r'[ ,]', l)[-1]: j for j, l in enumerate(text) if l and re.match(r'(j\w+|b(\.\w+)?|[ct]bn?z) ', l)}      # the last jump to each label
    for i, end in zip(labels, labels[1:] + [len(text)]):
        name, piece, loop = text[i][:-1], list(itertools.takewhile(bool, text[i:end])), text[i:back.get(text[i][:-1], 0) + 1]
        if len(piece) > 16: print(arch, name, 'piece', *row(piece, kind), sep=',')
        if len(loop) > 16 and None not in loop: print(arch, name, 'loop', *row(loop, kind), sep=',')
