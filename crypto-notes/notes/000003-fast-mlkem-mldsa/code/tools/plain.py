"""Compares asm/ with the unscheduled assembly: python3 tools/plain.py DIR, with DIR written under PLAIN=1.

A function has to consist of the same instructions in both, block by block, up to their order, the names of
registers (not their widths), moves between general registers and the saving of registers. The functions in
OTHERWISE are counted, not compared. The constants have to be equal except in the files of Keccak on AArch64,
whose tables follow the shape of the loop."""
import collections
import glob
import re
import sys

OTHERWISE = {
    'software-pipelined loops': r'fastpq_kem_(to_order|to_factor|row\d|middle|finish_u\d+|key_row\d)_neon',
    'Keccak rounds with searched instructions': r'fastpq_keccak_(rounds|absorb|run\d)_(neon|sha3|v2|apple)'}
# A register is replaced by its kind and width; for general registers of x86-64 the mnemonic has the width.
REGISTER = re.compile(r'%([xyz]|k)(?:mm)?\d+|%(?!rip|rsp)\w+|\b([vxwqdsbh])\d+\b')
SAVES = re.compile(r'pushq |sub sp, sp|stp \w+, \w+, \[sp')
RESTORES = re.compile(r'ret|leaq \d+\(%rsp\), %rsp|vmovq \d*\(%rsp\), |vmovq %xmm\d+, %r(bx|bp|1[2-5])|'
                      r'add sp, sp|ldp \w+, \w+, \[sp')


def read(path):
    """The blocks of each function, as multisets of instructions, and the constants."""
    text = re.sub(r' */\*.*?\*/', '', open(path).read(), flags=re.S)
    functions = {}
    for name, body in re.findall(r'^FASTP_(?:LOCAL|STATIC) (\w+)\n(.*?)^FASTP_END', text, re.M | re.S):
        lines = [l.strip() for l in body.splitlines() if l.strip() and not l.startswith('  .cfi')]
        while lines and SAVES.match(lines[0]):
            lines.pop(0)
        while lines and RESTORES.match(lines[-1]):
            lines.pop()
        blocks = [collections.Counter()]
        for line in lines:
            form = REGISTER.sub(r'R\1\2', line)
            if form not in ('movq R, R', 'mov Rx, Rx'):
                blocks[-1][form] += 1
            if re.match(r'L\w+:|j|call|b$|b[. l]|cb|tb[nz]', line):
                blocks.append(collections.Counter())
        functions[name] = blocks
    return functions, text.partition('FASTP_RODATA')[2]


count, bad = collections.Counter(), []
for path in sorted(glob.glob('asm/*/*.S')):
    (ours, constants), (plain, plain_constants) = read(path), read(sys.argv[1] + path[3:])
    if ours.keys() != plain.keys() or constants != plain_constants and 'aarch64/keccak' not in path:
        bad.append(path)
    for name in ours.keys() & plain.keys():
        reasons = [reason for reason, names in OTHERWISE.items() if re.fullmatch(names, name)]
        if ours[name] == plain[name]:
            count['same instructions'] += 1
        elif reasons:
            count[reasons[0]] += 1
        else:
            bad.append(name)
print(', '.join(f'{what}: {n}' for what, n in count.items()))
if bad or not count:
    sys.exit('differ: ' + ' '.join(bad))
