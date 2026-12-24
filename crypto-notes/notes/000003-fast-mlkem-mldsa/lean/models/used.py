#!/usr/bin/env python3
"""used.py [DIR]: the mnemonics of the x86-64 files, each with the shapes of its operands (destination first).
r e w b: general registers of 64, 32, 16, 8 bits; x y z: vectors; k: mask; m: memory; B: broadcast; i: number; l: label; {k} {z}: masking."""
import collections, glob, os, re, sys
d = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../code/asm/x86_64')


def kind(o):
    if o[0] == '$': return 'i'
    if '(' in o: return 'B' if '{1to' in o else 'm'
    if o[0] != '%': return 'l'
    for pattern, k in ((r'%([xyz])mm', None), (r'%k', 'k'), (r'%(r\d+d|e)', 'e'), (r'%(r\d+w|[a-ds][xip]\b)', 'w'), (r'%(r\d+b|\w+[lh]\b)', 'b')):
        if m := re.match(pattern, o): return k or m[1]
    return 'r'


shapes = collections.defaultdict(set)
for f in glob.glob(d + '/*.S'):
    for line in re.sub(r'/\*.*?\*/', '', open(f).read(), flags=re.S).split('\n'):
        if m := re.match(r'\s+(?:\{\w+\} )?([a-z]\w*)\s*(.*)', line):
            ops = re.findall(r'(?:[^,(]|\([^)]*\))+', m[2].replace(' ', ''))
            shapes[m[1]].add(''.join(map(kind, reversed(ops))) + '{k}' * ('{%k' in m[2]) + '{z}' * ('{z}' in m[2]) or '-')
for mn in sorted(shapes): print(mn, ' '.join(sorted(shapes[mn])), sep='\t')
