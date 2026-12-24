#!/usr/bin/env python3
"""counts.py > out/counts.txt: operations of one field multiplication or squaring in the test kernels of bench/ablations/scalar, by kind.

The count is the generator's: a word product is one operation, a 128-bit addition two, a store one; loads are operands and do not count.
products: word products;  wide: 128-bit additions and subtractions;  carries: additions and subtractions that take a carry in;
linear: other additions, subtractions and lea;  shifts: shifts and masks;  rest: all else but stores.
"""
import collections, os, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../bench/ablations/scalar'))
import gen, dag

FORMS = [('P-521', 'p521-product-chain', 1, 's81 t54 t54i k54 g45i n36 full'),
         ('P-521', 'p521-square-chain', 1, 's81 s81,sqr=s36'),
         ('P-384', 'product', 2, 'f33,row=pair t24,row=pair m2s,row=pair f33,row=dual f33,row=sum f33,row=odd')]
KINDS = 'products wide carries linear shifts rest stores'.split()


def kind(n):
    if n.op in ('mul', 'smul', 'imul'): return 'products'
    if n.op == 'acc': return 'wide'
    if n.op in ('add', 'sub'): return 'carries' if n.cin else 'linear'
    if n.op == 'lea': return 'linear'
    if n.op in ('shl', 'shr', 'shld', 'shrd', 'shlx', 'shrx', 'rorx', 'sar', 'hi32', 'lo32', 'and', 'andn', 'bzhi'): return 'shifts'
    return 'stores' if n.op == 'store' else 'rest'


print('curve kernel field operations', *KINDS)
for curve, kernel, per, fields in FORMS:
    for f in fields.split():
        p = gen.make(f'{kernel}/{f}/inl')[2]
        block = p.main[0][1][0]
        c = collections.Counter(map(kind, block.nodes))
        c['wide'] -= len({n.group['id'] for n in block.nodes if n.group})  # the first term of a sum needs no addition
        assert p.cost == sum(c.values()) + c['wide']
        print(curve, kernel, f, *('%g' % (x / per) for x in [p.cost] + [c[k] for k in KINDS]))
