"""Prints the bounds and instruction counts of writeup/arithmetic.md and the README: python3 tools/counts_arith.py."""
import collections
import os
import re
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here + '/../gen')
import dsa_ring_x86, kem_a64, kem_x86
from a64 import A64
from core import File


def executed(file, symbol, **registers):
    """The instructions that a call of symbol executes, for routines whose loops count a register down to zero."""
    lines = [l.strip() for l in re.sub(r'/\*.*?\*/', '', open(f'{here}/../asm/{file}.S').read(), flags=re.S).splitlines()]
    labels = {l.split()[-1].rstrip(':'): i for i, l in enumerate(lines) if re.match(r'FASTP_(LOCAL|STATIC) |L\w+:', l)}
    name = lambda r: re.sub(r'^%e|^%r(?=\D)|^%(?=r\d)|(?<=\d)d$|^[wx](?=\d)', '', r)
    value = lambda a: int(a[1:], 0) if a[0] in '$#' else registers.get(name(a))
    at, stack, out, zero = labels[symbol] + 1, [], [], False
    while True:
        op, _, rest = lines[at].partition(' ')
        args, at = rest.split(', '), at + 1
        if not op or op[0] in '.L' or op.startswith('FASTP_') and op != 'FASTP_ADR':
            continue
        out.append((op, rest))
        if op in ('movl', 'movq'):
            registers[name(args[1])] = value(args[0])
        elif op in ('mov', 'movz'):
            registers[name(args[0])] = value(args[1])
        elif op in ('decl', 'decq', 'subs'):
            registers[name(args[0])] -= 1
            zero = registers[name(args[0])] == 0
        elif op in ('callq', 'bl'):
            stack.append(at)
            at = labels[rest] + 1
        elif op == 'jmp' or op in ('jne', 'b.ne') and not zero:
            at = labels[rest] + 1
        elif op in ('retq', 'ret'):
            if not stack:
                return out
            at = stack.pop()


count = lambda code: collections.Counter(op for op, _ in code)
wide = lambda code: sum('zmm' in rest for _, rest in code)

print('ML-KEM, x86-64')
for name, width in ('avx2', 'y'), ('avx512y', 'y'), ('avx512', 'z'):
    t = kem_x86.Target(name, width, 32)
    f = kem_x86.Routine(t, 'bounds', '', 4)
    most = lambda vecs: max(max(x.bound) for x in vecs.values())
    forward = [most(f.forward({r: kem_x86.Vec(f.v(), f.turned(r), b) for r in range(f.regs)}, range(7, 0, -1))) for b in (2, 3, kem_x86.Q // 2 + 1)]
    row = f.rows(range(f.regs), *f.args[1:], kem_x86.POLY)
    print(f'  {name}: NTT of noise and of a ciphertext within {max(forward)} (stated: {kem_x86.HAT}), row within {most(row)}, inverse NTT within {most(f.inverse(row, range(1, 8)))}')
row, inverse = (executed('x86_64/kem_avx512', f'fastpq_kem_{s}_avx512', r9=3) for s in ('compress10', 'row_inverse'))
forward = count(executed('x86_64/kem_avx512', 'fastpq_kem_forward_avx512'))
shuffles = 'vpunpckldq vpunpckhdq vshufps vshufi64x2 vpermi2d'.split()
print(f'  a row of an ML-KEM-768 ciphertext: {len(row)} instructions')
print(f'  products by roots in the inverse NTT: {32 * ((count(inverse)["vpmulhw"] - 8) // 2 + 8)} words, the twist included')
print(f'  exchanges in an NTT and its inverse: {sum(c[s] for c in (forward, count(inverse)) for s in shuffles) // 8}, with an index register: {forward["vpermi2d"] // 8}')

print('ML-KEM, Neon')
file = File(A64(), 'bounds', '')
top = max([kem_a64.noise(file, eta) for eta in (2, 3)] + [kem_a64.expand(file, d) for d in (10, 11)])
print(f'  NTT within {kem_a64.low_layers(file, top, False)} (stated: {kem_a64.HAT})')
for k in 2, 3, 4:
    print(f'  k = {k}: inverse NTT within {kem_a64.middle(File(A64(), "bounds", ""), kem_a64.row(file, k, kem_a64.HAT, False), False)}')

print('ML-DSA')
q = dsa_ring_x86.Q
high = size = 2 ** 19
for _ in range(8):  # a product lies in [-e, q + e] on x86-64 and in [-q/2 - e, q/2 + e] on Neon
    high += q + high * q / 2 ** 33
    size += q / 2 + size * q / 2 ** 32
print(f'  NTT within {high / q:.2f} q on x86-64 and {size / q:.2f} q on Neon; 2^31 = {2 ** 31 / q:.1f} q')
for n, symbol, rounds in (44, 'product2', 12), (65, 'product4', 0), (87, 'product2', 19):
    code = executed('x86_64/dsa_avx512', f'fastpq_dsa_{symbol}_avx512', ax=rounds)
    print(f'  ML-DSA-{n}: a product with c takes {wide(code)} instructions on 512 bits, {len(code)} in all')
code = executed('x86_64/dsa_avx512', 'fastpq_dsa_transform_avx512')
print(f'  an NTT takes {wide(code)} instructions on 512 bits, {len(code)} in all')
c = count(executed('x86_64/dsa_avx512', 'fastpq_dsa_row_avx512', cx=4))
print(f'  inverse NTT, 512 bits: {(c["vpmulld"] - c["vpsrld"]) // 2} Shoup multiplications and {c["vpsrld"]} reductions by one product')
c = sum((count(executed('aarch64/dsa_wide', f'fastpq_dsa_row_{s}_wide')) for s in ('head', 'tail')), collections.Counter())
print(f'  inverse NTT, Neon: {c["sqrdmulh"]} multiplications')
