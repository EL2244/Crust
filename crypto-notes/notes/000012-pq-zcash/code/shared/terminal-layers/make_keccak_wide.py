#!/usr/bin/env python3
"""Writes the AVX-512 assembly of keccak_wide.h, which runs eight Keccak-p[1600] permutations together.

Registers zmm0-24 hold the 25 lanes of the state, one to a register and one permutation to each 64-bit part;
zmm25-31 are scratch. A round is a macro whose first 25 arguments are the registers of lanes 0 to 24 (lane x + 5 y)
and whose last is the offset of the round constant from rdx. The step pi moves nothing, as the next round names the
registers in another order. After four rounds, moves put the lanes back in order before the loop repeats.

kx_c runs all rounds but the last. Each function loads its lanes, calls kx_c, runs the last round and stores its
outputs. KA is a full round; KD computes only lanes 0 to 3, and KE only lane 4.
"""

import os

L = ['\\' + c for c in 'abcdefghijklmnopqrstuvwxy']  # the macro arguments for lanes 0 to 24
RHO = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
PI = [(x + 3 * y) % 5 + 5 * x for y in range(5) for x in range(5)]  # lane i after pi is lane PI[i] before
# M a,b: b = a.  X a,b,c: c ^= a ^ b.  H a,b,c: c ^= ~b & a.  R n,a,b: b = a rotated left by n.
# S n,a: a rotated left by 8 (n = 0) or 56 (n = 64), by a byte shuffle, which Intel cores run on another port
SHORT = [
    ['.macro M a,b', r'vmovdqa64 %zmm\a,%zmm\b', '.endm'],
    ['.macro X a,b,c', r'vpternlogq $0x96,%zmm\a,%zmm\b,%zmm\c', '.endm'],
    ['.macro H a,b,c', r'vpternlogq $0xD2,%zmm\a,%zmm\b,%zmm\c', '.endm'],
    ['.macro R n,a,b', r'vprolq $\n,%zmm\a,%zmm\b', '.endm'],
    ['.macro S n,a', r'vpshufb kx_s+\n(%rip),%zmm\a,%zmm\a', '.endm'],
]
SHUFFLES = ['.pushsection .rodata', '.p2align 6', 'kx_s:.rept 4', '.quad 0x0605040302010007,0x0e0d0c0b0a09080f']
SHUFFLES += ['.endr', '.rept 4', '.quad 0x0007060504030201,0x080f0e0d0c0b0a09', '.endr', '.popsection']
IOTA = r'vpxorq \z(%rdx){1to8},%zmm\a,%zmm\a'
parity = lambda x: 25 + x % 5  # the register of the parity of column x
rotate = lambda i: {8: f'S 0,{L[i]}', 56: f'S 64,{L[i]}'}.get(RHO[i], f'R {RHO[i]},{L[i]},{L[i]}')


def macro(name, body):
    return [f'.macro {name} ' + ','.join('abcdefghijklmnopqrstuvwxyz')] + body + ['.endm']


def parities():
    """The parity of each column x, into register 25 + x."""
    o = []
    for x in range(5):
        o += [f'M {L[x]},{parity(x)}', f'X {L[x + 10]},{L[x + 5]},{parity(x)}']
    return o + [f'X {L[x + 20]},{L[x + 15]},{parity(x)}' for x in (1, 4, 2, 0, 3)]


def theta_rho(lanes, now):
    """Applies theta to the given lanes and rho to those of them in now. Column x takes the parity of column x - 1
    and the rotated parity of column x + 1. The rotated parities alternate between registers 30 and 31, one column
    ahead."""
    order = [x for x in (0, 3, 1, 4, 2) if any(i % 5 == x for i in lanes)]
    o = [f'R 1,{parity(order[0] + 1)},30']
    for n, x in enumerate(order):
        if n + 1 < len(order):
            o.append(f'R 1,{parity(order[n + 1] + 1)},{31 - n % 2}')
        for i in range(x, 25, 5):
            if i in lanes:
                o.append(f'X {30 + n % 2},{parity(x - 1)},{L[i]}')
                if i in now and RHO[i]:
                    o.append(rotate(i))
    return o


def chi(y, between=()):
    """Chi on row y, in place, with copies of its first two lanes. One instruction of between follows each step."""
    b, t = [L[i] for i in PI[5 * y : 5 * y + 5]], 25 + 2 * (y % 2)
    o, wide = [f'M {b[0]},{t}', f'M {b[1]},{t + 1}'], b + [t, t + 1]
    for x in range(5):
        o += [f'H {wide[x + 2]},{wide[x + 1]},{wide[x]}'] + list(between[x : x + 1])
    return o


def whole_round():
    """The rotations for rows 3 and 4 wait until chi on the row before, to spread the load over the ports."""
    late = lambda y: [rotate(i) for i in PI[5 * y : 5 * y + 5]]
    o = parities() + theta_rho(range(25), PI[:15])
    return o + chi(0) + [IOTA] + chi(1) + chi(2, late(3)) + chi(3, late(4)) + chi(4)


def first_four():
    o = chi(0)
    return parities() + theta_rho(PI[:5], PI[:5]) + [o[0]] + o[2:6] + [IOTA]


def fifth():
    o, lanes = chi(0), [PI[0], PI[1], PI[4]]
    return parities() + theta_rho(lanes, lanes) + o[:2] + [o[6]]


# ORDER[r][i]: the register that holds lane i before round r of four
ORDER = [list(range(25))]
for _ in range(4):
    ORDER.append([ORDER[-1][i] for i in PI])
call = lambda name, r: f'{name} ' + ','.join(map(str, ORDER[r] + [8 * r]))


def restore():
    """Moves every lane i back to register i, one cycle of the permutation after another, through zmm31."""
    o, done = [], {0}
    for start in range(25):
        if start not in done:
            o.append(f'M {start},31')
            at = start
            while ORDER[4][at] != start:
                done.add(at)
                o.append(f'M {ORDER[4][at]},{at}')
                at = ORDER[4][at]
            done.add(at)
            o.append(f'M 31,{at}')
    return o


def load(first, last, pointer):
    lanes = ','.join(map(str, range(first, last + 1)))
    return [f'.irp i,{lanes}', f'vmovdqu64 64*(\\i-{first})(%{pointer}),%zmm\\i', '.endr']


def function(name, loads, last_round, outputs):
    o = ['.p2align 4', f'{name}:endbr64'] + loads + ['call kx_c', call(last_round, 3)]
    return o + [f'vmovdqu64 %zmm{ORDER[4][w]},{64 * n}(%rsi)' for n, w in enumerate(outputs)] + ['ret']


mixed = load(0, 3, 'rsi') + load(4, 19, 'rdi') + ['vmovdqu64 (%rcx),%zmm20']
mixed += ['.irp i,21,22,23,24', r'vpxorq %xmm\i,%xmm\i,%xmm\i', '.endr']
parts = SHORT + [macro('KA', whole_round()), macro('KD', first_four()), macro('KE', fifth()), SHUFFLES]
parts += [
    ['.pushsection .text', '.p2align 6'],
    ['1:' + call('KA', 3)] + restore() + ['add $32,%rdx'],
    # the loop ends when the constant of the next round has the low byte 08
    ['kx_c:' + call('KA', 0), call('KA', 1), call('KA', 2), 'cmpb $8,24(%rdx)', 'jne 1b', 'ret'],
    function('kx_a', load(0, 24, 'rdi'), 'KA', range(25)),
    function('kx_d', load(0, 24, 'rdi'), 'KD', range(4)),
    function('kx_e', load(0, 24, 'rdi'), 'KE', [4]),
    function('kx_b', mixed, 'KD', range(4)),
    ['.popsection'] + ['.purgem ' + m for m in 'MXHRS'],
]
path = os.path.dirname(os.path.abspath(__file__)) + '/keccak_wide.h'
head = open(path).read().split('\nasm(\n')[0]
strings = ''.join('"%s"\n' % ''.join(l.replace('\\', '\\\\') + '\\n' for l in part) for part in parts)
open(path, 'w').write(head + '\nasm(\n' + strings + ');\n')
