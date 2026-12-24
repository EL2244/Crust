# Writes ntt_asm.s: the NTT of FIPS 204 (q = 8380417, 256 coefficients of 32 bits) and its inverse for a Cortex-M4.
# Run as `python3 ntt_asm.py`; the file is written to the current directory.
#
# Butterflies use signed Montgomery products (smull, mul, smlal) with the constant -q^-1 mod 2^32. Layers are merged
# three, three and two at a time; FPU registers hold the roots (a method of Abdulrahman et al., ePrint 2022/112). The
# three-layer passes keep eight coefficients in r1..r8, the two-layer pass four in r1..r4. The roots come from a table
# of words, ordered as they are used.
#
# Registers in the emitted code:
#   r0      pointer to the 256 coefficients; it advances within a pass and is put back after it
#   r1..r8  coefficients (C); in the two-layer pass r5..r7 hold roots and r8 the loop's end
#   r9      q;  r10  -q^-1 mod 2^32
#   r11     low word of a product; also a scratch register for loop ends and the table pointer
#   r12     scratch of a product (u)
#   lr      the current root (w), or the table pointer in the two-layer pass
#   s0..s6  roots of a three-layer pass;  s7  the inverse's final factor
#   s8      pointer into the root table;  s9, s10  loop ends (r11 is clobbered by each product)
Q = 8380417
R = 2**32 % Q
NQINV = -pow(Q, -1, 2**32) % 2**32

# The representative of v modulo Q in (-Q/2, Q/2].
cen = lambda v: v % Q - Q * (v % Q > Q // 2)

# Z[i] = 1753^brv8(i) * 2^32 mod q, centred: the roots of FIPS 204 in bit-reversed order, in Montgomery form.
Z = [cen(pow(1753, int(format(i, '08b')[::-1], 2), Q) * R) for i in range(256)]
F = pow(256, -1, Q) * R * R % Q  # the inverse leaves a factor 2^32, which cancels one pointwise Montgomery product
C = ['r%d' % i for i in range(1, 9)]
P, q, qi, t, u, w = 'r0', 'r9', 'r10', 'r11', 'r12', 'lr'

# d = a * z / 2^32 mod q (Montgomery product). smull puts a * z in d:t; mul takes
# m = t * (-q^-1) mod 2^32 into u; smlal adds m * q, which clears the low word, so d holds the high word.
mont = lambda d, a, z: [
    'smull %s,%s,%s,%s' % (t, d, a, z),
    'mul %s,%s,%s' % (u, t, qi),
    'smlal %s,%s,%s,%s' % (t, d, u, q),
]

# Cooley-Tukey butterfly: b' = b * z / 2^32, then a = a + b', b = a - 2 b' (the old a minus b').
ct = lambda a, b, z: mont(b, b, z) + ['add %s,%s,%s' % (a, a, b), 'sub %s,%s,%s,lsl #1' % (b, a, b)]

# Gentleman-Sande butterfly: u = a - b, a = a + b, b = u * z / 2^32.
gs = lambda a, b, z: ['sub %s,%s,%s' % (u, a, b), 'add %s,%s,%s' % (a, a, b)] + mont(b, u, z)


def three(bf, inv, last=False):
    """Emit three merged layers of butterflies bf (ct or gs) on the eight coefficients in C = r1..r8.

    Each tree node is (root index k, first register, distance): root s0 pairs C[i] with C[i+4], s1 and s2
    pair at distance 2 within each half, s3..s6 at distance 1. Each root is copied to lr before its butterflies.
    inv runs the levels from distance 1 to distance 4. last then multiplies C[0..3] by s7, the inverse's
    final factor (the other four have it folded into their root s0).
    """
    # root k of the 7 in s0..s6 serves the pairs of node k in a binary tree over the 8 registers
    out = []
    levels = [[(0, 0, 4)], [(1, 0, 2), (2, 4, 2)], [(3, 0, 1), (4, 2, 1), (5, 4, 1), (6, 6, 1)]]
    for level in levels[::-1] if inv else levels:
        for node, first, dist in level:
            out.append('vmov %s,s%d' % (w, node))
            for i in range(first, first + dist):
                out += bf(C[i], C[i + dist], w)
    if last:
        out.append('vmov %s,s7' % w)
        for i in range(4):
            out += mont(C[i], C[i], w)
    return out


# Load C[i] from [r0 + s * i] for i < 8.
ld = lambda s: ['ldr %s,[r0,#%d]' % (C[i], s * i) for i in range(8)]

# Store C[1..7] back at [r0 + s * i], then C[0] at [r0], advancing r0 by one coefficient.
st = lambda s: ['str %s,[r0,#%d]' % (C[i], s * i) for i in range(1, 8)] + ['str %s,[r0],#4' % C[0]]


def outer(bf, inv):  # layers with distances 128, 64, 32
    """Emit the pass over the distances 128, 64 and 32 coefficients (strides of 128 bytes).

    Loop 1 runs 32 times, on the coefficients j, j+32, ..., j+224 for j < 32, with the roots in s0..s6
    (and s7 in the inverse, where inv also sets last). s9 holds the loop's end; r0 is put back after it.
    """
    return (
        ['add r11,r0,#128', 'vmov s9,r11', '1:']
        + ld(128)
        + three(bf, inv, inv)
        + st(128)
        + ['vmov r11,s9', 'cmp r0,r11', 'bne 1b', 'sub r0,#128']
    )


def middle(bf, inv):  # distances 16, 8, 4; s8 points into the table
    """Emit the pass over the distances 16, 8 and 4 coefficients (strides of 16 bytes).

    Loop 2 runs over 8 blocks of 32 coefficients: it loads the block's 7 roots from s8 into s0..s6 and
    advances s8. Loop 3 runs 4 times within a block, on the coefficients j, j+4, ..., j+28; then r0 skips
    the remaining 112 bytes of the block. s9 and s10 hold the ends of loops 3 and 2; r0 is put back after it.
    """
    return (
        [
            'add r11,r0,#1024',
            'vmov s10,r11',
            '2:vmov r11,s8',
            'vldm r11!,{s0-s6}',
            'vmov s8,r11',
            'add r11,r0,#16',
            'vmov s9,r11',
            '3:',
        ]
        + ld(16)
        + three(bf, inv)
        + st(16)
        + ['vmov r11,s9', 'cmp r0,r11', 'bne 3b', 'add r0,#112', 'vmov r11,s10', 'cmp r0,r11', 'bne 2b', 'sub r0,#1024']
    )


def inner(bf, inv):  # distances 2, 1; lr points into the table
    """Emit the pass over the distances 2 and 1, four coefficients at a time in r1..r4.

    Each group of four loads three roots from lr into r5..r7: r5 pairs r1, r3 and r2, r4; r6 pairs r1, r2;
    r7 pairs r3, r4. inv puts the distance 1 first. Loop 4 does two groups per turn, 32 turns, with its end
    in r8. The table pointer starts from s8 and is saved back there; r0 is put back after the pass.
    """
    layers = [bf('r1', 'r3', 'r5') + bf('r2', 'r4', 'r5'), bf('r1', 'r2', 'r6') + bf('r3', 'r4', 'r7')]
    quad = ['ldm r0,{r1-r4}', 'ldm lr!,{r5-r7}'] + sum(layers[::-1] if inv else layers, []) + ['stm r0!,{r1-r4}']
    return ['add r8,r0,#1024', 'vmov lr,s8', '4:'] + quad + quad + ['cmp r0,r8', 'bne 4b', 'vmov s8,lr', 'sub r0,#1024']


# The 7 roots of a three-layer subtree at node k of the root tree (root k, then its two children and four
# grandchildren), as z gives them; the order of s0..s6 in three().
tree = lambda k, z: [z(k), z(2 * k), z(2 * k + 1)] + [z(4 * k + i) for i in range(4)]


def mirror(k):  # the inverse runs through each layer's roots backwards, negated
    """Return the root that the inverse uses at tree node k: -Z of the index at the mirrored place of k's layer.

    The layer of k holds the indices first..2*first-1; 3*first-1-k reverses k within it.
    """
    first = 1 << k.bit_length() - 1
    return -Z[3 * first - 1 - k]


fz = lambda k: Z[k]

# Root table of ntt, in the order of use: 7 roots of the outer pass (loaded first into s0..s6), 7 for each of
# the 8 middle blocks, then 3 for each of the 64 inner groups (distance 2, then the two at distance 1).
T = (
    tree(1, fz)
    + sum((tree(8 + b, fz) for b in range(8)), [])
    + sum(([Z[64 + b], Z[128 + 2 * b], Z[129 + 2 * b]] for b in range(64)), [])
)

# Root table of intt, in its order of use: 3 for each inner group, 7 for each middle block, then the 8 words
# of s0..s7 for the outer pass.
U = sum(([mirror(64 + b), mirror(128 + 2 * b), mirror(129 + 2 * b)] for b in range(64)), []) + sum(
    (tree(8 + b, mirror) for b in range(8)), []
)
# The last butterflies' root s0 takes the final factor F / 2^32 as well, so its outputs need no more products;
# s7 = F scales the other four registers.
top = tree(1, mirror)
top[0] = cen(top[0] * F * pow(R, -1, Q))
U += top + [cen(F)]


def fn(name, tab, body):
    """Emit the function name around body, and its root table tab as name_z in .rodata, 8 words per line.

    The prologue saves r4-r11 and lr and sets r9 = q, r10 = -q^-1 mod 2^32 and r11 = the table's address;
    the literal pool follows the return.
    """
    return (
        [
            '.section .text.%s,"ax"' % name,
            '.global ' + name,
            '.type %s,%%function' % name,
            '.thumb_func',
            '.align 2',
            name + ':',
            'push {r4-r11,lr}',
            'ldr r9,=%d' % Q,
            'ldr r10,=%d' % NQINV,
            'ldr r11,=%s_z' % name,
        ]
        + body
        + ['pop {r4-r11,pc}', '.ltorg', '.section .rodata.%s,"a"' % name, '.align 2', name + '_z:']
        + ['.word ' + ','.join(str(x) for x in tab[i : i + 8]) for i in range(0, len(tab), 8)]
    )


o = ['// written by ntt_asm.py', '.syntax unified', '.thumb', '.fpu fpv4-sp-d16']
# ntt: outer roots into s0..s6, s8 at the rest of the table; then the passes from distance 128 down to 1.
o += fn('ntt', T, ['vldm r11!,{s0-s6}', 'vmov s8,r11'] + outer(ct, 0) + middle(ct, 0) + inner(ct, 0))
# intt: the passes from distance 1 up to 128; s8 ends at the last 8 words, which are loaded into s0..s7.
o += fn('intt', U, ['vmov s8,r11'] + inner(gs, 1) + middle(gs, 1) + ['vmov r11,s8', 'vldm r11,{s0-s7}'] + outer(gs, 1))
open('ntt_asm.s', 'w').write('\n'.join(o) + '\n')
