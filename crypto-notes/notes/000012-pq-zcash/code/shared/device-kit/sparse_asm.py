"""Writes the sparse.h kernels to sparse_asm.s in Thumb-2 assembly for the Cortex-M4.

Run as python3 sparse_asm.py; it writes sparse_asm.s in the current directory.

Both kernels multiply by a polynomial c in Z[X]/(X^256 + 1) with n terms +X^pos or -X^pos,
given as halfword offsets (for sparse_shorts, 512 - 256 neg - pos). Each kernel keeps eight accumulators in
r4-r11 (the list A), walks the offsets once, and at each term adds eight consecutive
entries of a table. At the end it stores r4-r11 to o[0..7].
sparse_bytes adds whole words of a table, so the offset alone chooses the table entries
and their sign. sparse_shorts multiplies halfwords by +1 or -1 with smlabb/smlatb, and folds
the wrap X^256 = -1 into the start index and the sign.
"""

# The eight accumulators; A[j] becomes o[j].
A = ['r%d' % reg_number for reg_number in range(4, 12)]


def fn(name, o):
    """The lines of the function `name` with the instructions `o` as its body.

    It places the function in its own section as a global Thumb function. The prologue pushes
    r0 (the output pointer) with r4-r11 and lr, 40 bytes, so a fifth argument is at
    [sp,#40] in the body. The epilogue pops the output pointer, stores r4-r11 to its
    eight words and returns.
    """
    return (
        [
            '.section .text.%s,"ax"' % name,
            '.global ' + name,
            '.type %s,%%function' % name,
            '.thumb_func',
            '.align 2',
            name + ':',
            'push {r0,r4-r11,lr}',
        ]
        + o
        + ['pop {r0}', 'stm r0,{r4-r11}', 'pop {r4-r11,pc}']
    )


# Sets the accumulators r4-r11 to 0.
zero = ['mov %s,#0' % reg for reg in A]

# sparse_bytes(o, t, off, n): one term. r0 = t + the next offset; words 0-7 from there are added to r4-r11.
# r1 table, r2 offsets, r3 their end
term = ['ldrh r0,[r2],#2', 'add r0,r1'] + sum(
    (
        [
            'ldr r12,[r0,#%d]' % (8 * pair),
            'ldr lr,[r0,#%d]' % (8 * pair + 4),
            'add %s,r12' % A[2 * pair],
            'add %s,lr' % A[2 * pair + 1],
        ]
        for pair in range(4)
    ),
    [],
)
# The loop tests at its end, so it runs at least once: n must be at least 1.
b = zero + ['add r3,r2,r3,lsl #1', '1:'] + term + ['cmp r2,r3', 'bne 1b']

# sparse_shorts(o, t, off, n, b): t holds -v[248..255] and then v[0..255], as halfwords.
# r4-r11, r12, lr and r0-r3 are all in use, so the end of the offsets and b + 7 live in s0 and s1.
# r1 table + 2 (8 + place), r2 offsets, s0 their end, s1 = place + 7; an offset is 512 - 256 neg - pos
h = zero + [
    'ldr r12,[sp,#40]',  # r12 = place b, the fifth argument
    'add r3,r2,r3,lsl #1',
    'vmov s0,r3',  # s0 = end of the offsets
    'add r1,r1,r12,lsl #1',
    'add r1,#16',  # r1 = address of v[b]
    'add r12,#7',
    'vmov s1,r12',  # s1 = b + 7
    '1:ldrh r0,[r2],#2',
    'vmov r12,s1',
    # offset - 1 is 511 - pos for +X^pos and 255 - pos for -X^pos: bit 8 gives the sign,
    # and the complement of its low byte is pos.
    'sub r0,#1',
    'sbfx r3,r0,#8,#1',
    'orr r3,#1',
    'mvn r0,r0',
    'uxtb r0,r0',  # r3 = -sign, r0 = pos
    # If pos > b + 7, the start index b - pos is below -7: use pos - 256 and flip the sign,
    # since X^256 = -1. Otherwise indices down to -7 fall in the -v[248..255] prefix.
    'cmp r0,r12',
    'itt hi',
    'subhi r0,#256',
    'neghi r3,r3',
    'sub r0,r1,r0,lsl #1',  # r0 = address of v[b - pos]
]
# r4-r11 += r3 times the halfwords j = 0..7 from r0: bottom and top halves of four words.
for k in (0, 2):
    h += [
        'ldr r12,[r0,#%d]' % (4 * k),
        'ldr lr,[r0,#%d]' % (4 * k + 4),
        'smlabb %s,r12,r3,%s' % (A[2 * k], A[2 * k]),
        'smlatb %s,r12,r3,%s' % (A[2 * k + 1], A[2 * k + 1]),
        'smlabb %s,lr,r3,%s' % (A[2 * k + 2], A[2 * k + 2]),
        'smlatb %s,lr,r3,%s' % (A[2 * k + 3], A[2 * k + 3]),
    ]
# The sums were taken with -sign, so negate them at the end.
h += ['vmov r0,s0', 'cmp r2,r0', 'bne 1b'] + ['neg %s,%s' % (reg, reg) for reg in A]

open('sparse_asm.s', 'w').write(
    '\n'.join(
        ['// written by sparse_asm.py', '.syntax unified', '.thumb', '.fpu fpv4-sp-d16']
        + fn('sparse_bytes', b)
        + fn('sparse_shorts', h)
    )
    + '\n'
)
