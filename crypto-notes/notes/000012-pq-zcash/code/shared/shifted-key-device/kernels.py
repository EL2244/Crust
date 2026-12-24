# Writes kernels.s: a row of the matrix product, and the product of a challenge with a short polynomial,
# for a Cortex-M4.
#
# Run as `python3 kernels.py`; it writes kernels.s in the current directory. The three functions in
# kernels.s are row_mul, row_mul_add and small_mul.
#
# Method. row_mul and row_mul_add compute, for each of the 256 coefficients, a sum of seven 32-bit
# products (eight for row_mul_add). The sum is a 64-bit signed accumulator, reduced by one Montgomery
# step: the high word of sum + (sum * -q^-1 mod 2^32) * q is congruent to sum * 2^-32 modulo q.
# small_mul keeps the product as 256 signed bytes. It adds the listed 256-byte polynomials four bytes at
# a time with uadd8, and multiplies by X between the four passes (Horner's rule).

Q = 8380417
NQINV = -pow(Q, -1, 2**32) % 2**32


def fn(name, body):
    """Wrap the instruction lines `body` as the global Thumb function `name`.

    The function gets a separate section .text.<name>. It saves r4-r11 and lr on entry, restores them
    and returns on exit, and ends with a literal pool (.ltorg) for the 'ldr rX,=constant' loads.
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
        ]
        + body
        + ['pop {r4-r11,pc}', '.ltorg']
    )


def row(extra):
    """Return the body of row_mul (extra = 0) or row_mul_add (extra = 1).

    r0: the row, seven words a coefficient. r1: eight polynomials of 256 words (1024 bytes) each, of
    which the last takes the result. r2 (extra only): the multipliers for the last one's old value,
    one word a coefficient, read in order.

    For each coefficient c, word c of polynomial 7 becomes the Montgomery reduction of
    sum over j < 7 of row[c][j] * poly_j[c], plus r2[c] * (old poly_7[c]) when `extra` is set.

    Registers: r0 the row, r1 polynomials 0-3, r3 polynomials 4-7 (r1 + 4096), r4:r5 the 64-bit
    accumulator (low, high), r12 q, lr -q^-1 mod 2^32, r6-r11 three pairs of operands at a time. s0
    holds the end value of r1 (r1 + 1024). Each loop iteration does four coefficients, hence the row
    pointer advances by 4 * 28 = 112 bytes and the polynomial pointers by 16.
    """
    mat, polys, upper, mult, lo, hi, q_reg, qinv_reg = 'r0', 'r1', 'r3', 'r2', 'r4', 'r5', 'r12', 'lr'
    tmp = ['r%d' % i for i in range(6, 12)]
    code = [
        'ldr %s,=%d' % (q_reg, Q),
        'ldr %s,=%d' % (qinv_reg, NQINV),
        'add %s,%s,#4096' % (upper, polys),
        # loop bound: r1 after 256 coefficients, kept in s0 since r6 is reused below
        'add r6,%s,#1024' % polys,
        'vmov s0,r6',
        '1:',
    ]
    for coef in range(4):
        # Operand pairs: word j of this coefficient of the row, and this coefficient of polynomial j
        # (polynomials 0-3 from r1, 4-6 from r3).
        pairs = [
            ('[%s,#%d]' % (mat, 28 * coef + 4 * j), '[%s,#%d]' % ((polys, upper)[j // 4], 1024 * (j % 4) + 4 * coef))
            for j in range(7)
        ]
        # the result slot in polynomial 7
        dest = '[%s,#%d]' % (upper, 3072 + 4 * coef)
        if extra:
            # the next multiplier (post-incremented) times the old value of the result slot
            pairs.append(('[%s],#4' % mult, dest))
        # Load three pairs into r6-r11, then multiply-accumulate them; the very first product starts
        # the accumulator with smull.
        for start in range(0, len(pairs), 3):
            group = pairs[start : start + 3]
            for i, (a_addr, b_addr) in enumerate(group):
                code += ['ldr %s,%s' % (tmp[2 * i], a_addr), 'ldr %s,%s' % (tmp[2 * i + 1], b_addr)]
            for i in range(len(group)):
                code.append('%s %s,%s,%s,%s' % ('smlal' if start + i else 'smull', lo, hi, tmp[2 * i], tmp[2 * i + 1]))
        # Montgomery step: r6 = low * (-q^-1), then accumulator += r6 * q clears the low word;
        # the high word is the result.
        code += ['mul r6,%s,%s' % (lo, qinv_reg), 'smlal %s,%s,r6,%s' % (lo, hi, q_reg), 'str %s,%s' % (hi, dest)]
    return code + [
        'add %s,#112' % mat,
        'add %s,#16' % upper,
        'add %s,#16' % polys,
        'vmov r6,s0',
        'cmp %s,r6' % polys,
        'bne 1b',
    ]


def small():
    """Return the body of small_mul.

    r0: 256 signed bytes, zero on entry, which take the result. r1: four lists of word-aligned
    addresses, each ended by 0. Returns the address after the lists.

    The challenge is split by exponent modulo 4, so that every load is aligned:
    r = X(X(X c3 + c2) + c1) + c0, with bytes added four at a time. The first list is c3, the last c0.
    Each pass multiplies r by X and then adds, with uadd8, the 256 bytes at every address of the
    next list.

    Registers: r3-r10 hold one block of 32 bytes of r, r2/r11/r12/lr the words being added, r0 the
    current address, r1 the list pointer. s0 holds the result address, s1 the start of the current
    list, s2 the byte that wraps round, s3 the pass counter.
    """
    acc = ['r%d' % i for i in range(3, 11)]
    tmp = ['r2', 'r11', 'r12', 'lr']
    code = [
        'vmov s0,r0',
        'vmov s1,r1',
        # four passes, one a list
        'movs r2,#4',
        '1:',
        'vmov s3,r2',
        # X^256 = -1: byte 255 comes back as byte 0 negated; keep it in the top byte of s2
        'vmov r0,s0',
        'ldrb r2,[r0,#255]',
        'rsb r2,r2,#0',
        'lsl r2,#24',
        'vmov s2,r2',
    ]
    # Blocks from the top down, so the word below a block (r2) is read before it is shifted.
    for block in range(7, -1, -1):
        code += (
            ['vmov r0,s0']
            + ['ldr %s,[r0,#%d]' % (acc[i], 32 * block + 4 * i) for i in range(8)]
            + ['ldr r2,[r0,#%d]' % (32 * block - 4) if block else 'vmov r2,s2']
        )
        # Multiply by X: every byte moves up one place, and the top byte of the word below comes in.
        for i in range(7, -1, -1):
            code += ['lsl %s,#8' % acc[i], 'orr %s,%s,%s,lsr #24' % (acc[i], acc[i], acc[i - 1] if i else 'r2')]
        # Add this block of each polynomial of the list; an empty list skips to the store.
        code += ['vmov r1,s1', 'ldr r0,[r1],#4', 'cbz r0,3f', '2:']
        for half in (0, 4):
            # Four words at a time; the second half also fetches the next address.
            code += ['ldr %s,[r0,#%d]' % (tmp[i], 32 * block + 4 * (half + i)) for i in range(4)] + [
                'ldr r0,[r1],#4'
            ] * (half > 0)
            code += ['uadd8 %s,%s,%s' % (acc[half + i], acc[half + i], tmp[i]) for i in range(4)]
        code += ['cmp r0,#0', 'bne 2b', '3:', 'vmov r0,s0'] + [
            'str %s,[r0,#%d]' % (acc[i], 32 * block + 4 * i) for i in range(8)
        ]
    # r1 now points after the list's 0; it starts the next list, and is returned after the last.
    return code + ['vmov s1,r1', 'vmov r2,s3', 'subs r2,#1', 'bne 1b', 'mov r0,r1']


if __name__ == '__main__':
    # Header, then the three functions, written to kernels.s.
    o = ['// written by kernels.py', '.syntax unified', '.thumb', '.fpu fpv4-sp-d16']
    o += fn('row_mul', row(0)) + fn('row_mul_add', row(1)) + fn('small_mul', small())
    open('kernels.s', 'w').write('\n'.join(o) + '\n')
