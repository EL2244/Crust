"""Writes kernels.s and second.s: the inner loops of the signer for a Cortex-M4, and the transform of device-kit
for a second prime.

Run as a script, `python3 kernels.py`. It changes to the script's folder and writes both files there.

kernels.s holds six functions. Each is built as a list of assembler lines in unified Thumb-2 syntax and wrapped
by fn in a prologue and an epilogue:
  row_mul, row_mul_add  one row of (A | b0) times eleven transforms, with Montgomery reduction modulo Q;
  conj_mul, conj_mul2   add the product of a conjugated transform and a transform, modulo Q and modulo P;
  product16             multiplies a 224-bit mantissa with an exponent by 16 nonzero words;
  moved                 a 64-bit sum of products, with one operand read backwards.

second.s comes from the source of device-kit's ntt_asm.py, which writes the transform modulo Q = 8380417 with the
root 1753. This script swaps in the prime P = 8383489, the root ROOT, the names ntt2 and intt2, the output file
second.s and the header line, then runs the edited source.
"""

import os

HERE = os.path.dirname(os.path.abspath(__file__))
Q = 8380417
P = 8383489
# The first g^((P - 1) / 512) with g = 2, 3, ... whose 256th power is -1 mod P: a primitive 512th root of unity,
# as the transform of 256 coefficients needs.
ROOT = next(root for root in (pow(g, (P - 1) // 512, P) for g in range(2, 99)) if pow(root, 256, P) == P - 1)
src = open(HERE + '/../../../shared/device-kit/ntt_asm.py').read()
# Each pattern must occur in ntt_asm.py; every occurrence is replaced.
for a, b in (
    ('Q = 8380417', 'Q = %d' % P),
    ('1753', str(ROOT)),
    ("'ntt'", "'ntt2'"),
    ("'intt'", "'intt2'"),
    ("'ntt_asm.s'", "'second.s'"),
    ('by ntt_asm.py', 'by kernels.py'),
):
    assert a in src, a
    src = src.replace(a, b)
# -q^-1 mod 2^32, the factor of a Montgomery reduction by 2^32 modulo q.
neg = lambda q: -pow(q, -1, 2**32) % 2**32


def fn(name, body):
    """Wraps the lines body as a global Thumb function name, in its own section .text.<name>.

    The function saves r4-r11 and lr on entry and returns by popping them into r4-r11 and pc. A literal pool
    (.ltorg) follows, for the constants loaded with 'ldr rX,=value' in body.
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
    """Body of row_mul (extra = 0) and row_mul_add (extra = 1): one row of the matrix times a vector, modulo Q.

    r0: a row of (A | b0), eleven words a coefficient: the eleven entries for coefficient n sit at r0 + 44 n.
    r1: twelve polynomials h of 256 words (1024 bytes) each, one after another.
    Sets h[11] = row . h[0..10], plus h[10] h[11] with extra (h[11] is read before it is written). Each sum is
    divided by 2^32 modulo Q by Montgomery reduction, and is left as a representative, not reduced to [0, Q).

    Registers: r1, r2 = r1 + 4096, r3 = r2 + 4096 each point at four of the polynomials; r4:r5 is the 64-bit sum;
    r12 = Q; lr = -Q^-1 mod 2^32; r6-r11 take three pairs of operands at a time, and r6 is also scratch.
    s0 holds the end of h[0], r1 + 1024, since no core register is free. The loop takes two coefficients a pass,
    so it runs 128 times.
    """
    base = ['r1', 'r2', 'r3']
    lo, hi, q_reg, qinv_reg = 'r4', 'r5', 'r12', 'lr'
    operands = ['r%d' % i for i in range(6, 12)]
    asm = [
        'ldr %s,=%d' % (q_reg, Q),
        'ldr %s,=%d' % (qinv_reg, neg(Q)),
        'add r2,r1,#4096',
        'add r3,r2,#4096',
        'add r6,r1,#1024',
        'vmov s0,r6',
        '1:',
    ]
    for coef in range(2):
        # Address of coefficient coef of h[j], from the base register that covers h[j].
        h = lambda j: '[%s,#%d]' % (base[j // 4], 1024 * (j % 4) + 4 * coef)
        pairs = [('[r0,#%d]' % (44 * coef + 4 * j), h(j)) for j in range(11)] + [(h(10), h(11))] * extra
        # Three pairs at a time: six loads into r6-r11, then three multiplies into r4:r5; the very first is smull,
        # which starts the sum.
        for start in range(0, len(pairs), 3):
            group = pairs[start : start + 3]
            for i, (x_addr, h_addr) in enumerate(group):
                asm += ['ldr %s,%s' % (operands[2 * i], x_addr), 'ldr %s,%s' % (operands[2 * i + 1], h_addr)]
            for i in range(len(group)):
                asm.append(
                    '%s %s,%s,%s,%s' % ('smlal' if start + i else 'smull', lo, hi, operands[2 * i], operands[2 * i + 1])
                )
        # Montgomery reduction: add (lo * -Q^-1) Q, which clears the low word; the high word is the sum / 2^32 mod Q.
        asm += ['mul r6,%s,%s' % (lo, qinv_reg), 'smlal %s,%s,r6,%s' % (lo, hi, q_reg), 'str %s,%s' % (hi, h(11))]
    # Next two coefficients: 22 words on in the row, two words on in each polynomial.
    return asm + ['add r0,#88', 'add r3,#8', 'add r2,#8', 'add r1,#8', 'vmov r6,s0', 'cmp r1,r6', 'bne 1b']


def conj(q):
    """Body of conj_mul (q = Q) and conj_mul2 (q = P).

    r0[n] += r1[255 - n] r2[n] / 2^32: slot 255 - n holds the value at the inverse root, so this adds x* y.
    r0, r1, r2 point at transforms of 256 words. Each product is divided by 2^32 modulo q by Montgomery reduction;
    the sums are not reduced.

    Registers: r12 = q; lr = -q^-1 mod 2^32; r3 = r0 + 1024, the end of r0. r1 starts at its end and steps back
    two words a pass, r2 and r0 step forward two words. r4, r5 hold r1[255 - n], r1[254 - n]; r7, r6 hold r2[n],
    r2[n + 1]; r8, r9 hold r0[n], r0[n + 1]; r10 and r11 are scratch for the reduction, and the high word of each
    product goes into r4 or r5.
    """
    asm = [
        'ldr r12,=%d' % q,
        'ldr lr,=%d' % neg(q),
        'add r1,#1024',
        'add r3,r0,#1024',
        '1:',
        'ldr r4,[r1,#-4]',
        'ldr r5,[r1,#-8]!',
        'ldr r6,[r2,#4]',
        'ldr r7,[r2],#8',
        'ldr r8,[r0]',
        'ldr r9,[r0,#4]',
    ]
    # Per product: x y in (r10, x_reg); add (r10 * -q^-1) q to clear the low word; add the high word to the sum.
    for x_reg, y_reg, acc_reg in (('r4', 'r7', 'r8'), ('r5', 'r6', 'r9')):
        asm += [
            'smull r10,%s,%s,%s' % (x_reg, x_reg, y_reg),
            'mul r11,r10,lr',
            'smlal r10,%s,r11,r12' % x_reg,
            'add %s,%s' % (acc_reg, x_reg),
        ]
    return asm + ['str r9,[r0,#4]', 'str r8,[r0],#8', 'cmp r0,r3', 'bne 1b']


def product():
    """Body of product16.

    r0: seven words of mantissa and an exponent. Multiplies by the 16 nonzero words at r1. Each can cost the
    mantissa one bit.

    The mantissa is loaded into r3-r9, lowest word first, and the exponent into r10; both are stored back at the
    end. r2 = r1 + 64 ends the loop. Each word is shifted left by its count of leading zeros (subtracted from the
    exponent), so its top bit is set; the mantissa times the word is then cut to its top seven words, a division
    by 2^32. The final add of 512 = 16 * 32 makes up for those sixteen divisions.

    Registers: r11 the word; r12 the carry between words of the product; lr the count of leading zeros, then the
    discarded low word.
    """
    mant = ['r%d' % i for i in range(3, 10)]
    exp_reg, word, carry, scratch = 'r10', 'r11', 'r12', 'lr'
    asm = [
        'ldm r0,{r3-r10}',
        'add r2,r1,#64',
        '1:',
        'ldr %s,[r1],#4' % word,
        'clz %s,%s' % (scratch, word),
        'lsl %s,%s' % (word, scratch),
        'sub %s,%s' % (exp_reg, scratch),
        'umull %s,%s,%s,%s' % (scratch, carry, mant[0], word),
    ]
    # mant[i - 1]:carry = mant[i] word + carry, which moves each word of the product down one place.
    for i in range(1, 7):
        asm += ['mov %s,#0' % mant[i - 1], 'umaal %s,%s,%s,%s' % (mant[i - 1], carry, mant[i], word)]
    return asm + ['mov %s,%s' % (mant[6], carry), 'cmp r1,r2', 'bne 1b', 'add %s,#512' % exp_reg, 'stm r0,{r3-r10}']


def moved():
    """Body of moved.

    the sum of r1[j] r0[-j] over j < r2, a multiple of 4, in 64 bits

    Signed words; r0 steps backwards and r1 forwards, four words a pass. r2 becomes the end of r1's run, and
    r2 = 0 skips the loop. r4-r7 hold r0[0], r0[-1], r0[-2], r0[-3]; r8-r11 hold r1[0..3]; r3:r12 is the sum,
    returned in r0 (low word) and r1 (high word).
    """
    asm = (
        ['movs r3,#0', 'mov r12,#0', 'cbz r2,2f', 'add r2,r1,r2,lsl #2', '1:']
        + ['ldr r%d,[r0,#-%d]' % (4 + i, 4 * i) for i in range(4)]
        + ['ldr r%d,[r1,#%d]' % (8 + i, 4 * i) for i in (1, 2, 3)]
        + ['ldr r8,[r1],#16', 'sub r0,#16']
    )
    return (
        asm
        + ['smlal r3,r12,r%d,r%d' % (4 + i, 8 + i) for i in range(4)]
        + ['cmp r1,r2', 'bne 1b', '2:', 'mov r0,r3', 'mov r1,r12']
    )


if __name__ == '__main__':
    # Running the edited ntt_asm.py writes second.s here.
    os.chdir(HERE)
    exec(src, {})
    # The FPU directive allows the vmov to and from s0 in row.
    o = ['// written by kernels.py', '.syntax unified', '.thumb', '.fpu fpv4-sp-d16']
    o += (
        fn('row_mul', row(0))
        + fn('row_mul_add', row(1))
        + fn('conj_mul', conj(Q))
        + fn('conj_mul2', conj(P))
        + fn('product16', product())
        + fn('moved', moved())
    )
    open('kernels.s', 'w').write('\n'.join(o) + '\n')
