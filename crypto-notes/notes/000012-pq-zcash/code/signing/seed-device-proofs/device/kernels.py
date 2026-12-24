# Writes build/kernels.s (Thumb-2 assembly for the emulated Cortex-M4) and build/tables.h for the device prover. Run
# as `python3 kernels.py`; write() places both files in build/ under the current directory. It needs the Python
# package blake3. The field products, the sliced basis, the linear maps and the transposition come from the generator
# of the preimage-proof signer (one-call-device-signatures/device/kernels.py), loaded here as the module K. This file
# adds the transform for 44 rows, sums of secret words under public weights, and products by table. The sums are laid
# out as tables by sums() and read back by pick() at indices given by its argument ix; hence the table reads depend
# only on ix, and no branch depends on the words being summed.
import os, sys, importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))
# Load the generator of the preimage-proof signer as the module K.
sp = importlib.util.spec_from_file_location('one', HERE + '/../../one-call-device-signatures/device/kernels.py')
K = importlib.util.module_from_spec(sp)
sp.loader.exec_module(K)
omega, M, red = K.omega, K.M, K.red
# Emits the function named n with body b through K.fn. The udf #0 placed after the body means that a skipped
# return traps.
fn = lambda n, b: K.fn(n, b + ';udf #0')  # a skipped return traps


def twiddle(c, fly):
    """Returns the body of K's kernel for the constant c: a multiply-accumulate, or a butterfly if fly is set.

    f(dst, src, n): dst += c src on 128 n bytes; a butterfly then adds dst to src.
    K's loop ends with the test tst r0,#255; here it becomes tst r0,#127, for blocks of 128 bytes.
    """
    s = K.twiddle(c, fly)
    assert 'tst r0,#255' in s
    return s.replace('tst r0,#255', 'tst r0,#127')


def strided(b, reg, stride):
    """The transposition on long words that lie stride bytes apart.

    b is the assembly of a transposition that addresses 8-byte long words through reg. Each offset [reg,#o] is
    rewritten as o // 8 * stride + o % 8, so long word k is taken at k * stride. At least one offset must match.
    """
    import re

    b, n = re.subn(r'\[%s,#(\d+)\]' % reg, lambda m: '[%s,#%d]' % (reg, int(m[1]) // 8 * stride + int(m[1]) % 8), b)
    assert n, reg
    return b


def sums():
    """f(tab, words, g): for each of g groups of six words, the 64 sums of subsets.

    r0 = tab, r1 = words (advanced by 24 bytes a group), r2 = g (counts down).
    Word s of a group's 256-byte table is the sum of the words w_j with bit j of s set. It is written as eight rows of
    32 bytes: row h (the bits 3 to 5 of s) holds the eight sums over w0, w1, w2, in r3 to r10, added to the sum that
    h selects from w3, w4, w5 (in r11, r12, lr).
    """
    E = ['r%d' % i for i in range(3, 11)]
    b = (
        'push {r4-r11,lr};'
        # r4 = w0, r5 = w1, r7 = w2, r11 = w3, r12 = w4, lr = w5.
        '1:ldm r1!,{r4,r5,r7,r11,r12,lr};'
        # r3 to r10 = the sums of the subsets 0 to 7 of w0, w1, w2: row 0.
        'mov r3,#0;eor r6,r4,r5;eor r8,r4,r7;eor r9,r5,r7;eor r10,r6,r7;'
        'stm r0,{r3-r10};'
    )
    h = 0
    # Visit the rows in Gray-code order: each step adds one of w3, w4, w5 to all eight registers and moves r0 from row
    # h to row n.
    for i in range(1, 8):
        k = (i & -i).bit_length() - 1
        n = h ^ 1 << k
        b += (
            ''.join('eor %s,%s;' % (e, ['r11', 'r12', 'lr'][k]) for e in E)
            + ('add' if n > h else 'sub')
            + ' r0,#%d;stm r0,{r3-r10};' % (32 * abs(n - h))
        )
        h = n
    # Move r0 from the last row visited to the next group's table.
    return b + 'add r0,#%d;subs r2,#1;bne 1b;pop {r4-r11,pc}' % (256 - 32 * h)


def pick(G=16):
    """f(out, ix, tab, g): out[t] ^= the sum over g <= 16 groups of tab[group][ix[t / 6][group][t % 6]], for 192
    outputs.

    r0 = out, r1 = ix, r2 = tab, r3 = g; G is the number of groups in the unrolled body.
    Each group's table is 256 bytes, and each byte of ix is a byte offset into it (ldr x,[r2,x]). The body is
    unrolled for G groups of 76 bytes each (19 wide instructions), and the loop jumps into it so that only the last g
    groups run. Outputs go six at a time: r3 to r8 accumulate, r9 to r12, lr, r0 hold the six indices and then the
    six table words.
    Stack slots: [sp] the next six outputs, [sp,#4] tab, [sp,#8] 6 g (the bytes of ix per six outputs), [sp,#12] the
    entry address, [sp,#16] the end of out.
    """
    A = ['r%d' % i for i in range(3, 9)]
    X = ['r9', 'r10', 'r11', 'r12', 'lr', 'r0']
    b = (
        'push {r4-r11,lr};'
        # r4 = G - g, the groups skipped. ix moves back 6 bytes per skipped group, to match the offsets 6 group + i
        # of the groups that run; r2 moves back 256 bytes per skipped group and is restored below.
        'rsb r4,r3,#%d;sub r2,r2,r4,lsl #8;'
        'add r5,r4,r4,lsl #1;sub r1,r1,r5,lsl #1;'
        # r6 = the entry point 2f + 76 (G - g), with the Thumb bit set.
        'adr r6,2f;mov r7,#76;mla r6,r4,r7,r6;orr r6,#1;'
        # r3 = 6 g; r7 = the end of out (192 words).
        'add r3,r3,r3,lsl #1;lsl r3,#1;'
        'add r7,r0,#768;'
        'lsl r4,#8;add r2,r4;'
        'push {r0,r2,r3,r6,r7};' % G
    )
    # Load six outputs and the table pointer, and jump into the unrolled groups.
    b += '1:ldm r0,{r3-r8};ldr r2,[sp,#4];ldr pc,[sp,#12];.balign 4;2:'
    # One group: read six index bytes, load the six table words they name, add them into r3 to r8, and step to the
    # next group's table. The .w forms keep every group at 76 bytes.
    for g in range(G):
        b += (
            ''.join('ldrb.w %s,[r1,#%d];' % (X[i], 6 * g + i) for i in range(6))
            + ''.join('ldr.w %s,[r2,%s];' % (x, x) for x in X)
            + ''.join('eor.w %s,%s,%s;' % (a, a, x) for a, x in zip(A, X))
            + 'add.w r2,r2,#256;'
        )
    # Store the six outputs, advance ix by 6 g and out by 24 bytes, and loop until the end of out.
    return b + (
        'ldr r0,[sp];ldr r9,[sp,#8];ldr r10,[sp,#16];'
        'stm r0!,{r3-r8};add r1,r9;str r0,[sp];'
        'cmp r0,r10;bne 1b;add sp,#20;pop {r4-r11,pc}'
    )


def collapse():
    """f(o, out): o[3 q ..] = the sum of out[64 q + p] shifted left by p, as three words, for q < 3.

    r0 = o, r1 = out (192 words), lr = the end of out. r2, r3, r12 accumulate the 96-bit value: a word with p < 32
    goes into r2 at bit p and its high bits into r3, a word with p >= 32 goes into r3 at bit p - 32 and its high bits
    into r12. r4 to r11 hold eight words of out at a time.
    """
    b = 'push {r4-r11,lr};add lr,r1,#768;' '1:mov r2,#0;mov r3,#0;mov r12,#0;'
    for j in range(0, 64, 8):
        b += 'ldm r1!,{r4-r11};'
        for i in range(8):
            p = (j + i) % 32
            lo, hi = ('r2', 'r3') if j < 32 else ('r3', 'r12')
            b += 'eor %s,%s,r%d,lsl #%d;' % (lo, lo, 4 + i, p) + (
                'eor %s,%s,r%d,lsr #%d;' % (hi, hi, 4 + i, 32 - p) if p else ''
            )
    return b + 'stm r0!,{r2,r3,r12};cmp r1,lr;bne 1b;pop {r4-r11,pc}'


def by_table(product):
    """f(o, a, tab, c): o = c + L(a), where tab holds the images of the nibbles of a. For a product, one table serves
    the three long words.

    r0 = o, r1 = a, r2 = tab, r3 = c; o, a and c are three long words (24 bytes). Stack slots: [sp] o, [sp,#4] a,
    [sp,#8] c. r1 walks the table; r2 to r7 accumulate the image, and r8 to r12, lr receive each table entry.
    Table layout: for each 32-bit word of a, eight tables of 3072 bytes in all, one per nibble, each of 16 entries of
    24 bytes. For the linear map (product false) there are tables for all six words of a, read in order. For a
    product (product true) there are tables for two words only, used for the long words 2, 1, 0 in turn, with the
    accumulator multiplied by y between them, as if y^3 = y + 1 (Horner's rule).
    """
    A = ['r%d' % i for i in range(2, 8)]
    X = ['r8', 'r9', 'r10', 'r11', 'r12', 'lr']
    b = 'push {r0,r1,r3-r11,lr};mov r1,r2;'
    first = True
    for q in ((2, 1, 0) if product else (0, 1, 2)):
        if product and q < 2:
            # Multiply the accumulator (c0, c1, c2) by y: it becomes (c2, c0 + c2, c1). One addition, and the rest
            # is a renaming of the registers.
            b += 'eor %s,%s;eor %s,%s;' % (A[0], A[4], A[1], A[5])
            A = [A[4], A[5], A[0], A[1], A[2], A[3]]
        for h in range(2):
            # r0 = word h of long word q of a.
            b += 'ldr r0,[sp,#4];ldr r0,[r0,#%d];' % (8 * q + 4 * h)
            for n in range(8):
                # t = r1 + 24 times nibble n, in the last register of the six that receive the entry. The first entry
                # goes straight into the accumulator.
                D = A if first else X
                t = D[5]
                b += 'ubfx %s,r0,#%d,#4;add %s,%s,%s,lsl #1;add %s,r1,%s,lsl #3;' % (t, 4 * n, t, t, t, t, t) + ''.join(
                    'ldr %s,[%s,#%d];' % (D[i], t, 384 * n + 4 * i) for i in range(6)
                )
                if not first:
                    b += ''.join('eor %s,%s;' % (a, x) for a, x in zip(A, X))
                first = False
            # Next word's tables; a product goes back to the first word's tables after the second word.
            b += 'sub r1,#3072;' if product and h else 'add r1,#3072;'
    # o = c + the accumulator.
    return (
        b
        + 'ldr r0,[sp,#8];ldm r0,{r8-r12,lr};'
        + ''.join('eor %s,%s;' % (x, a) for a, x in zip(A, X))
        + 'ldr r0,[sp];stm r0,{r8-r12,lr};add sp,#12;pop {r4-r11,pc}'
    )


def product():
    """f(o, a, b, c): o = a b + c in F. Karatsuba in both levels; products that enter the same sum are chained through
    the two result registers.

    r0 = o, r1 = a, r2 = b, r3 = c; each is three long words a0, a1, a2 of 8 bytes. Stack after sub sp,#168:
      [sp,#0..35]    the six words of a, then the sums of the two halves of a0, a1, a2 (offsets 24, 28, 32);
      [sp,#36..71]   the same for b;
      [sp,#72..143]  three 24-byte slots: slot i holds coefficient i of the product, as three 64-bit products of
                     the low halves, the high halves and the sums of halves (the inner Karatsuba level);
      [sp,#144..167] partial sums for the current half: a0 b0, a0 b0 + a1 b1, (a1 + a2)(b1 + b2);
      [sp,#168] o, [sp,#172] c.
    A 32 x 32 carry-less product is made by word(): the two factors are split by the four masks M into r0 to r3 and
    r4 to r7, and the integer products of the parts, masked again by M, are summed into r12, lr.
    """
    ld = lambda r, o: f'ldr {r},[sp,#{o}];'
    two = lambda op, o, r=('r12', 'lr'): f'{op} {r[0]},[sp,#{o}];{op} {r[1]},[sp,#{o+4}];'
    # Copy a and then b to the stack, each followed by the sums of the halves of its long words.
    b = 'push {r0,r3-r11,lr};sub sp,#168;' + ''.join(
        f'ldm r{1+s},{{r3-r8}};'
        'eor r9,r3,r4;eor r10,r5,r6;eor r11,r7,r8;' + ('add r0,sp,#36;stm r0,{r3-r11};' if s else 'stm sp,{r3-r11};')
        for s in (0, 1)
    )

    def word(at, acc, pre=''):
        """Emits the 64-bit carry-less product, in r12 (low) and lr (high), of two 32-bit words.

        at: one or two stack offsets in a; the factor from a is the sum of the words there (r3), and the factor
        from b the sum of the words 36 bytes further (r7). acc: if set, the product is added to r12, lr instead of
        replacing them. pre: code that loads r8, r9 (and possibly r12, lr), after which r8, r9 are added to r12, lr.
        """
        z = (
            pre
            + ld('r3', at[0])
            + ld('r7', 36 + at[0])
            + (ld('r0', at[1]) + ld('r4', 36 + at[1]) + 'eor r3,r0;eor r7,r4;' if len(at) > 1 else '')
            + ('eor r12,r8;eor lr,r9;' if pre else '')
            + ''.join(f'and r{i},r3,{M[i]};and r{4+i},r7,{M[i]};' for i in range(4))
        )
        # For the mask k of the result, the pairs (i, j) with i + j = k mod 4: part i of a times part j of b. A
        # 4-tuple is two pairs summed by one umull and one umlal. The first group goes into r10, r11, the others
        # into r8, r9 and are added to it.
        for k, gs in enumerate(
            [
                [(0, 0, 2, 2), (1, 3), (3, 1)],
                [(0, 1, 2, 3), (1, 0, 3, 2)],
                [(0, 2, 3, 3), (1, 1), (2, 0)],
                [(0, 3), (1, 2), (2, 1), (3, 0)],
            ]
        ):
            for n, g in enumerate(gs):
                d = 'r8,r9' if n else 'r10,r11'
                z += (
                    f'umull {d},r{g[0]},r{4+g[1]};'
                    + (f'umlal {d},r{g[2]},r{4+g[3]};' if len(g) > 2 else '')
                    + 'eor r10,r8;eor r11,r9;' * (n > 0)
                )
            z += (
                f'and r10,r10,{M[k]};and r11,r11,{M[k]};eor r12,r10;eor lr,r11;'
                if k or acc
                else f'and r12,r10,{M[0]};and lr,r11,{M[0]};'
            )
        return z

    # t = 0, 1, 2: the low halves, the high halves, the sums of halves. x[i] is the offset of that word of a_i;
    # d(i) is where its part of coefficient i goes.
    for t in range(3):
        x = [(8 * i, 8 * i + 4, 24 + 4 * i)[t] for i in range(3)]
        d = lambda i: 72 + 24 * i + 8 * t
        R = ('r8', 'r9')
        # [sp,#144] = a0 b0; [sp,#152] = a0 b0 + a1 b1; d(2) = a0 b0 + a1 b1 + (a0 + a2)(b0 + b2);
        # [sp,#160] = (a1 + a2)(b1 + b2).
        b += (
            word([x[0]], 0)
            + two('str', 144)
            + word([x[1]], 1)
            + two('str', 152)
            + word([x[0], x[2]], 1)
            + two('str', d(2))
            + word([x[1], x[2]], 0)
            + two('str', 160)
        )
        # d(1) = (a1 + a2)(b1 + b2) + a0 b0 + (a0 + a1)(b0 + b1);
        # d(0) = a0 b0 + a1 b1 + (a1 + a2)(b1 + b2) + a2 b2.
        b += (
            word([x[0], x[1]], 1, two('ldr', 144, R))
            + two('str', d(1))
            + word([x[2]], 1, two('ldr', 152) + two('ldr', 160, R))
            + two('str', d(0))
        )
    # r6 to r11 = c.
    b += 'ldr r12,[sp,#172];ldm r12,{r6-r11};'
    # For each coefficient i: r0, r1 = the low product, r2, r3 = the high product, r4, r5 = the product of sums.
    # The inner Karatsuba step gives the 128-bit product in r0, r4, r5, r3 (low to high); red reduces it to a long
    # word in r0, r4, which is added to long word i of c.
    for i in range(3):
        b += (
            ''.join(ld('r%d' % j, 72 + 24 * i + 4 * j) for j in range(6))
            + 'eor r1,r2;eor r4,r0;eor r4,r1;eor r5,r3;eor r5,r1;'
            + red('r0', 'r4', 'r5', 'r3')
            + f'eor r{6+2*i},r0;eor r{7+2*i},r4;'
        )
    return b + 'ldr r12,[sp,#168];stm r12,{r6-r11};add sp,#176;pop {r4-r11,pc}'


def square():
    """Emit f(o, a, n): o = a^(2^n) in F, for n > 0.

    An element of F is three long words of 64 bits (six 32-bit words), each squared on its own and reduced
    with K.red. On entry r0 = o, r1 = a, r2 = n. o is pushed and popped at the end, r0 counts the squarings
    down, and r2-r7 hold the element: r2:r3, r4:r5 and r6:r7 are its three long words, low word first.
    """
    # Square one 32-bit word x into the 64 bits lo:hi. x is split into its four parts r8-r11 under the masks
    # M[0..3]. The integer products of these parts are masked with M[0] and M[2], which keeps the bits of the
    # carry-less square and drops the carries.
    sq_word = lambda x, lo, hi: ''.join(f'and r{8+i},{x},{M[i]};' for i in range(4)) + (
        f'umull {lo},{hi},r8,r8;umlal {lo},{hi},r10,r10;'
        'umull r8,r10,r9,r9;umlal r8,r10,r11,r11;'
        f'and {lo},{lo},{M[0]};and {hi},{hi},{M[0]};'
        f'and r8,r8,{M[2]};and r10,r10,{M[2]};'
        f'orr {lo},r8;orr {hi},r10;'
    )
    # Square the long word a:c. The high word c goes first into r12:lr, then the low word into a:c, and
    # K.red reduces the 128 bits a, c, r12, lr back into a:c.
    sq_long = lambda a, c: sq_word(c, 'r12', 'lr') + sq_word(a, a, c) + red(a, c, 'r12', 'lr')
    return (
        'push {r0,r4-r11,lr};mov r0,r2;ldm r1,{r2-r7};1:'
        + sq_long('r2', 'r3')
        + sq_long('r4', 'r5')
        + sq_long('r6', 'r7')
        # The squared long words (u0, u1, u2) become (u0, u2, u1 + u2).
        + 'eor r8,r4,r6;eor r9,r5,r7;mov r4,r6;mov r5,r7;mov r6,r8;mov r7,r9;'
        'subs r0,#1;bne 1b;'
        'pop {r0};stm r0,{r2-r7};pop {r4-r11,pc}'
    )


def gather():
    """Emit f(dst, src, list): dst[i] = the sum of the src[j] in list i, for i < 64. No list is empty.

    Elements are 24 bytes. list is a byte string: each entry is 3 j, which scaled by 8 gives the offset
    24 j of src[j], and 255 ends a list (see lists()). On entry r0 = dst, r1 = src, r2 = list. [sp] holds
    the end of dst (dst + 1536) and [sp,#4] the next element of dst. r3-r8 accumulate the sum, and
    r0, r9-r12, lr take the source being added.
    """
    acc = 'r3,r4,r5,r6,r7,r8'.split(',')
    addend = 'r9,r10,r11,r12,lr,r0'.split(',')
    return (
        'push {r0,r4-r11,lr};add r3,r0,#1536;push {r3};'
        '1:ldrb r8,[r2],#1;add r8,r1,r8,lsl #3;ldm r8,{r3-r8};'  # the first source of list i
        'ldrb r0,[r2],#1;cmp r0,#255;beq 3f;'
        '2:add r0,r1,r0,lsl #3;ldm r0,{r0,r9-r12,lr};'  # each further source
        + 'eor r3,r0;eor r4,r9;eor r5,r10;eor r6,r11;eor r7,r12;eor r8,lr;'
        'ldrb r0,[r2],#1;cmp r0,#255;bne 2b;'
        '3:ldr r9,[sp];ldr r0,[sp,#4];stm r0!,{r3-r8};str r0,[sp,#4];'  # store dst[i], advance
        'cmp r0,r9;bne 1b;'
        'add sp,#8;pop {r4-r11,pc}'
    )


def ladder(horner):
    """Emit add_powers (horner false) or horner (horner true), both over i < 64 elements of 24 bytes.

    add_powers(p, a): p[i] += a xi^i. r0 walks p, r1 is the end of p, r3-r8 hold a xi^i, and r2, r9-r12, lr
    take p[i].
    horner(o, p): o = the sum of p[i] xi^i. o is pushed, r0 = p, r1 walks p down from its end, r3-r8 hold
    the running sum, and r2, r9-r12, lr take p[i].
    """
    # Multiply r3-r8 by xi: each long word (low l, high h) shifts left by one bit, and if its top bit was set,
    # 27 = x^4 + x^3 + x + 1 is added into the low word. r2 holds the mask from the top bit.
    times_xi = ''.join(
        f'asr r2,{h},#31;lsl {h},#1;orr {h},{h},{l},lsr #31;and r2,#27;eor {l},r2,{l},lsl #1;'
        for l, h in (('r3', 'r4'), ('r5', 'r6'), ('r7', 'r8'))
    )
    # horner adds the loaded word into r3-r8; add_powers adds r3-r8 into the loaded word.
    xor6 = ''.join(
        'eor %s,%s;' % (pair if horner else pair[::-1])
        for pair in zip('r3 r4 r5 r6 r7 r8'.split(), 'r2 r9 r10 r11 r12 lr'.split())
    )
    if horner:
        return (
            'push {r0,r4-r11,lr};mov r0,r1;add r1,#1536;ldmdb r1!,{r3-r8};1:'  # start from p[63]
            + times_xi
            + 'ldmdb r1!,{r2,r9-r12,lr};'
            + xor6
            + 'cmp r1,r0;bne 1b;'
            'pop {r0};stm r0,{r3-r8};pop {r4-r11,pc}'
        )
    return (
        'push {r4-r11,lr};ldm r1,{r3-r8};add r1,r0,#1536;'
        '1:ldm r0,{r2,r9-r12,lr};' + xor6 + 'stm r0!,{r2,r9-r12,lr};' + times_xi + 'cmp r0,r1;bne 1b;pop {r4-r11,pc}'
    )


def half(b):
    """One of the two 32 x 32 transpositions.

    Of the statements of b, keeps the first one, the first half of the rest but the last, and the last one.
    """
    steps = b.split(';')
    n_half = (len(steps) - 2) // 2
    return ';'.join(steps[: 1 + n_half] + steps[-1:])


def lists(rows):
    """C initializer for 64-bit rows: for each row, 3 j for each set bit j, then 255 to end the row's list."""
    return '{' + ','.join(','.join([str(3 * j) for j in range(64) if row >> j & 1] + ['255']) for row in rows) + '}'


def write(dir='build'):
    """Write dir/kernels.s and dir/tables.h.

    kernels.s holds the functions mac<c> (dst += omega(c) src) and fly<c> (the butterfly by omega(2 c)),
    the tables MAC and FLY of their addresses, the linear maps, the transpositions, and the kernels above.
    tables.h holds the source lists SQUARE, SQUARE_T and DUAL for gather, KAPPA_ROOT, the target TARGET,
    a known answer KAT for keyed BLAKE3, and the keys KEY_LEAF and KEY_LADDER.
    """
    os.makedirs(dir, exist_ok=True)
    asm = '.syntax unified\n.thumb\n'
    mac = [1, 3, 7, 15, 31, 63] + [128 * a for a in range(1, 9)]
    for c in mac:
        asm += fn('mac%d' % c, twiddle(omega(c), 0))
    for c in range(64):
        asm += fn('fly%d' % c, twiddle(omega(2 * c), 1))
    asm += (
        '.section .rodata.MAC,"a"\n.balign 4\n.global MAC,FLY\nMAC:.word '
        + ','.join('mac%d' % c for c in mac)
        + '\nFLY:.word '
        + ','.join('fly%d' % c for c in range(64))
        + '\n'
    )
    asm += fn('to_poly', K.linear(K.BASIS)) + fn('to_tower', K.linear([K.COORD(1 << j) for j in range(64)], tries=300))
    # slice_f and unslice_f move long words that lie 24 bytes apart, one per element of F.
    asm += (
        fn('slice32', half(K.transpose(1, 32)))
        + fn('unslice', K.transpose(0, 32))
        + fn('slice_f', strided(half(K.transpose(1, 32)), 'r1', 24))
        + fn('unslice_f', strided(half(K.transpose(0, 32)), 'r0', 24))
    )
    import re

    # flip addresses both operands through r0: an offset k on r1 becomes 16 k, and an offset k on r0 becomes 32 k.
    b, n = re.subn(
        r'\[r([01]),#(\d+)\]',
        lambda m: '[r0,#%d]' % (int(m[2]) * (16 if m[1] == '1' else 32)),
        half(K.transpose(1, 32)),
    )
    assert n
    asm += fn('flip', b)
    asm += (
        fn('gather', gather())
        + fn('add_powers', ladder(0))
        + fn('horner', ladder(1))
        # clear64(p, n): zero n blocks of 64 bytes.
        + fn(
            'clear64',
            'push {r4-r9};'
            + ''.join('mov r%d,#0;' % i for i in (2, 3, 4, 5, 6, 7, 8, 9))
            + '1:stm r0!,{r2-r9};stm r0!,{r2-r9};subs r1,#1;bne 1b;pop {r4-r9};bx lr',
        )
    )
    # copy64(dst, src, n): copy n blocks of 64 bytes.
    asm += fn(
        'copy64',
        'push {r4-r11,lr};'
        '1:ldm r1!,{r3-r10};stm r0!,{r3-r10};ldm r1!,{r3-r10};stm r0!,{r3-r10};'
        'subs r2,#1;bne 1b;pop {r4-r11,pc}',
    )
    asm += fn('fk', K.product(3, 1, [((i,), (0,)) for i in range(3)], [[0], [1], [2]])) + fn('fm', product())
    asm += (
        fn('fsq', square())
        + fn('sums', sums())
        + fn('pick', pick())
        + fn('collapse', collapse())
        + fn('tmul', by_table(1))
        + fn('tmap', by_table(0))
    )
    open(dir + '/kernels.s', 'w').write(asm)
    SQ = [K.frob(1 << m) for m in range(64)]
    header = '// Lists of sources for 64 sums: 3 j names source j, and 255 ends a list.\n'
    for n, r in (('SQUARE', K.flip(SQ)), ('SQUARE_T', SQ), ('DUAL', K.flip(K.DUAL))):
        header += 'static const u8 %s[] = %s;\n' % (n, lists(r))
    # gather requires that no list is empty.
    assert all(K.flip(K.DUAL)) and all(SQ) and all(K.flip(SQ))
    header += (
        'static const u64 KAPPA_ROOT[64] = {' + ','.join('%#x' % K.frob(K.KAPPA, -i % 64) for i in range(64)) + '};\n'
    )
    import hashlib

    # TARGET: SHAKE256 of the length-prefixed label, then 'target', as eight little-endian words.
    l = b'seed device proof'
    t = hashlib.shake_256(bytes([len(l)]) + l + b'target').digest(32)
    header += (
        'static const u32 TARGET[8] = {'
        + ','.join('%#x' % int.from_bytes(t[i : i + 4], 'little') for i in range(0, 32, 4))
        + '};\n'
    )
    from blake3 import blake3

    # KAT: the first word of keyed BLAKE3 of 64 zero bytes under the zero key.
    header += '#define KAT %#x\n' % int.from_bytes(blake3(bytes(64), key=bytes(32)).digest(4), 'little')
    # KEY_LEAF and KEY_LADDER: BLAKE3 keys derived from the contexts 'pq shielded testleaf' and 'pq shielded testlad'.
    for n, d in (('LEAF', 'leaf'), ('LADDER', 'lad')):
        x = blake3(b'', derive_key_context='pq shielded test' + d).digest()
        header += (
            'static const u32 KEY_%s[8] = {' % n
            + ','.join('%#x' % int.from_bytes(x[i : i + 4], 'little') for i in range(0, 32, 4))
            + '};\n'
        )
    open(dir + '/tables.h', 'w').write(header)


if __name__ == '__main__':
    write()
