"""Writes the Thumb-2 assembly of the kernels of portable.h, for one build.

The module is imported rather than run: write(b, path, more) takes a build's parameters b (b.d, b.k, b.q, b.l1,
b.part, the tables of P_1 and P_2, ...) and writes ntt, intt, mac, scan, product, draw1, draw2, stream, join,
gather, horner, load16, sparse8, sparse16 and sparse32 to the file path, each in a separate section, and returns
path. The functions take their arguments in r0-r3, in the order of the C prototypes.

Products modulo the two primes and modulo q use signed 32-bit Montgomery reduction. Choices that depend on secret
values are made with carries and masks. None of the functions branches on a secret, apart from repeats in a list and
the far steps of P_2.
"""

from tables import layers, cen, ORDER, PRIMES

# The directives around the body o of the function named n, and a literal pool after it.
fn = (
    lambda n, o: [
        '.section .text.%s,"ax"' % n,
        '.global ' + n,
        '.type %s,%%function' % n,
        '.thumb_func',
        '.align 2',
        n + ':',
    ]
    + o
    + ['.ltorg']
)
# Entry and exit of a function that uses the callee-saved registers.
SAVE, BACK = 'push {r4-r11,lr}', 'pop {r4-r11,pc}'


def transform(d, inv):
    """ntt (inv = 0) or intt (inv = 1) of d coefficients in place: the layers of tables.layers(d), the last first for
    the inverse. Each entry (first, n) of layers(d) joins n layers over 2^first blocks; a block's 2^n columns of
    w = 8 >> n words, s words apart, stay in r1-r8 through the n layers.

    Arguments: r0 the coefficients, r1 the table z (the prime, the Montgomery constant, then the roots). Registers:
    r0 data, r1-r8 coefficients, r9 prime, r10 the Montgomery constant, r11 root. Stack: [sp,#0..#24] the 2^n - 1
    roots of a block, [sp,#28] the table pointer, [sp,#32] the end of the inner loop over a block's columns,
    [sp,#36] the end of the data.
    """
    # b = b * r11 / 2^32 modulo r9, in the high word: Montgomery reduction with r10.
    mont = lambda a: ['smull r12,%s,%s,r11' % (a, a), 'mul lr,r12,r10', 'smlal r12,%s,lr,r9' % a]
    # a, b = a + b, a - b
    cross = lambda a, b: ['add %s,%s,%s' % (a, a, b), 'sub %s,%s,%s,lsl #1' % (b, a, b)]
    o = [SAVE, 'sub sp,#40', 'ldm r1!,{r9,r10}', 'str r1,[sp,#28]', 'add r12,r0,#%d' % (4 * d), 'str r12,[sp,#36]']
    for first, n in layers(d)[:: -1 if inv else 1]:
        # s: words between columns; w: words of a column.
        s, w = d >> first + n, 8 >> n
        # The register of word x of column c.
        reg = lambda c, x: 'r%d' % (1 + c * w + x)
        roots = '{r1-r%d}' % (2**n - 1)
        # Label 1: a block. Its roots, in tree order, go from the table to the stack.
        o += ['1:', 'ldr lr,[sp,#28]', 'ldm lr!,' + roots, 'str lr,[sp,#28]', 'stm sp,' + roots]
        if s > 1:
            # Label 2: one word of each column, or two with ldrd, until r0 reaches the end in [sp,#32].
            o += ['add r12,r0,#%d' % (4 * s), 'str r12,[sp,#32]', '2:']
        # Load or store of column c.
        at = lambda op, c: '%s %s,[r0,#%d]' % (op + 'd' * (w == 2), ','.join(reg(c, x) for x in range(w)), 4 * s * c)
        o += [at('ldr', c) for c in range(2**n)] if s > 1 else ['ldm r0,{r1-r8}']
        for e in range(n)[:: -1 if inv else 1]:
            # Layer e pairs columns h apart; its 2^e roots are at [sp] from index 2^e - 1.
            h = 2 ** (n - e - 1)
            for c in range(2**e):
                o.append('ldr r11,[sp,#%d]' % (4 * (2**e - 1 + c)))
                for a, b in ((reg(2 * h * c + i, x), reg(2 * h * c + h + i, x)) for i in range(h) for x in range(w)):
                    # Forward: multiply, then add and subtract. Inverse: add and subtract, then multiply.
                    o += cross(a, b) + mont(b) if inv else mont(b) + cross(a, b)
        if s > 1:
            # Column 0 is stored last, with post-increment to the next words; then r0 skips the other columns.
            o += [at('str', c) for c in range(1, 2**n)] + [
                at('str', 0).replace(',#0]', '],#%d' % (4 * w)),
                'ldr r12,[sp,#32]',
                'cmp r0,r12',
                'bne 2b',
                'add r0,#%d' % (4 * s * (2**n - 1)),
            ]
        else:
            o.append('stm r0!,{r1-r8}')
        # With more than one block, loop to the end of the data; then r0 returns to the start.
        o += ['ldr r12,[sp,#36]', 'cmp r0,r12', 'bne 1b'] * (first > 0) + ['sub r0,#%d' % (4 * d)]
    return o + ['add sp,#40', BACK]


def mac(b):
    """mac: o[i] = the sum over j < b.l1 of a[i * l1 + j] * y[j * d + i], divided by 2^32 by Montgomery reduction.

    Arguments: r0 o, r1 a, r2 y, r3 z (the prime and the Montgomery constant, loaded into r3 and r4). r5 is y +
    4096, for offsets beyond the reach of ldr's 12-bit immediate. Four outputs per loop; components are taken three
    at a time, a in r8-r10 and y in r11, r12, lr, and summed in r7:r6. [sp] holds the end of o.
    """
    o = [SAVE, 'ldm r3,{r3,r4}', 'add r5,r2,#4096', 'add r6,r0,#%d' % (4 * b.d), 'push {r6}', '1:']
    A, Y = ['r8', 'r9', 'r10'], ['r11', 'r12', 'lr']
    for u in range(4):
        for g in range(0, b.l1, 3):
            js = range(g, min(g + 3, b.l1))
            o += ['ldr %s,[r1,#%d]' % (a, 4 * (u * b.l1 + j)) for a, j in zip(A, js)]
            o += [
                'ldr %s,[r%d,#%d]' % (y, *((2, x) if x < 4096 else (5, x - 4096)))
                for y, j in zip(Y, js)
                for x in [4 * (j * b.d + u)]
            ]
            # The first component starts the sum with smull.
            o += ['%s r6,r7,%s,%s' % ('smlal' if j else 'smull', a, y) for a, y, j in zip(A, Y, js)]
        o += ['mul r8,r6,r4', 'smlal r6,r7,r8,r3', 'str r7,[r0],#4']
    # Next four rows of a and four columns of y.
    return o + [
        'ldr r6,[sp]',
        'add r1,#%d' % (16 * b.l1),
        'add r2,#16',
        'add r5,#16',
        'cmp r0,r6',
        'bne 1b',
        'add sp,#4',
        BACK,
    ]


def scan(b, more):
    """scan: adds to the pick's sum the bounds of queries n to end - 1, each read from its part of b.part bytes.

    Arguments: r0 the struct pick, r1 the bytes, r2 n, r3 end. Stack: [sp] the struct, [sp,#4] n, [sp,#8] end.
    Registers: r1 table, r2 marks, r3 epoch, r7 point, r8 sum, r9 sum before the pick, r10 queries passed,
    r11 end of the part.
    Label 4 reads one query from r0 into r4, whose two halfwords are sums of the table's entries, added separately.
    It returns r0 past the last byte read. A query that reads past its part is read again from a further output of
    128 bytes by extend, and of 384 bytes if it reads more than `more` bytes past the part of that output.
    """
    o = [
        'push {r0,r2-r11,lr}',
        'mov r11,r1',
        'ldm r0,{r1-r3,r7-r10}',
        # Label 1: one query.
        '1:',
        'mov r0,r11',
        'add r11,#%d' % b.part,
        'bl 4f',
        'cmp r0,r11',
        'bhi 3f',
        # Label 2: the bounds of the two cells, CELL(h) = h >> 5 ^ h >> 31, from PAIR; saturating sums.
        '2:',
        'ldr r12,=PAIR',
        'sbfx r5,r4,#5,#11',
        'eor r5,r5,r5,asr #31',
        'asr r6,r4,#21',
        'eor r6,r6,r6,asr #31',
        'ldr r5,[r12,r5,lsl #2]',
        'ldr r6,[r12,r6,lsl #2]',
        'qadd r5,r5,r6',
        'qadd r8,r8,r5',
        # If sum <= point (carry set): one more query passed, and before = sum, by a mask in r5.
        'cmp r7,r8',
        'adc r10,#0',
        'sbc r5,r5,r5',
        'eor r6,r9,r8',
        'bic r6,r5',
        'eor r9,r6',
        'ldrd r5,r6,[sp,#4]',
        'add r5,#1',
        'str r5,[sp,#4]',
        'cmp r5,r6',
        'bne 1b',
        'ldr r0,[sp]',
        'stm r0,{r1-r3,r7-r10}',
        'add sp,#12',
        BACK,
        # Label 3: extend(start of the part, n, r5); the query is read from the new bytes, r11 their start + part.
        '3:',
        'mov r5,#128',
        '5:',
        'push {r1-r3,r5,r11}',
        'sub r0,r11,#%d' % b.part,
        'ldr r1,[sp,#24]',
        'mov r2,r5',
        'bl extend',
        'pop {r1-r3}',
        'add r11,r0,#%d' % b.part,
        'bl 4f',
        # r0 = bytes read beyond the part; over `more` with 128 bytes, read again with 384.
        'sub r0,r11',
        'pop {r5,r11}',
        'cmp r5,#128',
        'bne 2b',
        'cmp r0,#%d' % more,
        'ble 2b',
        'mov r5,#384',
        'b 5b',
        '.ltorg',
        # Label 4: a new epoch for the marks. For d = 256, r6 gets the first word of sign bits and 8 bytes are skipped.
        '4:',
        'add r3,#1',
    ] + ['ldr r6,[r0],#8'] * (b.d == 256)
    for i in range(b.k):
        # The mark's index: the byte & 127 in r6 for d = 128, the byte itself for d = 256.
        t = 'r12' if b.d == 256 else 'r6'
        # Skip bytes whose position is marked in this epoch, then mark it. The first position cannot repeat.
        o += (
            ['1:', 'ldrb r12,[r0],#1']
            + ['and r6,r12,#127'] * (b.d == 128)
            + ['ldrh r5,[r2,%s,lsl #1]' % t, 'cmp r5,r3', 'beq 1b'] * (i > 0)
            + ['strh r3,[r2,%s,lsl #1]' % t]
        )
        # For d = 256 the table index is 2 * byte + the next sign bit, taken from the top of r6;
        # the second word of sign bits, at the part's start + 4, is loaded at position 32.
        o += ['ldr r6,[r11,#%d]' % (4 - b.part)] * (i == 32) + ['lsls r6,#1', 'adc r12,r12,r12'] * (b.d == 256)
        o += ['ldr r5,[r1,r12,lsl #2]', 'sadd16 r4,r4,r5'] if i else ['ldr r4,[r1,r12,lsl #2]']
    return o + ['bx lr']


def product():
    """product: multiplies the number m[0..6] 2^m[7] by n factors, sixteen per loop (n a multiple of 16).

    Arguments: r0 m, r1 the factors, r2 n. Registers: r3-r9 the number, low word first, r10 the exponent.
    A factor is split into 2^(31 - clz) and a 32-bit fraction f after its leading one; the number becomes
    number + number * f / 2^32, truncated, and the exponent drops by clz (31 per factor is added back as 496).
    After sixteen factors the number shifts right so that the top word's highest set bit is bit 15.
    """
    o = ['push {r0,r4-r11,lr}', 'ldm r0,{r3-r10}', '1:']
    for i in range(16):
        o += ['ldr r11,[r1],#4', 'clz r12,r11', 'lsl r11,r12', 'lsl r11,#1', 'sub r10,r12', 'umull r0,lr,r3,r11']
        o += ['umaal r%d,lr,r%d,r11' % (j, j + 1) for j in range(3, 9)] + ['add r9,lr']
    # r12 = 16 - clz of the top word: the shift, added to the exponent; r11 = 32 - r12.
    o += ['clz r12,r9', 'rsb r12,#16', 'add r10,r12', 'add r10,#496', 'rsb r11,r12,#32']
    for j in range(3, 9):
        o += ['lsr r%d,r12' % j, 'lsl r0,r%d,r11' % (j + 1), 'orr r%d,r0' % j]
    return o + ['lsr r9,r12', 'subs r2,#16', 'bne 1b', 'pop {r0}', 'stm r0,{r3-r10}', BACK]


def draw1(b):
    """draw1: d coordinates of y_1 from P_1, by a binary search with a fixed number of steps in the table CDF.

    Arguments: r0 y (16 bits each), r1 the random words, which get the weights, r2 the sign words, one per 32
    coordinates. Registers: r3 sign word, r4 random word, r5 search pointer, r6 and r7 scratch, r8 CDF[first / 4],
    r9 first (bytes), r10 the start of the upper range, r11 the table's address less the search's lag,
    r12 CDF[nb], lr coordinates left.

    The nb + 1 entries are covered by two ranges of 2^lg entries, one from 0 and one ending at entry nb; comparing
    with CDF[first / 4] picks one. r5 lags the true position by a constant, (4 << top) - 4 bytes, so that each
    step subtracts 4 << e or not. When lg > 11, one step of 2048 entries comes first. The result i has
    CDF[i] <= word < CDF[i + 1]; its weight is CDF[i + 1] - CDF[i], doubled for i = 0.
    """
    lg = b.nb.bit_length() - 1
    first, wide = 4 * (b.nb + 1 - 2**lg), lg > 11
    top = min(lg, 11) - 1
    o = [
        SAVE,
        'ldr r8,=%d' % b.cdf[first // 4],
        'ldr r9,=%d' % first,
        'ldr r10,=CDF+%d' % (first + (4 << top) + 8192 * wide),
        'ldr r11,=CDF-%d' % ((4 << top) - 4),
        'ldr r12,=%d' % b.cdf[b.nb],
        'mov lr,#%d' % b.d,
        # Label 1: a sign word; label 2: a coordinate. r7 = first if the word is below CDF[first / 4], else 0.
        '1:',
        'ldr r3,[r2],#4',
        '2:',
        'ldr r4,[r1]',
        'cmp r4,r8',
        'sbc r7,r7,r7',
        'and r7,r9',
        'sub r5,r10,r7',
    ]
    if wide:
        o += ['sub r6,r5,#4096', 'ldr r6,[r6]', 'cmp r4,r6', 'sbc r7,r7,r7', 'add r5,r5,r7,lsl #13']
    for e in range(top, -1, -1):
        # If the word is below the entry read, r7 = -1 and r5 goes down by 4 << e.
        o += [
            'ldr r6,[r5,#%d]' % ((4 << top) - (4 << e)),
            'cmp r4,r6',
            'sbc r7,r7,r7',
            'add r5,r5,r7,lsl #%d' % (e + 2),
        ]
    end = (4 << top) - 4
    # CDF[i] and CDF[i + 1]; an offset of 4096 does not fit the immediate of ldr.
    o += ['ldr r6,[r5,#%d]' % end] + (
        ['add r7,r5,#4096', 'ldr r7,[r7]'] if end == 4092 else ['ldr r7,[r5,#%d]' % (end + 4)]
    )
    o += [
        # The weight, doubled when the index i in r5 is 0.
        'sub r6,r7,r6',
        'sub r5,r11',
        'lsr r5,#2',
        'clz r7,r5',
        'lsr r7,#5',
        'lsl r6,r7',
        'str r6,[r1],#4',
        # A word at or above CDF[nb] adds its excess over CDF[nb] to the magnitude.
        'subs r4,r12',
        'sbc r7,r7,r7',
        'bic r4,r7',
        'add r5,r4',
        # The sign bit, from the top of r3: 1 gives -r5, 0 gives r5.
        'lsls r3,#1',
        'sbc r7,r7,r7',
        'eor r5,r7',
        'sub r5,r7,r5',
        'strh r5,[r0],#2',
        'sub lr,#1',
        'tst lr,#31',
        'bne 2b',
        'cmp lr,#0',
        'bne 1b',
        BACK,
    ]
    return o


def draw2(b):
    """draw2: d coordinates from P_2. u gets y_2, the random words get the weights, and w the index reduced into
    [0, J).

    Arguments: r0 u, r1 random words, r2 w. Registers: r3 this u, r4 its place in REP, lr its grid index
    (the high word of jm * u). REP + 4 * reach is the grid point of index 0.
    Stack: [sp,#0..#24] the weights f_0..f_6 of the near steps, then the cumulative weights c_0..c_8 at
    [sp,#28..#60], with c_0 = 0 and c_8 = 2^32 - tail; [sp,#64] the end of w.

    The weight of a grid step: its squared distance times 16 w2 is split into a whole part, a shift, and a fraction;
    EXPT is read at the top 9 bits of the fraction, less a linear correction with slope, and shifted. The eight
    weights are scaled to sum to about 2^32 - tail. A random word in the top tail values takes a far step.
    """
    o = [
        SAVE,
        'sub sp,#72',
        'ldr r5,=EXPT',
        'ldr r6,=%d' % (16 * b.w2),
        'ldr r7,=%d' % b.slope,
        'mov r8,#0',
        'mvn r9,#%d' % (b.tail - 1),
        'str r8,[sp,#28]',
        'str r9,[sp,#60]',
        'add r8,r2,#%d' % b.d,
        'str r8,[sp,#64]',
        # Label 1: a coordinate.
        '1:',
        'ldr r3,[r0]',
        'ldr r8,=%d' % b.jm,
        'ldr r4,=REP+%d' % (4 * (b.reach - 3)),
        'umull r8,lr,r8,r3',
        'add r4,r4,lr,lsl #2',
    ]
    for n, s in enumerate(ORDER):
        # r10 the whole part, r9 the fraction, r11 the weight; r12 the sum of the weights.
        o += [
            'ldr r8,[r4,#%d]' % (4 * (s + 3)),
            'sub r8,r3',
            'mul r8,r8,r8',
            'umull r9,r10,r8,r6',
            'lsr r11,r9,#23',
            'ldr r11,[r5,r11,lsl #2]',
            'lsl r9,#9',
            'umull r8,r9,r9,r7',
            'umull r8,r9,r9,r11',
            'sub r11,r9',
        ]
        o += ['lsr r11,r10', 'add r12,r11'] if n else ['lsr r12,r11,r10']
        o += ['str %s,[sp,#%d]' % ('r11' if n else 'r12', 4 * n)] * (n < 7)
    # With x = 2^32 - sum: r12 = (x - tail - 16)(1 + (x + x^2 / 2^32) / 2^32), about 2^32 ((2^32 - tail) / sum - 1).
    o += [
        'rsb r12,#0',
        'umull r8,r9,r12,r12',
        'add r9,r12',
        'sub r12,#%d' % (b.tail + 16),
        'umull r8,r9,r9,r12',
        'add r12,r9',
        'ldr r4,[r1]',
        'mov r11,#0',
    ]
    for n in range(7):
        # c_{n+1} = c_n + f_n + 2 + f_n r12 / 2^32; r11 counts the bounds at or below the random word.
        o += ['ldr r8,[sp,#%d]' % (4 * n)] + ['add r10,r8', 'add r10,#2'] * (n > 0) + ['add r10,r8,#2'] * (n == 0)
        o += ['umull r8,r9,r8,r12', 'add r10,r9', 'str r10,[sp,#%d]' % (32 + 4 * n), 'cmp r4,r10', 'adc r11,#0']
    # Nibble n holds ORDER[n] + 3.
    code = sum(s + 3 << 4 * n for n, s in enumerate(ORDER))
    o += [
        # r9 = the chosen weight, r8 = its step ORDER[r11]; a word of the top tail values goes to label 3.
        'add r8,sp,r11,lsl #2',
        'ldrd r8,r9,[r8,#28]',
        'sub r9,r8',
        'ldr r8,=%d' % code,
        'lsl r11,#2',
        'lsr r8,r11',
        'and r8,#15',
        'sub r8,#3',
        'adds r4,#%d' % b.tail,
        'bcs 3f',
        # Label 2: store the weight; y_2 = REP[grid index + step] - u; w = the index plus J if negative, less J if >= J.
        '2:',
        'str r9,[r1],#4',
        'add r8,lr',
        'ldr r4,=REP+%d' % (4 * b.reach),
        'ldr r4,[r4,r8,lsl #2]',
        'mov r9,#%d' % b.J,
        'sub r4,r3',
        'str r4,[r0],#4',
        'and r10,r9,r8,asr #31',
        'add r8,r10',
        'cmp r8,r9',
        'sbc r10,r10,r10',
        'bic r9,r10',
        'sub r8,r9',
        'strb r8,[r2],#1',
        'ldr r8,[sp,#64]',
        'cmp r2,r8',
        'bne 1b',
        'add sp,#72',
        BACK,
        # Label 3: r4 = word - (2^32 - tail). Below 8: step -4, weight 8; below 16: step 5, weight 8;
        # else weight 1 and, with r4 = (r4 - 16) / 2, step r4 + 6 if the bit shifted out is 1, else -5 - r4.
        '3:',
        'mov r9,#8',
        'mvn r8,#3',
        'cmp r4,#8',
        'blo 2b',
        'mov r8,#5',
        'subs r4,#16',
        'blo 2b',
        'mov r9,#1',
        'lsrs r4,#1',
        'add r8,r4,#6',
        'bcs 2b',
        'mvn r8,#4',
        'sub r8,r4',
        'b 2b',
    ]
    return o


def sparse(b, size):
    """sparse8, sparse16 or sparse32 (size 1, 2 or 4 bytes a lane): o = the sum over the b.k offsets of the bytes
    of v from each offset, lane by lane.

    Arguments: r0 o, r1 v, r2 the k byte offsets (16 bits each). r4-r11 hold eight words of the result at a time;
    the first offset loads them, the others add. r3 the end of the offsets; [sp] o, [sp,#4] its end.
    """
    add = {1: 'sadd8', 2: 'sadd16', 4: 'add'}[size]
    # ldrd for 32-bit lanes; two ldr otherwise, which allow unaligned addresses.
    load = lambda i: (
        ['ldrd r0,lr,[r12,#%d]' % (4 * i)]
        if size == 4
        else ['ldr r0,[r12,#%d]' % (4 * i), 'ldr lr,[r12,#%d]' % (4 * i + 4)]
    )
    o = [
        SAVE,
        'add r3,r0,#%d' % (b.d * size),
        'push {r0,r3}',
        'add r3,r2,#%d' % (2 * b.k),
        '1:',
        'ldrh r12,[r2],#2',
        'add r12,r1',
    ]
    o += ['ldr r%d,[r12,#%d]' % (4 + i, 4 * i) for i in range(8)] + ['2:', 'ldrh r12,[r2],#2', 'add r12,r1']
    for i in range(0, 8, 2):
        o += load(i) + ['%s r%d,r%d,r0' % (add, 4 + i, 4 + i), '%s r%d,r%d,lr' % (add, 5 + i, 5 + i)]
    # Store eight words, move v on by 32 bytes and return to the first offset.
    return o + [
        'cmp r2,r3',
        'bne 2b',
        'ldrd r0,lr,[sp]',
        'stm r0!,{r4-r11}',
        'str r0,[sp]',
        'add r1,#32',
        'sub r2,#%d' % (2 * b.k),
        'cmp r0,lr',
        'bne 1b',
        'add sp,#8',
        BACK,
    ]


def stream():
    """stream: output block n of BLAKE3 whose last input block is zero: the rounds of
    ../../../shared/device-kit/blake3_asm.py without message words.

    Arguments: r0 the 16 output words, r1 the chaining value, r2 n. Rows: a in r0-r3 and b in r4-r7 from the chaining
    value; c the first four IV words; d in r8-r11: counter n, 0, block length 64, flags 10 (chunk end and root).
    Two words of row c stay in r12 and lr, and change places with the other two on the stack ([sp] words 0 and 1,
    [sp,#8] words 2 and 3) twice a round. [sp,#32] holds r0 and [sp,#36] r1.
    The rotations by 7 of row b and by 8 of row d are left pending and folded into the next instruction that reads
    the word, as a ror operand.
    Output: words 0-7 are rows a and b xor rows c and d; words 8-15 are rows c and d xor the chaining value.
    """
    IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]
    o = [
        'push {r0,r1,r4-r11,lr}',
        'sub sp,#32',
        'mov r8,r2',
        'mov r9,#0',
        'mov r10,#64',
        'mov r11,#10',
        'ldr r12,=%d' % IV[2],
        'ldr lr,=%d' % IV[3],
        'strd r12,lr,[sp,#8]',
        'ldr r12,=%d' % IV[0],
        'ldr lr,=%d' % IV[1],
        'ldm r1,{r0-r7}',
    ]
    for r in range(7):
        for g in range(8):
            # g < 4: column i; g >= 4: diagonal i.
            i, k = g % 4, g // 4
            a, x, c, d = 'r%d' % i, 'r%d' % (4 + (i + k) % 4), ('r12', 'lr')[i % 2], 'r%d' % (8 + (i + 3 * k) % 4)
            # The pending rotations; none in the first round's column steps.
            r7, r8 = ('', '') if r == k == 0 else (',ror #7', ',ror #8')
            o += ['strd r12,lr,[sp,#%d]' % (8 * k), 'ldrd r12,lr,[sp,#%d]' % (8 - 8 * k)] * (i == 2)
            # G: each eor leaves its result unrotated, and the next use rotates it.
            o += (
                f'add {a},{a},{x}{r7};eor {d},{a},{d}{r8};'
                f'add {c},{c},{d},ror #16;eor {x},{c},{x}{r7};'
                f'add {a},{a},{x},ror #12;eor {d},{a},{d},ror #16;'
                f'add {c},{c},{d},ror #8;eor {x},{c},{x},ror #12'
            ).split(';')
    o += [
        'strd r12,lr,[sp]',
        'eor r0,r12',
        'eor r1,lr',
        'ldrd r12,lr,[sp,#8]',
        'eor r2,r12',
        'eor r3,lr',
        'ldr r12,[sp,#32]',
    ]
    # (x ror 7) ^ (y ror 8) = (x ^ (y ror 1)) ror 7
    o += sum((['eor r%d,r%d,r%d,ror #1' % (4 + i, 4 + i, 8 + i), 'ror r%d,#7' % (4 + i)] for i in range(4)), [])
    o += ['stm r12!,{r0-r7}', 'ldr r0,[sp,#36]', 'ldm r0,{r0-r7}'] + [
        'eor r%d,r%d,r%d,ror #8' % (4 + i, 4 + i, 8 + i) for i in range(4)
    ]
    return (
        o
        + ['ldm sp,{r8-r11}']
        + ['eor r%d,r%d' % (i, 8 + i) for i in range(4)]
        + ['stm r12,{r0-r7}', 'add sp,#40', BACK]
    )


def join(b):
    """join: from residues x_1 modulo p_1 and x_0 modulo p_0, the value modulo q, less a vector; two per loop.

    Arguments: r0 residues modulo p_1 and result, r1 residues modulo p_0, r2 the vector to subtract.
    h = (x_1 - x_0) / p_0 modulo p_1 and then x_0 + p_0 h modulo q, each by a Montgomery reduction, with the
    constants in r3-r9. The result minus the vector gets q added while it is negative, twice. [sp] the end of r0.
    """
    R, (p0, p1), q = 2**32, PRIMES, b.q
    c = dict(
        r3=cen(pow(p0, -1, p1) * R, p1),
        r4=p1,
        r5=-pow(p1, -1, R) % R,
        r6=cen(R, q),
        r7=cen(p0 * R, q),
        r8=q,
        r9=-pow(q, -1, R) % R,
    )
    body = [
        # r10 = h, modulo p_1.
        'ldr r10,[r0]',
        'ldr r11,[r1],#4',
        'smull r12,r10,r10,r3',
        'rsb lr,r11,#0',
        'smlal r12,r10,lr,r3',
        'mul lr,r12,r5',
        'smlal r12,r10,lr,r4',
        # r11 = x_0 + p_0 h, modulo q.
        'smull r12,r11,r11,r6',
        'smlal r12,r11,r10,r7',
        'mul lr,r12,r9',
        'ldr r10,[r2],#4',
        'smlal r12,r11,lr,r8',
        'sub r11,r10',
        'and r10,r8,r11,asr #31',
        'add r11,r10',
        'and r10,r8,r11,asr #31',
        'add r11,r10',
        'str r11,[r0],#4',
    ]
    return (
        [SAVE, 'add r3,r0,#%d' % (4 * b.d), 'push {r3}']
        + ['ldr %s,=%d' % x for x in c.items()]
        + ['1:']
        + 2 * body
        + ['ldr r10,[sp]', 'cmp r0,r10', 'bne 1b', 'add sp,#4', BACK]
    )


def gather(b):
    """gather: g += a^* b / 2^32 on transforms, four words per loop.

    Arguments: r0 sums, r1 a, read backwards from its last word, r2 b, read forwards, r3 z: the prime in r3 and
    the Montgomery constant in r4. lr the end of the sums.
    """
    body = [
        'ldr r5,[r1],#-4',
        'ldr r6,[r2],#4',
        'ldr r7,[r0]',
        'smull r5,r6,r5,r6',
        'mul r12,r5,r4',
        'smlal r5,r6,r12,r3',
        'add r7,r6',
        'str r7,[r0],#4',
    ]
    return (
        ['push {r4-r7,lr}', 'ldm r3,{r3,r4}', 'add r1,#%d' % (4 * b.d - 4), 'add lr,r0,#%d' % (4 * b.d), '1:']
        + 4 * body
        + ['cmp r0,lr', 'bne 1b', 'pop {r4-r7,pc}']
    )


def horner():
    """horner: the number o of len words times m, plus c, in place.

    Arguments: r0 o, r1 len (then the end of o), r2 m, r3 c, which carries from word to word.
    Two words at a time; the buffer is zero above its length.
    """
    return [
        'push {r4-r7,lr}',
        'add r1,r0,r1,lsl #2',
        '1:',
        'ldrd r4,r5,[r0]',
        'mov r6,#0',
        'mov r7,#0',
        'umaal r6,r3,r4,r2',
        'umaal r7,r3,r5,r2',
        'strd r6,r7,[r0],#8',
        'cmp r0,r1',
        'blo 1b',
        'pop {r4-r7,pc}',
    ]


def load16(b):
    """load16: o[i] = x[i] for d coefficients, sign-extended from 16 to 32 bits. Arguments: r0 o, r1 x; lr the end of
    o. Four values per step, sixteen per loop."""
    body = ['ldm r1!,{r3,r5}', 'sxth r2,r3', 'asr r3,#16', 'sxth r4,r5', 'asr r5,#16', 'stm r0!,{r2-r5}']
    return ['push {r4,r5,lr}', 'add lr,r0,#%d' % (4 * b.d), '1:'] + 4 * body + ['cmp r0,lr', 'bne 1b', 'pop {r4,r5,pc}']


def write(b, path, more=128):
    """Writes the kernels of the build b to the file path and returns path. more: the bytes past a query's part of
    its first further output that scan accepts before it asks for a longer one."""
    o = ['// written by kernels.py', '.syntax unified', '.thumb']
    for n, f in dict(
        ntt=transform(b.d, 0),
        intt=transform(b.d, 1),
        mac=mac(b),
        scan=scan(b, more),
        product=product(),
        draw1=draw1(b),
        draw2=draw2(b),
        stream=stream(),
        join=join(b),
        gather=gather(b),
        horner=horner(),
        load16=load16(b),
        sparse8=sparse(b, 1),
        sparse16=sparse(b, 2),
        sparse32=sparse(b, 4),
    ).items():
        o += fn(n, f)
    open(path, 'w').write('\n'.join(o) + '\n')
    return path
