# Writes, for one format, the Thumb-2 kernels of field.h: mul, mad, sqr, scatter, gather, planes and blocks, plus
# polys when the format is not SHAKE128.
#
# Run as `python3 kernels.py NAME`; the assembly goes to standard output. A NAME that starts with 'shake' selects
# the SHAKE128 field, GF(2)[x]/(x^128 + x^7 + x^2 + x + 1). Any other NAME selects the BLAKE3 field, whose elements
# are lo + hi y with lo, hi in GF(2^64) = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1) and y^2 = y + x^61, and
# tables.bases(NAME)[0] gives the linear map that polys applies.
#
# Two levels of Karatsuba on 32-bit words reduce a product of two 128-bit elements to nine carry-less 32 x 32
# products, each made with umull/umlal on the bits of the factors taken four apart, so that integer carries
# cannot reach a bit that is kept. Choices on secret bits use the carry flag and conditional eors inside IT
# blocks; products on bit planes read tables at offsets given in m.
import sys, tables

# Entry and exit of every kernel but blocks: callee-saved r4-r11 and the return address, 36 bytes.
SAVE, BACK = 'push {r4-r11,lr}', 'pop {r4-r11,pc}'


def fn(name, body):
    """Returns the lines body as the global Thumb function name, in a dedicated section."""
    return [
        '.section .text.%s,"ax"' % name,
        '.global %s' % name,
        '.type %s,%%function' % name,
        '.thumb_func',
        '%s:' % name,
    ] + body


# x3(d, s1, s2, ...): d ^= s1, d ^= s2, ...; each operand may carry a shift, such as 'r4,lsl #3'.
x3 = lambda d, *t: ['eor %s,%s' % (d, s) for s in t]


def cl32(i):
    """Carry-less product of stack words i and 9 + i, left in r8 (low word) and r9 (high word).

    Both factors are split by bit position mod 4: x into r0-r3, y into r4-r7, part k keeping the bits that are
    k mod 4. The integer product of two parts puts at most 8 terms in one column, so its count stays below 16 and
    its carries never reach the next bit of the same residue. Two such products may share a sum (umull then
    umlal) when their counts add up to at most 15. Output residue k takes the pairs (a, b) with a + b = k mod 4:
    the first group goes to its accumulator directly, later groups to r12:lr and are xored in. The accumulator
    is r8:r9 for residue 0 and r10:r11 for the others, masked to its residue and xored into r8:r9.
    Clobbers r0-r7, r10-r12 and lr.
    """
    x = ['r0', 'r1', 'r2', 'r3']
    y = ['r4', 'r5', 'r6', 'r7']
    out = ['ldr r3,[sp,#%d]' % (4 * i), 'ldr r7,[sp,#%d]' % (36 + 4 * i)]
    # Part 3 is written last, since the whole word is read from its register.
    for v in (x, y):
        out += ['and %s,%s,#0x%x' % (v[k], v[3], 0x11111111 << k) for k in range(4)]
    for k, groups in enumerate(
        (
            [[(0, 0), (1, 3)], [(2, 2)], [(3, 1)]],  # bits 0 mod 4
            [[(0, 1), (2, 3)], [(1, 0), (3, 2)]],  # bits 1 mod 4
            [[(0, 2), (3, 3)], [(1, 1)], [(2, 0)]],  # bits 2 mod 4
            [[(0, 3)], [(1, 2)], [(2, 1)], [(3, 0)]],  # bits 3 mod 4
        )
    ):
        z = ('r8', 'r9') if k == 0 else ('r10', 'r11')
        for n, g in enumerate(groups):
            d = z if n == 0 else ('r12', 'lr')
            out += ['%s %s,%s,%s,%s' % ('umlal' if j else 'umull', *d, x[a], y[b]) for j, (a, b) in enumerate(g)]
            if n:
                out += ['eor %s,r12' % z[0], 'eor %s,lr' % z[1]]
        out += ['and %s,#0x%x' % (r, 0x11111111 << k) for r in z] + (['eor r8,r10', 'eor r9,r11'] if k else [])
    return out


def reduce(w, taps):
    """Folds the upper half of the words w into the lower half, modulo x^(16 len(w)) + 1 + the x^t for t in taps.

    w lists registers, low word first. Words are folded from the top down, each into the words len(w)/2 below
    it, so that what spills into the upper half is folded in its turn. Every tap must lie in 1..31.
    """
    n = len(w) // 2
    out = []
    for i in range(len(w) - 1, n - 1, -1):
        h = w[i]
        out += x3(w[i - n + 1], *['%s,lsr #%d' % (h, 32 - t) for t in taps]) + x3(
            w[i - n], h, *['%s,lsl #%d' % (h, t) for t in taps]
        )
    return out


# Adds q x^61 to the four words w, where q is two words: the term hi^2 x^61 that y^2 = y + x^61 gives.
times61 = (
    lambda w, q: x3(w[1], q[0] + ',lsl #29')
    + x3(w[2], q[0] + ',lsr #3', q[1] + ',lsl #29')
    + x3(w[3], q[1] + ',lsr #3')
)


def product(shake, add):
    """Body of mul (add = 0: r = a b) or mad (add = 1: r += a b), with r0 = r, r1 = a, r2 = b.

    Stack: words 0-8 hold a0 a1 a0+a1 a2 a3 a2+a3 a0+a2 a1+a3 and the sum of all, words 9-17 the same of b, and
    sp+72 the pointer r. Each of the nine products cl32(i) is written back over words i (low) and 9 + i (high),
    except the last, which stays in r8:r9. Karatsuba then joins them into three 128-bit products, low word first:
    L = (a0 a1)(b0 b1) in r1 r6 r7 r5, H = (a2 a3)(b2 b3) in r2 r12 lr r11 and
    M = (a0+a2 a1+a3)(b0+b2 b1+b3) in r0 r8 r9 r3. shake selects the field of the format, as in the file header.
    """
    out = [SAVE, 'push {r0}', 'sub sp,#72']
    for k, p in enumerate(('r1', 'r2')):  # a0 a1 a0+a1 a2 a3 a2+a3 a0+a2 a1+a3 and the sum of all
        out += [
            'ldm %s,{r3,r4,r6,r7}' % p,
            'eor r5,r3,r4',
            'eor r8,r6,r7',
            'eor r9,r3,r6',
            'eor r10,r4,r7',
            'eor r11,r9,r10',
        ] + (['stm sp,{r3-r11}'] if k == 0 else ['add r12,sp,#36', 'stm r12,{r3-r11}'])
    for i in range(9):
        out += cl32(i) + (['str r8,[sp,#%d]' % (4 * i), 'str r9,[sp,#%d]' % (36 + 4 * i)] if i < 8 else [])
    # Loads into rs, in turn, the low and high words of products 3k, 3k + 1 and 3k + 2.
    ld = lambda rs, k: ['ldr %s,[sp,#%d]' % (r, 4 * (3 * k + j // 2) + 36 * (j & 1)) for j, r in enumerate(rs)]
    # Products of the low halves (a b), of the high halves (c d) and of the sums (e f) -> a e f d
    join = lambda a, b, c, d, e, f: x3(e, a, b, c) + x3(f, b, c, d)  # (a b), (c d), (e f) -> a e f d
    # For M, the product of the sums is the ninth, still in r8:r9.
    out += ld(['r0', 'r1', 'r2', 'r3'], 2) + join('r0', 'r1', 'r2', 'r3', 'r8', 'r9')
    M = ['r0', 'r8', 'r9', 'r3']
    out += ld(['r1', 'r2', 'r4', 'r5', 'r6', 'r7'], 0) + join('r1', 'r2', 'r4', 'r5', 'r6', 'r7')
    L = ['r1', 'r6', 'r7', 'r5']
    out += ld(['r2', 'r4', 'r10', 'r11', 'r12', 'lr'], 1) + join('r2', 'r4', 'r10', 'r11', 'r12', 'lr')
    H = ['r2', 'r12', 'lr', 'r11']
    if shake:
        # The 256-bit product L + (L + H + M) x^64 + H x^128, words L0 L1 M0 M1 M2 M3 H2 H3 after the sums.
        out += (
            x3(L[2], H[0])
            + x3(L[3], H[1])
            + x3(M[0], L[0], L[2])
            + x3(M[1], L[1], L[3])
            + x3(M[2], H[2], L[2])
            + x3(M[3], H[3], L[3])
        )
        w = L[:2] + M + H[2:]
        out += reduce(w, (1, 2, 7))
        w = w[:4]
    else:
        # hi = M + L, which is (L + H + M) + H; lo = L + x^61 H; each half reduced modulo x^64 + x^4 + x^3 + x + 1.
        out += (
            sum((x3(a, b) for a, b in zip(M, L)), [])
            + reduce(H, (1, 3, 4))
            + times61(L, H)
            + reduce(L, (1, 3, 4))
            + reduce(M, (1, 3, 4))
        )
        w = L[:2] + M[:2]
    out += ['ldr r4,[sp,#72]']  # the pointer r
    if add:
        # r2, r3, r5 and r7 are free by now.
        out += ['ldm r4,{r2,r3,r5,r7}'] + sum((x3(a, b) for a, b in zip(w, ('r2', 'r3', 'r5', 'r7'))), [])
    return out + ['strd %s,%s,[r4]' % tuple(w[:2]), 'strd %s,%s,[r4,#8]' % tuple(w[2:]), 'add sp,#76', BACK]


def square(shake):
    """Body of sqr: r = r^(2^n), with r0 = r and r1 = n, the count of squarings.

    The element stays in r2-r5 through the loop. Squaring spreads the bits apart. Each word is cut into bytes 0
    and 1 (l) and bytes 2 and 3 (h), one byte per halfword, and each byte is spread over 16 bits with zeros
    between. Next, the eight words r6-r11, r12, lr are reduced as in product.
    """
    a = ['r2', 'r3', 'r4', 'r5']
    w = ['r6', 'r7', 'r8', 'r9', 'r10', 'r11', 'r12', 'lr']
    out = [SAVE, 'ldm r0,{r2-r5}', '1:']
    for i, x in enumerate(a):
        l, h = w[2 * i : 2 * i + 2]
        out += [
            'uxtb16 %s,%s' % (h, x),  # bytes 0 and 2
            'uxtb16 %s,%s,ror #8' % (x, x),  # bytes 1 and 3
            'pkhbt %s,%s,%s,lsl #16' % (l, h, x),  # bytes 0 and 1
            'pkhtb %s,%s,%s,asr #16' % (h, x, h),  # bytes 2 and 3
        ]
        for r in (l, h):
            out += sum(
                (
                    ['orr %s,%s,%s,lsl #%d' % (r, r, r, s), 'and %s,#0x%x' % (r, m)]
                    for s, m in ((4, 0x0F0F0F0F), (2, 0x33333333), (1, 0x55555555))
                ),
                [],
            )
    if shake:
        out += reduce(w, (1, 2, 7))
        r = w[:4]
    else:
        # (lo + hi y)^2 = lo^2 + x^61 hi^2 + hi^2 y, with hi^2 reduced first.
        out += reduce(w[4:], (1, 3, 4)) + times61(w, w[4:6]) + reduce(w[:4], (1, 3, 4))
        r = w[:2] + w[4:6]
    return out + ['mov %s,%s' % p for p in zip(a, r)] + ['subs r1,#1', 'bne 1b', 'stm r0,{r2-r5}', BACK]


# If the carry flag is set, r4-r7 ^= r8-r11: four conditional eors in one IT block.
pick = ['itttt cs'] + ['eorcs r%d,r%d' % (4 + i, 8 + i) for i in range(4)]


def scatter():
    """Body of scatter: r[l] += bit l of bits, times e, for l < 32.

    r0 = r, stepping over the 32 elements of four words; r1 = bits, shifted out into the carry one bit at a time;
    r2 = e, held in r8-r11. r3 counts four passes of eight elements.
    """
    return (
        [SAVE, 'ldm r2,{r8-r11}', 'movs r3,#4', '1:']
        + sum((['ldm r0,{r4-r7}', 'lsrs r1,#1'] + pick + ['stm r0!,{r4-r7}'] for _ in range(8)), [])
        + ['subs r3,#1', 'bne 1b', BACK]
    )


def gather():
    """Body of gather: r = the sum of t[l] over the set bits l of the words of bits.

    r0 = r, r1 = t, stepping one element at a time; r2 = bits; r3 = the count of words in bits. The sum is kept
    in r4-r7 and every t[l] is read into r8-r11. r12 holds the current word of bits; lr counts four passes of
    eight bits.
    """
    return (
        [SAVE]
        + ['movs r%d,#0' % i for i in range(4, 8)]
        + ['1:', 'ldr r12,[r2],#4', 'mov lr,#4', '2:']
        + sum((['ldm r1!,{r8-r11}', 'lsrs r12,#1'] + pick for _ in range(8)), [])
        + ['subs lr,#1', 'bne 2b', 'subs r3,#1', 'bne 1b', 'stm r0,{r4-r7}', BACK]
    )


def planes():  # r0 a, r1 b, r2 n, r3 m; four tables of 16 sums on the stack, read at the public offsets in m
    """Body of planes(a, b, n, m, how): for each of n groups of 16 planes (64 bytes), a += m b, then b += a if
    how & 1; when how & 2, m lies in GF(2^8).

    r0 = a, r1 = b, r2 = n, r3 = m, and how is read from the stack above the saved registers. For each group,
    table j (bytes 64j to 64j + 63 of the stack) holds in entry e the sum of the planes 4j + i of b for the set
    bits i of e; entry 0 is zero. m holds byte offsets from sp into these tables. how = 2 runs loop(2), how = 3
    runs loop(3), and smaller values run loop(1).
    """

    def table():
        """Fills the four tables from the group at r1, through lr; r1 keeps its value."""
        out = ['add lr,sp,#4']
        for j in range(4):
            # Planes b0 b1 b2 go to r5 r6 r8, b3 to r4; entries 1-7 are the sums of b0 b1 b2, entries 8-15 those
            # plus b3.
            out += (
                [
                    'ldm r1!,{r5,r6,r8}',
                    'ldr r4,[r1],#4',
                    'eor r7,r5,r6',
                    'eor r9,r8,r5',
                    'eor r10,r8,r6',
                    'eor r11,r8,r7',
                    'stm lr!,{r5-r11}',
                ]
                + ['eor r%d,r4' % i for i in range(5, 12)]
                + ['stm lr!,{r4-r11}']
                + ['add lr,#4'] * (j < 3)  # skips entry 0 of the next table
            )
        return out + ['sub r1,#64']

    def loop(how):
        """The loop over the groups for one value of how, at local label how + 1."""
        out = ['%d:' % (how + 1)] + table()
        b = how & 1  # whether b += a
        if how & 2:
            # Word p of m holds two offsets from sp for plane p; the same offsets from sp + 128 (lr), in the tables
            # of planes 8-15, give plane p + 8.
            out += ['add lr,sp,#128']
            for p in range(8):
                out += [
                    'ldr r4,[r3,#%d]' % (4 * p),
                    'uxtb r5,r4',
                    'uxtb r4,r4,ror #8',
                    'ldr r6,[sp,r5]',
                    'ldr r7,[sp,r4]',
                    'ldr r5,[lr,r5]',
                    'ldr r4,[lr,r4]',
                    'ldr r8,[r0,#%d]' % (4 * p),
                    'ldr r9,[r0,#%d]' % (4 * p + 32),
                ]
                out += (
                    ['ldr r10,[r1,#%d]' % (4 * p), 'ldr r11,[r1,#%d]' % (4 * p + 32)] * b
                    + x3('r8', 'r6', 'r7')
                    + x3('r9', 'r5', 'r4')
                    + (x3('r10', 'r8') + x3('r11', 'r9')) * b
                )
                out += ['str r8,[r0,#%d]' % (4 * p), 'str r9,[r0,#%d]' % (4 * p + 32)] + [
                    'str r10,[r1,#%d]' % (4 * p),
                    'str r11,[r1,#%d]' % (4 * p + 32),
                ] * b
        else:
            # Word p of m holds four offsets from sp; plane p of a gets the sum of the four entries read there.
            for p in range(16):
                out += (
                    ['ldr r4,[r3,#%d]' % (4 * p), 'uxtb r5,r4', 'uxtb r6,r4,ror #8', 'uxtb r7,r4,ror #16', 'lsr r4,#24']
                    + ['ldr r%d,[sp,r%d]' % (i, i) for i in range(4, 8)]
                    + ['ldr r8,[r0,#%d]' % (4 * p)]
                )
                out += (
                    ['ldr r9,[r1,#%d]' % (4 * p)] * b
                    + x3('r8', 'r4', 'r5', 'r6', 'r7')
                    + x3('r9', 'r8') * b
                    + ['str r8,[r0,#%d]' % (4 * p)]
                    + ['str r9,[r1,#%d]' % (4 * p)] * b
                )
        return out + ['add r0,#64', 'add r1,#64', 'subs r2,#1', 'bne %db' % (how + 1), 'add sp,#256', BACK]

    # how is the fifth argument, at sp + 36 after SAVE.
    out = (
        [SAVE, 'ldr r4,[sp,#36]', 'sub sp,#256', 'movs r5,#0']
        + ['str r5,[sp,#%d]' % (64 * j) for j in range(4)]  # entry 0 of each table
        + ['cmp r4,#2', 'beq 3f', 'bhi 4f']
    )
    return out + loop(1) + loop(2) + loop(3)


# Exchanges bit k of b with bit k + n of a for the bits k set in m, with t as scratch.
swap = lambda a, b, t, n, m: [
    'eor %s,%s,%s,lsr #%d' % (t, b, a, n),
    'and %s,#0x%x' % (t, m),
    'eor %s,%s' % (b, t),
    'eor %s,%s,%s,lsl #%d' % (a, a, t, n),
]


def polys(val):
    """Body of polys, for the BLAKE3 field, applying the linear map given by val (from tables.bases).

    r0: four groups of 16 planes. The map to words is linear over GF(2^64), which lets 32 elements of that field
    go through it together.

    First a 4 x 4 transpose, in place: bit 4q + r of word 16g + p becomes bit 4q + g of plane p of group r. Then
    bit 8j + k of img[i] says whether word i feeds output bit 8j + k. Output byte j is made in r1-r8,
    accumulator k holding output bit 8j + k in every bit position, and stored as block j of eight words at
    sp + 32j. Bit and byte transposes then write the result back over the input.
    """
    out = [SAVE, 'sub sp,#256', 'mov lr,#16', '1:'] + ['ldr r%d,[r0,#%d]' % (1 + g, 64 * g) for g in range(4)]
    out += (
        swap('r1', 'r2', 'r5', 1, 0x55555555)
        + swap('r3', 'r4', 'r5', 1, 0x55555555)
        + swap('r1', 'r3', 'r5', 2, 0x33333333)
        + swap('r2', 'r4', 'r5', 2, 0x33333333)
    )
    out += ['str r%d,[r0,#%d]' % (1 + g, 64 * g) for g in range(1, 4)] + [
        'str r1,[r0],#4',
        'subs lr,#1',
        'bne 1b',
        'sub r0,#64',
    ]
    img = [val[8 * (i % 16) + i // 16] for i in range(64)]
    assert max(img) < 2**64
    for j in range(8):
        acc = ['r%d' % (1 + i) for i in range(8)]
        live = set()  # accumulators already written: the first write is a mov
        for i in range(0, 64, 3):
            # Words i, i + 1, i + 2 go to r9, r10, r11. Bit s of pat[a] says whether word i + s feeds
            # accumulator a; each pattern in use is summed once, pairs in r12 or lr and all three in lr.
            n = min(3, 64 - i)
            pat = {a: sum((img[i + s] >> 8 * j + k & 1) << s for s in range(n)) for k, a in enumerate(acc)}
            need = set(pat.values())
            reg = {1: 'r9', 2: 'r10', 4: 'r11'}
            out += ['ldr %s,[r0,#%d]' % (reg[1 << s], 4 * (i + s)) for s in range(n) if any(p >> s & 1 for p in need)]
            # In this order, 7 is made from 3 before 5 overwrites r12, and 6 overwrites lr after 7 is used.
            for p, (d, u, v) in {
                1: (0, 0, 0),
                2: (0, 0, 0),
                4: (0, 0, 0),
                3: ('r12', 1, 2),
                7: ('lr', 3, 4),
                5: ('r12', 1, 4),
                6: ('lr', 2, 4),
            }.items():
                if d and (p in need or p == 3 and 7 in need):
                    out.append('eor %s,%s,%s' % (d, reg[u], reg[v]))
                    reg[p] = d
                for a in acc:
                    if pat[a] == p:
                        out.append('%s %s,%s' % ('eor' if a in live else 'mov', a, reg[p]))
                        live.add(a)
        # 8 x 8 bit transposes within each byte of the eight accumulators.
        for s, m in ((1, 0x55555555), (2, 0x33333333), (4, 0x0F0F0F0F)):
            out += sum((swap(acc[k], acc[k + s], 'r9', s, m) for k in range(8) if not k & s), [])
        out += ['add r12,sp,#%d' % (32 * j), 'stm r12,{r1-r8}']
    # Word u of blocks 4h to 4h + 3: a byte transpose, stored at word 16 (u & 3) + 4k + 2 (u >> 2) + h of r0.
    for h in range(2):
        for u in range(8):
            out += (
                ['ldr r%d,[sp,#%d]' % (1 + k, 32 * (4 * h + k) + 4 * u) for k in range(4)]
                + swap('r1', 'r2', 'r5', 8, 0x00FF00FF)
                + swap('r3', 'r4', 'r5', 8, 0x00FF00FF)
            )
            out += [
                'pkhbt r5,r1,r3,lsl #16',
                'pkhtb r3,r3,r1,asr #16',
                'pkhbt r6,r2,r4,lsl #16',
                'pkhtb r4,r4,r2,asr #16',
            ] + [
                'str %s,[r0,#%d]' % (r, 4 * (16 * (u & 3) + 4 * k + 2 * (u >> 2) + h))
                for k, r in enumerate(('r5', 'r6', 'r3', 'r4'))
            ]
    return out + ['add sp,#256', BACK]


def blocks():
    """Body of blocks(d, s, n): copies n times 32 bytes from s (r1) to d (r0), through r3-r10."""
    return ['push {r4-r10,lr}', '1:', 'ldm r1!,{r3-r10}', 'stm r0!,{r3-r10}', 'subs r2,#1', 'bne 1b', 'pop {r4-r10,pc}']


def text(name):
    """The assembly file for the format name: every kernel, and polys unless the format is SHAKE128."""
    shake = name[:5] == 'shake'
    out = (
        ['.syntax unified', '.thumb']
        + fn('mul', product(shake, 0))
        + fn('mad', product(shake, 1))
        + fn('sqr', square(shake))
        + fn('scatter', scatter())
        + fn('gather', gather())
        + fn('planes', planes())
        + fn('blocks', blocks())
    )
    if not shake:
        out += fn('polys', polys(tables.bases(name)[0]))
    return '// written by kernels.py\n' + '\n'.join(out) + '\n'


if __name__ == '__main__':
    sys.stdout.write(text(sys.argv[1]))
