# Writes the Cortex-M4 assembly kernels of the prover into one assembly file.
# Run as: python kernels.py OUT   (OUT is the .s file to write).
# Each kernel is built as a string of ';'-separated Thumb-2 instructions. Python loops unroll the kernels and
# compute their registers and offsets. fn() then appends each kernel to the output as a global function in its
# own .text section. Read-only tables of kernel addresses (KN, SH) are appended between the kernels.
# Carry-less products by masked integer products follow T. Pornin's constant-time GHASH in BearSSL.
import sys

o = '.syntax unified\n.thumb\n'


def fn(n, b):
    """Append function n to the output o.

    The function gets a dedicated section .text.n, a global symbol, Thumb function type, the body b with each
    ';' replaced by a newline, and a .size directive.
    """
    global o
    o += ('.section .text.%s,"ax"\n.global %s\n.type %s,%%function\n.thumb_func\n' '%s:\n%s\n' '.size %s,.-%s\n') % (
        n,
        n,
        n,
        n,
        b.replace(';', '\n'),
        n,
        n,
    )


# cmp: one BLAKE3 compression, for the unkeyed hash that gives the firmware id; stack m[16]@0 c[4]@64 cv,m,o,p @80
# cmp(cv, m, o, p): r0 = cv (8 words), r1 = m (16-word block), r2 = o (output), r3 = p (packed parameters).
# Stack after 'sub sp,#80': m copied to sp+0..63, row c (v8..v11) at sp+64..79,
# saved cv, m, o, p at sp+80, 84, 88, 92.
# State rows: a (v0..v3) in r0-r3, b (v4..v7) in r4-r7, c on the stack and worked through r12,
# d (v12..v15) in r8-r11. lr holds the current message word.
# Initial d: r8 = p >> 16 (counter), r9 = 0, r10 = p bits 0-7 (block length), r11 = p bits 8-14 (flags).
# Output: o[0..7] = v[0..7] ^ v[8..15]; if bit 15 of p is set, o[8..15] = v[8..15] ^ cv as well.
b = (
    'push {r0-r11,lr};sub sp,#80;'
    'ldm r1!,{r4-r11};mov r12,sp;stm r12!,{r4-r11};ldm r1,{r4-r11};stm r12!,{r4-r11};'  # copy m to sp+0
    'lsr r8,r3,#16;mov r9,#0;uxtb r10,r3;ubfx r11,r3,#8,#7;'  # d row from p
    'ldm r0,{r0-r7};'  # a and b rows from cv
)
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]
P = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
s = list(range(16))
# Seven rounds of eight G steps: g < 4 are the columns, g >= 4 the diagonals. s lists the message word indices of
# the round and is permuted by P after each round.
# Rotations are folded into the barrel shifter. After a G step the register of b holds the true b rotated left by
# 7, and the register of d holds the true d rotated left by 8. The next step applies 'ror #7' / 'ror #8' when it
# reads them. In the first round's column steps (f) b and d are still unrotated, and c is the IV constant loaded
# with movw/movt.
for r in range(7):
    for g in range(8):
        i = g % 4
        k = g // 4
        a, bb, c, d = 'r%d' % i, 'r%d' % (4 + (i + k) % 4), 64 + 4 * ((i + 2 * k) % 4), 'r%d' % (8 + (i + 3 * k) % 4)
        f = r == 0 and k == 0
        r7, r8 = ('', '') if f else (',ror #7', ',ror #8')
        b += 'ldr lr,[sp,#%d];' % (4 * s[2 * g]) + (
            'movw r12,#%d;movt r12,#%d;' % (IV[i] & 65535, IV[i] >> 16) if f else 'ldr r12,[sp,#%d];' % c
        )
        b += (
            f'add {a},{a},{bb}{r7};add {a},{a},lr;ldr lr,[sp,#{4*s[2*g+1]}];'
            f'eor {d},{a},{d}{r8};add r12,r12,{d},ror #16;eor {bb},r12,{bb}{r7};'  # d kept unrotated by 16
            f'add {a},{a},{bb},ror #12;add {a},{a},lr;'
            f'eor {d},{a},{d},ror #16;add r12,r12,{d},ror #8;eor {bb},r12,{bb},ror #12;'
            f'str r12,[sp,#{c}];'  # write c back
        )
    s = [s[p] for p in P]
# b ^ d with the pending rotations: (b ror 7) ^ (d ror 8) = (b ^ (d ror 1)) ror 7.
for i in range(4):
    b += f'eor r{4+i},r{4+i},r{8+i},ror #1;ror r{4+i},r{4+i},#7;'
b += (
    'ldr r12,[sp,#64];ldr lr,[sp,#68];eor r0,r12;eor r1,lr;'  # a ^= c
    'ldr r12,[sp,#72];ldr lr,[sp,#76];eor r2,r12;eor r3,lr;'
    'ldr r12,[sp,#88];ldr lr,[sp,#92];stm r12!,{r0-r7};'  # o[0..7]; r12 = o + 32, lr = p
    'tst lr,#0x8000;beq 1f;'  # bit 15 of p: also write o[8..15]
    'ldr r0,[sp,#80];ldm r0,{r0-r7};'  # reload cv
)
for i in range(4):
    b += f'eor r{4+i},r{4+i},r{8+i},ror #8;'
b += (
    'add lr,sp,#64;ldm lr,{r8-r11};eor r0,r8;eor r1,r9;eor r2,r10;eor r3,r11;'  # cv[0..3] ^ c
    'stm r12,{r0-r7};'
    '1:add sp,#96;pop {r4-r11,pc}'
)
fn('cmp', b)
# bfm, bfe, bfy, bfx(x, y, t, T): r0 = x and r1 = y, each 16 elements of 3 words (12-byte stride);
# r2 = t, 16 words; r3 = T, 1024 bytes of table space.
# First T is filled from y. Table g sits at T+256g and has 16-byte entries (3 words used). Entry e holds the XOR of
# the y[4g+q] for which bit q of e is set. Entry 0 is not written.
# Then for each row r, byte g of t[r] is added to T+256g as a byte offset (uxtab), and the selected entries are
# XORed into x[r]:
#   bfm: x += t y;  bfy: x += t y, then y[r] += x[r];
#   bfe: like bfy, but rows r < 8 use bytes 0, 1 only and rows r >= 8 bytes 2, 3 only;  bfx: bfe without y += x.
for nm in ('bfm', 'bfe', 'bfy', 'bfx'):
    b = 'push {r4-r11,lr};'
    for g in range(4):
        for j in range(3):
            st = lambda r, n: f'str r{r},[r3,#{256*g+16*n+4*j}];'
            # word j of y[4g..4g+3] in r4-r7; pair and triple XORs of the first three in r8-r11
            b += ''.join(f'ldr r{4+q},[r1,#{12*(4*g+q)+4*j}];' for q in range(4)) + (
                'eor r8,r4,r5;eor r9,r4,r6;eor r10,r5,r6;eor r11,r8,r6;'
            )
            # R lists the registers holding entries 1..7; entry 8 is r7; entries 9..15 are entries 1..7 ^ r7
            R = [4, 5, 8, 6, 9, 10, 11]
            b += (
                ''.join(st(r, n + 1) for n, r in enumerate(R))
                + st(7, 8)
                + ''.join(f'eor r{r},r7;' for r in R)
                + ''.join(st(r, n + 9) for n, r in enumerate(R))
            )
    # Row loop: r10 = t[r] (later word 0 of y[r]), r11/r12 = entry addresses, r4-r6 = x[r],
    # r7, r8, r11 and r9, lr, r12 = words of the two entries.
    for r in range(16):
        b += f'ldr r10,[r2,#{4*r}];'
        for h in ((r // 8,) if nm in ('bfe', 'bfx') else (0, 1)):
            # bytes 2h and 2h+1 of t[r] index tables 2h and 2h+1
            b += f'uxtab r11,r3,r10,ror #{16*h};uxtab r12,r3,r10,ror #{16*h+8};'
            if h == 0 or nm in ('bfe', 'bfx'):
                b += ''.join(f'ldr r{4+j},[r0,#{12*r+4*j}];' for j in range(3))
            A = 512 * h
            b += (
                f'ldr r7,[r11,#{A}];ldr r8,[r11,#{A+4}];ldr r11,[r11,#{A+8}];'
                f'ldr r9,[r12,#{A+256}];ldr lr,[r12,#{A+260}];ldr r12,[r12,#{A+264}];'
            )
            # t[r] is no longer needed after the last uxtab: reuse r10 for word 0 of y[r]
            if nm == 'bfe' or h and nm == 'bfy':
                b += f'ldr r10,[r1,#{12*r}];'
            b += 'eor r4,r7;eor r5,r8;eor r6,r11;eor r4,r9;eor r5,lr;eor r6,r12;'
        if nm in ('bfm', 'bfx'):
            b += ''.join(f'str r{4+j},[r0,#{12*r+4*j}];' for j in range(3))
            continue
        # store x[r], then y[r] += x[r]
        b += (
            f'eor r10,r4;ldr r8,[r1,#{12*r+4}];ldr r9,[r1,#{12*r+8}];'
            + ''.join(f'str r{4+j},[r0,#{12*r+4*j}];' for j in range(3))
            + f'eor r8,r5;eor r9,r6;'
            f'str r10,[r1,#{12*r}];str r8,[r1,#{12*r+4}];str r9,[r1,#{12*r+8}];'
        )
    fn(nm, b + 'pop {r4-r11,pc}')


def cl(n):
    """Return code for n carry-less 32x32 -> 64-bit products on the stack, then Karatsuba recombination.

    Operands: word i of the first factor at sp+4i, of the second at sp+4n+4i. Product i goes back to the same
    slots: low word at sp+4i, high word at sp+4n+4i.
    Each factor is split by the masks 0x11111111<<q (q = 0..3): the first into r0-r3, the second into r4-r7.
    Bit class z of the product (bits with index = z mod 4) is the XOR of the integer products r{q} * r{4+(z-q)%4}.
    These are summed with umull/umlal in the groups listed in gs (at most two products a group), the groups are
    XORed, and the sum is masked to class z. The result collects in r12 (low) and lr (high).
    Then each triple of products 3t, 3t+1, 3t+2 (p0, p1, p2) is combined into one 128-bit product
    in r{4t}..r{4t+3}: words p0lo, p0hi^p0lo^p1lo^p2lo, p0hi^p1lo^p1hi^p2hi, p1hi.
    Here p2 is the product of the XORed halves.
    """
    b = ''
    for i in range(n):
        b += f'ldr r3,[sp,#{4*i}];ldr r7,[sp,#{4*n+4*i}];' + ''.join(
            f'and r{q},r3,#{0x11111111<<q};and r{4+q},r7,#{0x11111111<<q};' for q in range(4)
        )
        for z, gs in enumerate(
            ([(0, 1), (2,), (3,)], [(0, 2), (1, 3)], [(0, 3), (1,), (2,)], [(0,), (1,), (2,), (3,)])
        ):
            for k, gq in enumerate(gs):
                # first group into r8:r9, later groups into r10:r11 and XORed into r8:r9
                for u, q in enumerate(gq):
                    b += f'{"umlal" if u else "umull"} {"r10,r11" if k else "r8,r9"},r{q},r{4+(z-q)%4};'
                if k:
                    b += 'eor r8,r10;eor r9,r11;'
            m = 0x11111111 << z
            b += f'and r8,#{m};and r9,#{m};orr r12,r8;orr lr,r9;' if z else f'and r12,r8,#{m};and lr,r9,#{m};'
        b += f'str r12,[sp,#{4*i}];str lr,[sp,#{4*n+4*i}];'
    for t in range(n // 3):
        q = 4 * t
        s = 12 * t
        h = 4 * n
        # r{q}, r{q+1} = p0; r{q+2}, r{q+3} = p1; r12, lr = p2
        b += (
            f'ldr r{q},[sp,#{s}];ldr r{q+1},[sp,#{h+s}];'
            f'ldr r{q+2},[sp,#{s+4}];ldr r{q+3},[sp,#{h+4+s}];'
            f'ldr r12,[sp,#{s+8}];ldr lr,[sp,#{h+8+s}];'
            f'eor r{q+1},r{q+2};eor r{q+2},r{q+1},r{q+3};eor r{q+2},lr;eor r{q+1},r{q};eor r{q+1},r12;'
        )
    return b


# red(q): code reducing the 128-bit value in r{q}..r{q+3} to 64 bits in r{q}, r{q+1} modulo x^64+x^4+x^3+x+1.
# Bit j of r{q+i} is the coefficient of x^(32i+j). Word r{q+3} is folded first, then r{q+2}; each word w folds
# as w ^ w<<1 ^ w<<3 ^ w<<4 into the two words 64 bits below it.
red = lambda q: ''.join(
    f'eor r{i-2},r{i};'
    + ''.join(f'eor r{i-2},r{i-2},r{i},lsl #{k};eor r{i-1},r{i-1},r{i},lsr #{32-k};' for k in (1, 3, 4))
    for i in (q + 3, q + 2)
)
b = 'push {r0,r4-r11,lr};'
# For each operand (r1, then r2) push the nine words to multiply: a0, a1, a0^a1, a2, a3, a2^a3, a0^a2, a1^a3,
# a0^a1^a2^a3. These are the Karatsuba terms that cl(9) expects.
for p in (1, 2):
    b += (
        f'ldm r{p},{{r3,r4,r6,r7}};'
        'eor r5,r3,r4;eor r8,r6,r7;eor r9,r3,r6;eor r10,r4,r7;eor r11,r9,r10;'
        f'push {{r3-r11}};'
    )

# mul(o, a, b): o = a * b on 128-bit operands.
# Stack on entry (built by the code above): the 9-word sum vectors of the two
# operands at sp+0 and sp+36, the saved o pointer at sp+72.
# cl(9) forms the nine 32x32 carry-less products (two levels of Karatsuba),
# then the upper words are folded down with red and the shifts by 29 and 3.
# The 4-word result ends in r0, r1, r8, r9 and is stored to o.
fn(
    'mul',
    b
    + cl(9)
    + ''.join(f'eor r{8+i},r{i};' for i in range(4))
    + red(8)
    + red(4)
    + ('eor r1,r1,r4,lsl #29;eor r2,r2,r4,lsr #3;' 'eor r2,r2,r5,lsl #29;eor r3,r3,r5,lsr #3;')
    + red(0)
    + (
        'ldr r12,[sp,#72];add sp,#76;'  # o pointer; drop operand vectors and saved r0
        'stm r12,{r0,r1,r8,r9};pop {r4-r11,pc}'
    ),
)
# kma(o, a, b): o ^= a * b on 64-bit operands (two words each).
# Each operand and the xor of its two words go on the stack (a at sp+0, b at sp+12),
# o pointer at sp+24; cl(3) gives the three Karatsuba products, red(0) reduces
# into r0, r1, which are xored into o.
fn(
    'kma',
    ('push {r0,r4-r11,lr};' 'ldm r1,{r3,r4};eor r5,r3,r4;ldm r2,{r6,r7};eor r8,r6,r7;push {r3-r8};')
    + cl(3)
    + red(0)
    + ('ldr r12,[sp,#24];add sp,#28;' 'ldm r12,{r2,r3};eor r0,r2;eor r1,r3;stm r12,{r0,r1};pop {r4-r11,pc}'),
)
# pm2(o, T, x): o = sum of table entries selected by the 2-bit digits of the 4 words of x.
# r4-r7 accumulator, r3 current word of x, lr word counter, r11 entry address, r8-r11 entry words.
# Digit i of a word picks one of 4 16-byte entries in block 64*i; T advances 1024 bytes per word.
fn(
    'pm2',
    ('push {r4-r11,lr};mov r4,#0;mov r5,#0;mov r6,#0;mov r7,#0;mov lr,#4;' '1:ldr r3,[r2],#4;')
    + ''.join(
        f'ubfx r11,r3,#{2*i},#2;add r11,r1,r11,lsl #4;'
        + ''.join(f'ldr r{8+j},[r11,#{64*i+4*j}];' for j in range(4))
        + ''.join(f'eor r{4+j},r{8+j};' for j in range(4))
        for i in range(16)
    )
    + 'add r1,#1024;subs lr,#1;bne 1b;stm r0,{r4-r7};pop {r4-r11,pc}',
)
# x16(x, y): x ^= y over 16 words, four at a time.
fn(
    'x16',
    'push {r4-r9};'
    + ('ldm r0,{r2-r5};ldm r1!,{r6-r9};' 'eor r2,r6;eor r3,r7;eor r4,r8;eor r5,r9;stm r0!,{r2-r5};') * 4
    + 'pop {r4-r9};bx lr',
)
# g64(x, T): x = sum of the 64-bit rows T[i] for each set bit i of the 64-bit x, in constant time.
# Each bit becomes an all-ones or zero mask (sbfx) that ands the row; r0,r3 accumulate.
# r2 holds the current word of x, shifted by 4 per iteration; lr counts 16 iterations of
# 4 rows (8 words from r1). After 8 iterations r2 is reloaded with the high word from sp+4.
# The x pointer is kept at sp+0 and the result stored through it.
fn(
    'g64',
    ('push {r4-r11,lr};ldm r0,{r2,r3};push {r0,r3};mov r0,#0;mov r3,#0;mov lr,#16;' '1:ldm r1!,{r4-r11};')
    + ''.join(
        f'sbfx r12,r2,#{i},#1;and r{4+2*i},r12;and r{5+2*i},r12;eor r0,r{4+2*i};eor r3,r{5+2*i};' for i in range(4)
    )
    + (
        'lsr r2,#4;subs lr,#1;tst lr,#7;bne 1b;'
        'ldr r2,[sp,#4];cmp lr,#0;bne 1b;'
        'pop {r1,r2};stm r1,{r0,r3};pop {r4-r11,pc}'
    ),
)
# zap(p, n): zero n bytes at p, 8 bytes a store.
fn('zap', 'mov r2,#0;mov r3,#0;1:strd r2,r3,[r0],#8;subs r1,#8;bgt 1b;bx lr')


def tb(W):
    """Return code that builds the 4-bit lookup table T (r3) from 16 elements y (r1) of W words.

    Group grp (256 bytes at T + 256*grp) holds in slot s (16 bytes, word w at +4*w) the xor of
    the elements y[4*grp+q] for the set bits q of s. Slot 0 is not written.
    r4-r7 hold the four elements, r8-r11 their pair and triple sums.
    store(r, n) stores register r to slot n.
    """
    code = ''
    for grp in range(4):
        for word in range(W):
            store = lambda r, n: f'str r{r},[r3,#{256*grp+16*n+4*word}];'
            code += ''.join(f'ldr r{4+q},[r1,#{4*W*(4*grp+q)+4*word}];' for q in range(4)) + (
                'eor r8,r4,r5;eor r9,r4,r6;eor r10,r5,r6;eor r11,r8,r6;'
            )
            # registers holding slots 1..7: a, b, a^b, c, a^c, b^c, a^b^c
            regs = [4, 5, 8, 6, 9, 10, 11]
            # slots 1..7, slot 8 = d, then slots 9..15 = slots 1..7 xor d
            code += (
                ''.join(store(reg, slot + 1) for slot, reg in enumerate(regs))
                + store(7, 8)
                + ''.join(f'eor r{reg},r7;' for reg in regs)
                + ''.join(store(reg, slot + 9) for slot, reg in enumerate(regs))
            )
    return code


# tab(_, y, _, T): table of 3-word entries built from y.
fn('tab', 'push {r4-r11};' + tb(3) + 'pop {r4-r11};bx lr')  # tab(_,y,_,T)
# look(x, _, t, T): x[r] ^= T[0][b0] ^ T[1][b1] ^ T[2][b2] ^ T[3][b3] for 16 elements x[r] of 3 words,
# where b0..b3 are the bytes of the word t[r], each used directly as a byte offset into its
# 256-byte group. r10 holds t[r], r4-r6 the accumulated x[r], r11/r12 the entry addresses,
# r7, r8, r11 and r9, lr, r12 the loaded entry words.
b = 'push {r4-r11,lr};'
for r in range(16):
    b += f'ldr r10,[r2,#{4*r}];' + ''.join(f'ldr r{4+j},[r0,#{12*r+4*j}];' for j in range(3))
    for h in (0, 1):
        # half h: bytes 2h and 2h+1 of t[r] index groups 2h (at +512h) and 2h+1 (at +512h+256)
        A = 512 * h
        b += (
            f'uxtab r11,r3,r10,ror #{16*h};uxtab r12,r3,r10,ror #{16*h+8};'
            f'ldr r7,[r11,#{A}];ldr r8,[r11,#{A+4}];ldr r11,[r11,#{A+8}];'
            f'ldr r9,[r12,#{A+256}];ldr lr,[r12,#{A+260}];ldr r12,[r12,#{A+264}];'
            'eor r4,r7;eor r5,r8;eor r6,r11;eor r4,r9;eor r5,lr;eor r6,r12;'
        )
    b += ''.join(f'str r{4+j},[r0,#{12*r+4*j}];' for j in range(3))
fn('look', b + 'pop {r4-r11,pc}')  # look(x,_,t,T)
# b1(x, y, t, T): builds a one-word table from y, then for 16 words x[r] adds the four entries
# picked by the bytes of t[r]. Two words per step: r1, r12 hold t[r], t[r+1] and then x[r], x[r+1];
# r4-r7 and r8-r11 hold the entry addresses and then the entry words.
b = 'push {r4-r11,lr};' + tb(1)
for r in range(0, 16, 2):
    b += (
        f'ldr r1,[r2,#{4*r}];ldr r12,[r2,#{4*r+4}];'
        + ''.join(f'uxtab r{4+q},r3,r1,ror #{8*q};uxtab r{8+q},r3,r12,ror #{8*q};' for q in range(4))
        + ''.join(f'ldr r{4+q},[r{4+q},#{256*(q%4)}];' for q in range(8))
        + f'ldr r1,[r0,#{4*r}];ldr r12,[r0,#{4*r+4}];'
        + ''.join(f'eor r1,r{4+q};eor r12,r{8+q};' for q in range(4))
        + f'str r1,[r0,#{4*r}];str r12,[r0,#{4*r+4}];'
    )
fn('b1', b + 'pop {r4-r11,pc}')  # one word a plane: x += t y
# b1e(x, y, t, T): as b1, but each word x[r] takes two entries: bytes 0,1 of t[r] (groups 0,1)
# for the first 8 words, bytes 2,3 (groups 2,3) for the last 8. Four words per step:
# t words in r1, r12, lr, r11; entry addresses, then entry words, in r4-r11;
# the pairs are summed into r4, r6, r8, r10 and xored into x loaded to r5, r7, r9, r11.
b = 'push {r4-r11,lr};' + tb(1)
for r in range(0, 16, 4):
    h = r // 8 * 2
    X = ('r1', 'r12', 'lr', 'r11')
    b += (
        ''.join(f'ldr {X[q]},[r2,#{4*(r+q)}];' for q in range(4))
        + ''.join(f'uxtab r{4+2*q},r3,{X[q]},ror #{8*h};uxtab r{5+2*q},r3,{X[q]},ror #{8*h+8};' for q in range(4))
        + ''.join(f'ldr r{4+q},[r{4+q},#{256*(h+q%2)}];' for q in range(8))
        + ''.join(f'eor r{4+2*q},r{5+2*q};' for q in range(4))
        + 'ldm r0,{r5,r7,r9,r11};'
        + ''.join(f'eor r{5+2*q},r{4+2*q};' for q in range(4))
        + 'stm r0!,{r5,r7,r9,r11};'
    )
fn('b1e', b + 'pop {r4-r11,pc}')
# s{k}{W}{md}(x, y, count, T): lane-wise linear maps by masked integer products.
# Words hold lanes of 16 bits (k='v', mask 0x10001) or 8 bits (k='e', mask 0x01010101).
# For each bit i of a lane, (y >> i) & mask isolates that bit in every lane, and the product
# with coefficient T[i] (a halfword or byte) xors T[i] into every lane where the bit is set.
# W words are done per loop pass: y in r4.., x in r8..; lr holds the mask, r2 the word count
# (kept at sp+0 when W == 4, since r2 is then scratch). For W < 4, four coefficients at a time
# are loaded into r6, r7, r10, r11 and r12 is scratch.
# up: y ^= x and store y back. W == 1 uses single-register loads and stores.
for n, m, k in (
    (16, 0x10001, 'v'),
    (8, 0x1010101, 'e'),
):  # (x,y,n words,T); mode 0: x+=ty, y+=x; 1: y+=x, x+=ty; 2: x+=ty
    # halfword coefficients are interleaved: T[i] at 4*(i%8) + 2*(i//8)
    ld = (lambda x, i: f'ldrh {x},[r3,#{4*(i%8)+2*(i//8)}];') if k == 'v' else (lambda x, i: f'ldrb {x},[r3,#{i}];')
    for W in (4, 2, 1):
        for md in (0, 1, 2):
            up = ''.join(f'eor r{4+j},r{8+j};' for j in range(W)) + f'stmdb r1,{{r4-r{3+W}}};'
            b = (f'push {{r2,r4-r11,lr}};mov lr,#{m};' f'1:ldm r1!,{{r4-r{3+W}}};ldm r0,{{r8-r{7+W}}};') + up * (
                md == 1
            )
            if W == 4:
                for i in range(n):
                    b += ld('r12', i) + ''.join(
                        f'and r2,lr,r{4+j},lsr #{i};mul r2,r12;eor r{8+j},r2;' for j in range(4)
                    )
                b += up * (md == 0) + 'ldr r2,[sp];stm r0!,{r8-r11};subs r2,#4;str r2,[sp];bgt 1b;'
            else:
                for i in range(0, n, 4):
                    b += ''.join(ld(x, i + q) for q, x in enumerate(('r6', 'r7', 'r10', 'r11'))) + ''.join(
                        f'and r12,lr,r{4+j},lsr #{i+q};mul r12,{x};eor r{8+j},r12;'
                        for q, x in enumerate(('r6', 'r7', 'r10', 'r11'))
                        for j in range(W)
                    )
                b += up * (md == 0) + f'stm r0!,{{r8-r{7+W}}};subs r2,#{W};bgt 1b;'
            fn(
                f's{k}{W}{md}',
                b.replace(',lsr #0;', ';')
                .replace('ldm r1!,{r4-r4}', 'ldr r4,[r1],#4')
                .replace('ldm r0,{r8-r8}', 'ldr r8,[r0]')
                .replace('stmdb r1,{r4-r4}', 'str r4,[r1,#-4]')
                .replace('stm r0!,{r8-r8}', 'str r8,[r0],#4')
                + 'pop {r2,r4-r11,pc}',
            )

# mkT: builds an 8-word table for one GF(2^8) element (r0 = output, r1 = input value).
# r2 = r1 | (r1 >> 8) << 16 | r3 << 24, where r3 is derived from r1 by shifts and XORs.
# r3..r9 are then r2 doubled once more each time, byte by byte, in GF(2^8) mod 0x11B:
# the top bit of each byte is cleared, the rest shifted left, and the top bits times 27 (0x1B) XORed in.
# Stores r2..r9 to [r0].
fn(
    'mkT',
    'push {r4-r10};'
    'lsr r2,r1,#8;eor r3,r2,r2,lsl #5;lsr r12,r3,#8;eor r12,r12,r12,lsr #4;eor r3,r12;'
    'eor r3,r3,r12,lsl #1;eor r3,r3,r12,lsl #3;eor r3,r3,r12,lsl #4;eor r3,r1;'
    'orr r2,r1,r2,lsl #16;orr r2,r2,r3,lsl #24;'
    'mov r1,#27;mov r10,#0x01010101;'  # r1 = reduction byte, r10 = low bit of every byte
    + ''.join(
        f'and r12,r10,r{i},lsr #7;eor r{i+1},r{i},r12,lsl #7;'  # r12 = top bit of each byte; clear it
        f'mul r12,r1;eor r{i+1},r12,r{i+1},lsl #1;'  # shift left and fold the top bits back in
        for i in range(2, 9)
    )
    + 'stm r0,{r2-r9};pop {r4-r10};bx lr',
)
# n64(o, x, T): o (2 words, r0) ^= map of x (2 words, r1) through table T (r2); x is public, so it indexes directly.
# Each nibble selects a 2-word entry (stride 8 bytes). Table layout: 1024 bytes per word h of x,
# 256 bytes per byte i, the low-nibble table at +0 and the high-nibble table at +128.
# The accumulator is r1 (low word) and lr (high word); r3 and r12 hold the two words of x.
fn(
    'n64',
    'push {r4-r8,lr};ldm r1,{r3,r12};ldm r0,{r1,lr};'
    + ''.join(
        f'ubfx r4,{x},#{8*i},#4;ubfx r6,{x},#{8*i+4},#4;'
        f'add r4,r2,r4,lsl #3;add r6,r2,r6,lsl #3;'
        f'ldr r5,[r4,#{1024*h+256*i+4}];ldr r4,[r4,#{1024*h+256*i}];'
        f'ldr r7,[r6,#{1024*h+256*i+132}];ldr r6,[r6,#{1024*h+256*i+128}];'
        f'eor r1,r4;eor lr,r5;eor r1,r6;eor lr,r7;'
        for h, x in enumerate(('r3', 'r12'))
        for i in range(4)
    )
    + 'stm r0,{r1,lr};pop {r4-r8,pc}',
)  # o ^= map(x), x public
# pd2, pd4(o, T, x): o (r0, 8 words) = sum of 8-word table entries selected by the B-bit digits of x (4 words at r2).
# The 4 words of x are pushed and popped one per loop pass into lr. Entries are 32 bytes; each digit i has
# 2^B of them at offset (32*i) << B from r1, and r1 advances by (1024 << B) >> (B/2) per word of x.
# The loop ends when r1 equals the word stored at PE. r1 + (4096 << B) >> (B/2) is first stored in o[0].
# The sum is kept in r4-r11; r2, r3, r12 and r0 are scratch for the loaded entry words.
for B in (2, 4):  # (o 8 words, T, x): two maps at once
    fn(
        f'pd{B}',
        'push {r0,r4-r11,lr};ldm r2,{r4-r7};push {r4-r7};'
        + ''.join(f'mov r{i},#0;' for i in range(4, 12))
        + f'add r3,r1,#{4096<<B>>B//2};str r3,[r0];1:pop {{lr}};'
        + ''.join(
            f'ubfx r0,lr,#{B*i},#{B};add r0,r1,r0,lsl #5;'  # r0 = address of the entry for digit i
            + ''.join(
                ''.join(f'ldr {x},[r0,#{(32*i<<B)+4*(q+j)}];' for j, x in enumerate(g))
                + ''.join(f'eor r{4+q+j},{x};' for j, x in enumerate(g))
                # entry words 0-2, then 3, then 4-7; r0 is loaded last in the final group
                for q, g in ((0, ('r2', 'r3', 'r12')), (3, ('r2',)), (4, ('r2', 'r3', 'r12', 'r0')))
            )
            for i in range(32 // B)
        )
        + f'add r1,#{1024<<B>>B//2};ldr r0,=PE;ldr r0,[r0];cmp r0,r1;bne 1b;'
        f'pop {{r0}};stm r0,{{r4-r11}};pop {{r4-r11,pc}}',
    )
# KN: table of 32 kernel addresses, for k in 'ev', W in (4, 1, 2, 1), md in (0, 1, 2, 2);
# the entries for se22, sv22 and se12 are written as 0.
o += '.section .rodata.KN,"a"\n.align 2\n.global KN\nKN:\n' + ''.join(
    f'.word s{k}{W}{md}\n' for k in 'ev' for W in (4, 1, 2, 1) for md in (0, 1, 2, 2)
).replace('se22', '0').replace('sv22', '0').replace('se12', '0')


def e8(a, b):
    """Product of a and b in GF(2^8) modulo x^8 + x^4 + x^3 + x + 1 (283 = 0x11B)."""
    r = 0
    while b:
        r ^= a * (b & 1)
        b >>= 1
        a = a << 1 ^ 283 * (a >> 7)
    return r


# OE[n]: XOR of basis elements for the set bits of n. OE[1] = 1, and each new basis element OE[2^(i+1)]
# is the smallest t with t^2 + t = OE[2^i].
OE = [0, 1]
for i in range(7):
    t = next(t for t in range(256) if e8(t, t) ^ t == OE[1 << i])
    OE += [v ^ t for v in OE]
# sh0..sh13(x, y, n): x += t * y, with t = OE[c] and c = 2^(z/2+1) - 1, doubled when z is odd.
# The product is applied as a bit matrix on 8 bit planes: plane i of y is in r(2+i) (planes 12 bytes apart),
# and output plane r+q of x gets plane i of y when bit r+q of t * 2^i is set. Output planes go through
# r10, r11, r12, lr, four at a time. Each unit is 8 planes of 3 words (96 bytes): r0 and r1 step one word,
# and after 3 words skip 84 bytes to the next unit. The count on the stack drops by 4 per unit.
for z in range(14):  # x += om(c) y on planes, c = 2^m - 1 or twice that; (x, y, 8 units)
    t = OE[(2 << z // 2) - 1 << z % 2]
    b = 'push {r2,r4-r11,lr};1:' + ''.join(f'ldr r{2+q},[r1,#{12*q}];' for q in range(8))
    X = ('r10', 'r11', 'r12', 'lr')
    for r in (0, 4):
        b += (
            ''.join(f'ldr {X[q]},[r0,#{12*(r+q)}];' for q in range(4))
            + ''.join(f'eor {X[q]},r{2+i};' for q in range(4) for i in range(8) if e8(t, 1 << i) >> r + q & 1)
            + ''.join(f'str {X[q]},[r0,#{12*(r+q)}];' for q in range(4))
        )
    fn(
        f'sh{z}',
        b + 'ldr r2,[sp];add r0,#4;add r1,#4;sub r2,#1;'
        'lsls r3,r2,#30;ittt eq;addeq r0,#84;addeq r1,#84;subeq r2,#1;'  # end of a unit
        'str r2,[sp];cmp r2,#0;bge 1b;pop {r2,r4-r11,pc}',
    )
# SH: table of the 14 addresses sh0..sh13.
o += '.section .rodata.SH,"a"\n.align 2\n.global SH\nSH:\n' + ''.join(f'.word sh{z}\n' for z in range(14))
# BLAKE2b message schedule: nibble j of SG[r] is sigma_r[j].
SG = [
    0xFEDCBA9876543210,
    0x357B20C16DF984AE,
    0x491763EADF250C8B,
    0x8F04A562EBCD1397,
    0xD386CB1EFA427509,
    0x91EF57D438B0A6C2,
    0xB8293670A4DEF15C,
    0xA2684F05931CE7BD,
    0x5A417D2C803B9EF6,
    0x0DC3E9BF5167482A,
]
# b2r(v, m): the 12 BLAKE2b rounds on the state v (r0, 16 words of 64 bits) with message m (r1).
# lr walks a byte table (label 9) of 8 * sigma entries: the byte offsets of the message words, two per G.
# Eight G steps per round: four on columns, then four on diagonals; the loop runs until lr has read 192 bytes.
# Rotations are folded: by 32 by swapping the halves of d, by 24, 16 and 63 with shifts and pkhbt.
b = 'push {r4-r11,lr};adr lr,9f;1:'
for i in range(8):  # BLAKE2b rounds on v (r0), message (r1); a r2 r3, b r4 r5, c r6 r7, d r8 r9
    k = i // 4
    P = [8 * (4 * q + (i + q * k) % 4) for q in range(4)]  # byte offsets of a, b, c, d in v
    b += (
        f'ldrb r10,[lr],#1;'
        + ''.join(f'ldr r{2+j},[r0,#{P[j//2]+4*(j%2)}];' for j in range(8))
        + 'add r10,r1;ldr r11,[r10,#4];ldr r10,[r10];ldrb r12,[lr],#1;'  # r10:r11 = first message word
        'adds r2,r4;adcs r3,r5;adds r2,r10;adc r3,r11;'  # a += b + m
        'add r12,r1;ldr r10,[r12];ldr r11,[r12,#4];'  # r10:r11 = second message word
        'eor r8,r2;eor r9,r3;'  # d ^= a; d >>> 32 is r9:r8
        'adds r6,r9;adc r7,r8;'  # c += d
        'eor r4,r6;eor r5,r7;'  # b ^= c
        'adds r2,r10;adc r3,r11;'  # a += m
        'lsr r10,r4,#24;orr r10,r10,r5,lsl #8;lsr r11,r5,#24;orr r11,r11,r4,lsl #8;'  # r10:r11 = b >>> 24
        'adds r2,r10;adc r3,r11;'  # a += b
        'eor r9,r2;eor r8,r3;'  # d ^= a
        'lsr r12,r9,#16;pkhbt r4,r12,r8,lsl #16;lsr r12,r8,#16;pkhbt r5,r12,r9,lsl #16;'  # r4:r5 = d >>> 16
        'adds r6,r4;adcs r7,r5;'  # c += d
        'eor r10,r6;eor r11,r7;'  # b ^= c
        'lsl r8,r10,#1;orr r8,r8,r11,lsr #31;lsl r9,r11,#1;orr r9,r9,r10,lsr #31;'  # r8:r9 = b >>> 63
        # store a, then b from r8:r9, c, then d from r4:r5
        + ''.join(f'str r{x},[r0,#{P[j//2]+4*(j%2)}];' for j, x in enumerate((2, 3, 8, 9, 6, 7, 4, 5)))
    )
fn(
    'b2r',
    b
    + 'adr r2,9f+192;cmp lr,r2;bne 1b;pop {r4-r11,pc};.align 2;9:.byte '
    + ','.join(str(8 * (SG[r % 10] >> 4 * j & 15)) for r in range(12) for j in range(16)),
)
# tr: bit transpose across r4-r11 in three swap stages (distance 1, 2, 4 with masks 0x55.., 0x33.., 0x0f..):
# for each register pair a, a+s, the bits of r(4+a) at positions with bit s set are exchanged with the bits
# of r(4+a+s) at positions with bit s clear. r12 is scratch.
tr = ""
for s, m in ((1, 0x55555555), (2, 0x33333333), (4, 0x0F0F0F0F)):
    for a in range(8):
        if not a & s:
            tr += f'eor r12,r{4+a+s},r{4+a},lsr #{s};and r12,#{m};' f'eor r{4+a+s},r12;eor r{4+a},r{4+a},r12,lsl #{s};'
# trp, trq(out, in): convert between unit planes and 24 interleaved lanes. Each of 3 loop passes
# (count in lr) does two halves h: it loads 8 words from r1 at stride i (offset i/2 * h), transposes them
# with tr, and stores them to r0 at stride u (offset u/2 * h). Pointers then advance by 64 or 4 bytes.
for nm, i, u in (('trp', 24, 8), ('trq', 8, 24)):  # unit planes <-> 24 interleaved lanes
    b = 'push {r4-r11,lr};mov lr,#3;1:'
    for h in (0, 1):
        b += (
            ''.join(f'ldr r{4+q},[r1,#{i*q+i//2*h}];' for q in range(8))
            + tr
            + ''.join(f'str r{4+q},[r0,#{u*q+u//2*h}];' for q in range(8))
        )
    fn(nm, b + f'add r0,#{64 if u==8 else 4};add r1,#{64 if i==8 else 4};subs lr,#1;bne 1b;pop {{r4-r11,pc}}')
# xr(x, y, n): x ^= y over n words (r2), four words a pass.
fn(
    'xr',
    'push {r4-r10};1:ldm r0,{r3-r6};ldm r1!,{r7-r10};'
    'eor r3,r7;eor r4,r8;eor r5,r9;eor r6,r10;stm r0!,{r3-r6};'
    'subs r2,#4;bgt 1b;pop {r4-r10};bx lr',
)
# cp8(dst, src, n): copy n words (r2), eight words a pass.
fn('cp8', 'push {r4-r10};1:ldm r1!,{r3-r10};stm r0!,{r3-r10};subs r2,#8;bgt 1b;pop {r4-r10};bx lr')
# mat(o, t, TW4): o (16 words) = XOR of four 64-byte rows; nibble g of t (r1) selects the row in the g-th
# 1024-byte table at r2. Row pointers go to r3-r6; each of four passes XORs 4 words of each row in r7-r10.
fn(
    'mat',
    'push {r4-r11,lr};'
    + ''.join(
        f'ubfx r{3+g},r1,#{4*g},#4;add r{3+g},r2,r{3+g},lsl #6;' + (f'add r{3+g},#{1024*g};' if g else '')
        for g in range(4)
    )
    + (
        'ldm r3!,{r7-r10};'
        + ''.join(f'ldm r{g}!,{{r1,r2,r11,r12}};eor r7,r1;eor r8,r2;eor r9,r11;eor r10,r12;' for g in (4, 5, 6))
        + 'stm r0!,{r7-r10};'
    )
    * 4
    + 'pop {r4-r11,pc}',
)  # mat(o,t,TW4)
open(sys.argv[1], 'w').write(o)
