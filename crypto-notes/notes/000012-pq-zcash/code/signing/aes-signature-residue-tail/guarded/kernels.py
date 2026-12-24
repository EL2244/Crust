# Writes BLAKE3 compression, field products and transforms for the Cortex-M4 to build/kernels.s. Run as
# `python3 kernels.py` from this folder. It reads the twiddle table TW from tables.h.
#
# Each kernel is built as a single string of instructions separated by ';', which fn() emits as a global Thumb
# function in a dedicated section. Python loops unroll the rounds; tables read at generation time are folded
# into fixed instruction sequences. Carry-less products by masked integer products follow T. Pornin's
# constant-time GHASH in BearSSL.
import re

# SZ: byte stride of the transform's smallest butterfly span.
# KT: first twiddle index built from the a<u> steps instead of its own butterfly loop.
# o: text of the assembly file.
SZ = 64
KT = 16
o = '.syntax unified\n.thumb\n.text\n'


def fn(n, b):
    """Append function n with body b to o, in section .text.n, aligned and typed as a Thumb function.

    Each ';' in b becomes a newline.
    """
    global o
    o += '.section .text.%s,"ax"\n.align 2\n' % n + (
        '.global %s\n.type %s,%%function\n.thumb_func\n%s:\n%s\n.size %s,.-%s\n'
    ) % (n, n, n, b.replace(';', '\n'), n, n)


# cmp(cv=r0, block=r1, out=r2, r3, counter low on the stack): one BLAKE3 compression, 7 rounds.
# r3 holds the block length in bits 0-7 and the flags in bits 8-14. Bit 15 asks for the full 64-byte output.
# The high word of the counter is 0.
# Stack after the prologue: m[16] at 0, row c (v8..v11) at 64, saved r0..r3 (cv, m, out, r3) at 80,
# counter low at 132.
# State: row a (v0..v3) in r0-r3, row b (v4..v7) in r4-r7, row c on the stack, loaded through r12,
# row d (v12..v15) in r8-r11.
b = (
    'push {r0-r11,lr};sub sp,#80;'
    'ldm r1!,{r4-r11};mov r12,sp;stm r12!,{r4-r11};ldm r1,{r4-r11};stm r12!,{r4-r11};'  # copy the block to m
    'ldr r8,[sp,#132];mov r9,#0;uxtb r10,r3;ubfx r11,r3,#8,#7;'  # row d: counter, 0, length, flags
    'ldm r0,{r0-r7};'  # rows a and b from cv
)
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]
# BLAKE3 message permutation; s is the current order of message words
P = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
s = list(range(16))
# Rotations are folded: b is kept without its final ror 7 and d without its final ror 8, and each pending
# rotation is applied as a shifted operand at the next use. In the first column step of round 0, b and d
# have no pending rotation, and c comes from the IV constants instead of the stack.
for r in range(7):
    for g in range(8):
        # G number g: columns for g < 4 (k = 0), diagonals for g >= 4 (k = 1)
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
            f'eor {d},{a},{d}{r8};add r12,r12,{d},ror #16;eor {bb},r12,{bb}{r7};'
            f'add {a},{a},{bb},ror #12;add {a},{a},lr;eor {d},{a},{d},ror #16;'
            f'add r12,r12,{d},ror #8;eor {bb},r12,{bb},ror #12;str r12,[sp,#{c}];'
        )
    s = [s[p] for p in P]
# v4..v7 ^ v12..v15 with both pending rotations: (b ^ (d ror 1)) ror 7
for i in range(4):
    b += f'eor r{4+i},r{4+i},r{8+i},ror #1;ror r{4+i},r{4+i},#7;'
b += (
    'ldr r12,[sp,#64];ldr lr,[sp,#68];eor r0,r12;eor r1,lr;'  # v0..v3 ^= v8..v11
    'ldr r12,[sp,#72];ldr lr,[sp,#76];eor r2,r12;eor r3,lr;'
    'ldr r12,[sp,#88];ldr lr,[sp,#92];stm r12!,{r0-r7};'  # first 32 bytes to out
    'tst lr,#0x8000;beq 1f;'  # bit 15 of r3 clear: done
    'ldr r0,[sp,#80];ldm r0,{r0-r7};'  # reload cv
)
# second half: cv[4..7] ^ v12..v15
for i in range(4):
    b += f'eor r{4+i},r{4+i},r{8+i},ror #8;'
b += (
    'add lr,sp,#64;ldm lr,{r8-r11};eor r0,r8;eor r1,r9;eor r2,r10;eor r3,r11;'  # cv[0..3] ^ v8..v11
    'stm r12,{r0-r7};'
    '1:add sp,#96;pop {r4-r11,pc}'
)
fn('cmp', b)

# bf1(acc=r0, src=r1, idx=r2, table=r3): r0[0..15] ^= a bit-matrix product of the 16 words at r1.
# First loop: for each group g of 4 source words x0..x3, write a 16-word table at r3+64*g whose entry j
# is the XOR of the x_k with bit k set in j. Entry 0 is not written. R lists the registers of entries 1-7.
# Second loop: for each word of r0, take the matching word of r2 shifted right by 2; its byte g is the
# byte offset into table g, and the four selected entries are XORed into the word.
st = lambda r, n: f'str r{r},[r3,#{4*n}];'
R = [4, 5, 8, 6, 9, 10, 11]
b = (
    'push {r4-r11,lr};add lr,r1,#64;1:'
    + ''.join(f'ldr r{4+q},[r1,#{4*q}];' for q in range(4))
    + 'eor r8,r4,r5;eor r9,r4,r6;eor r10,r5,r6;eor r11,r8,r6;'
)
b += (
    ''.join(st(r, n + 1) for n, r in enumerate(R))  # entries 1..7
    + st(7, 8)  # entry 8 = x3
    + ''.join(f'eor r{r},r7;' for r in R)
    + ''.join(st(r, n + 9) for n, r in enumerate(R))  # entries 9..15
    + 'add r1,#16;add r3,#64;cmp r1,lr;bne 1b;sub r3,#256;add r1,r0,#64;2:'
)
for r in range(4):
    b += (
        f'ldr r10,[r2,#{4*r}];lsr r10,#2;'
        'uxtab r11,r3,r10;uxtab r12,r3,r10,ror #8;uxtab r5,r3,r10,ror #16;uxtab r6,r3,r10,ror #24;'
        f'ldr r4,[r0,#{4*r}];ldr r7,[r11];ldr r8,[r12,#64];ldr r9,[r5,#128];ldr lr,[r6,#192];'
        'eor r4,r7;eor r4,r8;eor r4,r9;eor r4,lr;'
        f'str r4,[r0,#{4*r}];'
    )
fn('bf1', b + 'add r0,#16;add r2,#16;cmp r0,r1;bne 2b;pop {r4-r11,pc}')

# Masked XOR of r8-r11 into r4-r7, with the mask in r12 (all ones or zero). The argument is unused.
an = lambda i: ''.join(f'and r{8+j},r12;eor r{4+j},r{8+j};' for j in range(4))
# gath(acc=r0, vecs=r1, bits=r2, count=r3): acc ^= the 4-word vectors at r1 whose bit in r2 is set,
# in constant time. count is a multiple of 4; four vectors are handled per turn.
fn(
    'gath',
    'push {r4-r11};ldm r0,{r4-r7};1:'
    + ''.join(f'ldm r1!,{{r8-r11}};sbfx r12,r2,#{i},#1;' + an(i) for i in range(4))
    + 'lsr r2,#4;subs r3,#4;bne 1b;stm r0,{r4-r7};pop {r4-r11};bx lr',
)
# macc(vecs=r0, value=r1, bits=r2, count=r3): XOR the 4-word value at r1 into each 4-word vector at r0
# whose bit in r2 is set, in constant time. count is a multiple of 4. r1 is reused as a temporary.
fn(
    'macc',
    'push {r4-r11};ldm r1,{r4-r7};1:'
    + ''.join(
        f'ldm r0,{{r8-r11}};sbfx r12,r2,#{i},#1;'
        + ''.join(f'and r1,r12,r{4+j};eor r{8+j},r1;' for j in range(4))
        + 'stm r0!,{r8-r11};'
        for i in range(4)
    )
    + 'lsr r2,#4;subs r3,#4;bne 1b;pop {r4-r11};bx lr',
)
# cpy(dst=r0, src=r1, n=r2): copy n blocks of 64 bytes.
fn(
    'cpy',
    'push {r4-r11};cbz r2,2f;1:' + 'ldm r1!,{r4-r11};stm r0!,{r4-r11};' * 2 + 'subs r2,#1;bne 1b;2:pop {r4-r11};bx lr',
)

# mul(out=r0, x=r1, y=r2): carry-less product of two 4-word operands by two-level Karatsuba.
# Each operand w0..w3 is expanded to the 9 words w0, w1, w0^w1, w2, w3, w2^w3, w0^w2, w1^w3, w0^w1^w2^w3
# and pushed: y's words at sp+0..32, x's at sp+36..68, saved r0 at sp+72.
b = 'push {r0,r4-r11,lr};'
for p in (1, 2):
    b += (
        f'ldm r{p},{{r3,r4,r6,r7}};'
        'eor r5,r3,r4;eor r8,r6,r7;eor r9,r3,r6;eor r10,r4,r7;eor r11,r9,r10;'
        f'push {{r3-r11}};'
    )
# mlp: each turn forms the 32x32 carry-less products of pairs 6..8 at the current sp and stores the
# 64-bit result over the pair (low word at 4*i, high word at 36+4*i). Then sp drops by 12 so the next
# turn reaches pairs 3..5, then 0..2. Z and C count the turns: cmp r0,r0 gives three. muk enters here too.
b += 'cmp r0,r0;mlp:1:'  # three turns, counted in the flags
for i in range(6, 9):
    # split each operand word into four parts, part q holding bits q mod 4 (r0-r3 from y, r4-r7 from x)
    b += f'ldr r3,[sp,#{4*i}];ldr r7,[sp,#{36+4*i}];' + ''.join(
        f'and r{q},r3,#{0x11111111<<q};and r{4+q},r7,#{0x11111111<<q};' for q in range(4)
    )
    # For each output class z, the products y_q * x_(z-q) are formed by integer multiplies: within a group
    # with umull then umlal, and groups are XORed together. Only bits z mod 4 are kept and ORed into r12:lr.
    for z, gs in enumerate(([(0, 1), (2,), (3,)], [(0, 2), (1, 3)], [(0, 3), (1,), (2,)], [(0,), (1,), (2,), (3,)])):
        for n, gq in enumerate(gs):
            for u, q in enumerate(gq):
                b += f'{"umlal" if u else "umull"} {"r10,r11" if n else "r8,r9"},r{q},r{4+(z-q)%4};'
            if n:
                b += 'eor r8,r10;eor r9,r11;'
        m = 0x11111111 << z
        b += f'and r8,#{m};and r9,#{m};orr r12,r8;orr lr,r9;' if z else f'and r12,r8,#{m};and lr,r9,#{m};'
    b += f'str r12,[sp,#{4*i}];str lr,[sp,#{36+4*i}];'
b += (
    'sub sp,#12;bcc 2f;'  # C clear: last turn done
    'mov r12,sp;ite ne;cmnne r12,#1;cmpeq r12,#0;'  # Z set: leave C set and clear Z; else clear C
    'b 1b;2:add sp,#36;'
)
# rd(q): reduce the 128-bit value in r{q}..r{q+3} to the 64 bits in r{q},r{q+1} modulo x^64+x^4+x^3+x+1,
# folding word q+3 and then word q+2 down by two words.
rd = lambda q: ''.join(
    f'eor r{q+i-2},r{q+i};'
    + ''.join(f'eor r{q+i-2},r{q+i-2},r{q+i},lsl #{k};eor r{q+i-1},r{q+i-1},r{q+i},lsr #{32-k};' for k in (1, 3, 4))
    for i in (3, 2)
)
# Combine each triple of 32x32 products (slots 3t, 3t+1, 3t+2) into a 128-bit product in r{4t}..r{4t+3}:
# t = 0 gives x_lo*y_lo in r0-r3, t = 1 x_hi*y_hi in r4-r7, t = 2 the middle product in r8-r11.
# Before t = 2, the high product is reduced to r4,r5 and copied to r8,r9; if bit 0 of the saved r0 is set
# (a call through muk), the code branches to 3.
for t in range(3):
    q = 4 * t
    s_ = 12 * t
    b += (rd(4) + 'ldr r12,[sp,#72];mov r8,r4;mov r9,r5;tst r12,#1;bne 3f;') * (t > 1) + (
        f'ldr r{q},[sp,#{s_}];ldr r{q+1},[sp,#{36+s_}];ldr r{q+2},[sp,#{s_+4}];ldr r{q+3},[sp,#{40+s_}];'
        f'ldr r12,[sp,#{s_+8}];ldr lr,[sp,#{44+s_}];'
        f'eor r{q+1},r{q+2};eor r{q+2},r{q+1},r{q+3};eor r{q+2},lr;eor r{q+1},r{q};eor r{q+1},r12;'
    )

# mul, continued: combine the partial products, reduce, and store the four result words r0, r1, r8, r9 at the
# output pointer saved at sp+72, with bit 0 cleared. Label 3 is where the path that skips the upper terms joins.
# muk(r0 out, r1 four-word operand, r2 two-word operand) is a second entry into the same loop. It sets bit 0 of the
# output pointer (r0+1), which makes the code above branch to 3. It builds the operand slots with its own pushes.
# It starts the loop with cmp r0,#0, which clears Z and sets C, so the loop runs two turns instead of three.
fn(
    'mul',
    b
    + ''.join(f'eor r{8+i},r{i};' for i in range(4))
    + rd(8)
    + 'eor r1,r1,r4,lsl #29;eor r2,r2,r4,lsr #3;eor r2,r2,r5,lsl #29;eor r3,r3,r5,lsr #3;3:'
    + rd(0)
    + (
        'ldr r12,[sp,#72];add sp,#76;bic r12,#1;stm r12,{r0,r1,r8,r9};pop {r4-r11,pc};'
        '.global muk;.type muk,%function;.thumb_func;'
        'muk:add r0,#1;push {r0,r4-r11,lr};'
        'ldm r1,{r3,r4,r6,r7};eor r5,r3,r4;eor r8,r6,r7;push {r3-r11};'
        'ldm r2,{r3,r4};eor r5,r3,r4;mov r6,r3;mov r7,r4;mov r8,r5;push {r0-r11};'
        'cmp r0,#0;b mlp'
    ),
)
# ck(r0 out, r1 table of 64 entries of 8 bytes, r2 pointer to four mask words w0..w3): constant-time selection.
# out[0..1] is the XOR of the entries whose bit is set in w0 (entries 0..31) or w1 (entries 32..63), and
# out[2..3] the same with w2 and w3. Each outer turn (label 2) loads the next mask word into r2 and the word two
# further into r3, and steps the pointer kept at sp+4. Each inner turn (label 1) takes four entries, turns bit i of
# r2 and r3 into all-ones or zero masks with sbfx, and accumulates into r4,r5 and r6,r7. r0 holds the table's end.
fn(
    'ck',
    'push {r0,r2,r4-r11,lr};mov r4,#0;mov r5,#0;mov r6,#0;mov r7,#0;add r0,r1,#512;'
    '2:ldr r12,[sp,#4];ldr r3,[r12,#8];ldr r2,[r12],#4;str r12,[sp,#4];1:'
    + ''.join(
        f'ldrd r8,r9,[r1],#8;sbfx r12,r2,#{i},#1;sbfx lr,r3,#{i},#1;'
        f'and r10,r8,r12;and r11,r9,r12;and r8,lr;and r9,lr;eor r4,r10;eor r5,r11;eor r6,r8;eor r7,r9;'
        for i in range(4)
    )
    # the inner loop ends at each 256-byte boundary, the outer loop at the table's end
    + 'lsr r2,#4;lsr r3,#4;sub r12,r0,r1;tst r12,#255;bne 1b;cmp r1,r0;bne 2b;'
    'pop {r0,r2};stm r0,{r4-r7};pop {r4-r11,pc}',
)
# x16(r0 x, r1 y): x ^= y on 64 bytes, 16 bytes at a time through r2-r5 and r6-r9.
fn(
    'x16',
    'push {r4-r9};'
    + 'ldm r0,{r2-r5};ldm r1!,{r6-r9};eor r2,r6;eor r3,r7;eor r4,r8;eor r5,r9;stm r0!,{r2-r5};' * 4
    + 'pop {r4-r9};bx lr',
)
import re

# Rows of the table TW[29][16] in tables.h, as lists of integers.
TW = [
    [int(x, 16) for x in r.split(',')]
    for r in re.findall(r'\{(0x[^{}]*)\}', open('tables.h').read().split('TW[29][16]=')[1])
]


def mat(x):
    """Bit matrix of the twiddle for index x, as used by the emitted XOR code.

    The eight words are the XOR of the first eight words of TW[q] for each set bit q of x. Row r of the result
    lists the slices s (0..7) for which bit 8*(s//4)+4+s%4 of word r is set: output slice r gets Y[s] XORed in.
    """
    rows = [0] * 8
    for bit in range(8):
        if x >> bit & 1:
            rows = [acc ^ row for acc, row in zip(rows, TW[bit])]
    return [[src for src in range(8) if word >> (8 * (src // 4) + 4 + src % 4) & 1] for word in rows]


# Y: the eight 32-bit slices of the operand y, in r2..r9. X: scratch registers for slices of x.
# E: loop tail that steps r0 by one 32-byte block and counts r1 down.
Y = ['r%d' % i for i in range(2, 10)]
X = ['r10', 'r11', 'r12', 'lr']
E = 'add r0,#32;subs r1,#1;bne 1b;'


def loop(x, off, up):
    """Emit a loop over r1 blocks at r0: x ^= M y, with M = mat(x), x at r0 and y at r0+off (eight words each).

    y is loaded into Y. x is processed four slices at a time in X, or two at a time when up is true, in which
    case y is also replaced by the new x XOR y (kept in X[2], X[3]), as in a butterfly.
    """
    rows = mat(x)
    code = '1:' + ''.join(f'ldr {Y[q]},[r0,#{off+4*q}];' for q in range(8))
    step = 2 if up else 4
    for row0 in range(0, 8, step):
        code += ''.join(f'ldr {X[q]},[r0,#{4*(row0+q)}];' for q in range(step))
        for q in range(step):
            code += ''.join(f'eor {X[q]},{Y[z]};' for z in rows[row0 + q]) + (
                f'eor {X[2+q]},{X[q]},{Y[row0+q]};' if up else ''
            )
        code += ''.join(
            f'str {X[q]},[r0,#{4*(row0+q)}];' + (f'str {X[2+q]},[r0,#{off+4*(row0+q)}];' if up else '')
            for q in range(step)
        )
    return code + E


# Section fk: the additive FFT over bit-sliced blocks of 32 bytes (eight slices of one word).
b = ''
for u in range(1, 8):  # x ^= be_u y on [r0, r12), y from r1
    # a{u}: multiply each y block by the matrix of twiddle 1<<u and XOR it into x, two slices at a time
    M = mat(1 << u)
    b += f'a{u}:ldm r1!,{{r2-r9}};'
    for r in range(0, 8, 2):
        b += (
            f'ldr r10,[r0];ldr r11,[r0,#4];'
            + ''.join(f'eor r10,{Y[z]};' for z in M[r])
            + ''.join(f'eor r11,{Y[z]};' for z in M[r + 1])
            + 'stm r0!,{r10,r11};'
        )
    b += f'cmp r0,r12;bne a{u};bx lr;'
# k{x} for x >= KT: the twiddle is linear in x, so add the part for the top bit u of x to the first half with
# a{u} (end r12 = r1), then jump to the butterfly k{x^(1<<u)} for the remaining bits.
for x in range(KT, 64, 2):
    u = x.bit_length() - 1
    b += f'k{x}:push {{r0,r1,lr}};mov r12,r1;bl a{u};pop {{r0,r1,lr}};b k{x^1<<u};'
# ax(r0 x, r1 y, r2 end of x, r3 u): calls a{u} through a table of Thumb addresses; entry 0 is unused.
b += (
    '.global ax;.type ax,%function;.thumb_func;'
    'ax:push {r4-r11,lr};mov r12,r2;adr r2,9f;ldr r2,[r2,r3,lsl #2];blx r2;pop {r4-r11,pc};'
    '.align 2;9:.word 0;'
) + ''.join(f'.word a{u}+1;' for u in range(1, 8))
for x in range(0, KT, 2):  # butterflies on [r0, r1) and the same length from r1; twiddle om(x)
    # For each block: x += M y in r10, r11, then y = new x + y, written back through r1 (post-increment).
    # x is left unstored for x = 0, where M is empty. The end of the first half is kept in the caller's slot
    # at sp+4. On return r0 is the end of the second half, the start of the next pair.
    M = mat(x)
    b += f'k{x}:str r1,[sp,#4];1:ldm r1,{{r2-r9}};'
    for r in range(0, 8, 2):
        b += (
            f'ldr r10,[r0,#{4*r}];ldr r11,[r0,#{4*r+4}];'
            + ''.join(f'eor r10,{Y[z]};' for z in M[r])
            + ''.join(f'eor r11,{Y[z]};' for z in M[r + 1])
            + f'eor r12,r10,{Y[r]};'
            + (f'str r10,[r0,#{4*r}];str r11,[r0,#{4*r+4}];' if x else '')
            + f'str r12,[r1],#4;eor r12,r11,{Y[r+1]};str r12,[r1],#4;'
        )
    b += 'ldr r12,[sp,#4];add r0,#32;cmp r0,r12;bne 1b;mov r0,r1;bx lr;'
# fft(r0 buffer) and fft2(r0 buffer): layers i from 3 (fft) or 4 (fft2) down to 0. Layer i makes 16>>i calls,
# each a butterfly on two halves of SZ<<i bytes with twiddle index 2j+(t>>i); the buffer start is reloaded from sp.
for nm, t in (('fft', 0), ('fft2', 32)):
    b += f'.global {nm};.type {nm},%function;.thumb_func;{nm}:push {{r0,r1,r4-r11,lr}};'
    for i in range(4 if t else 3, -1, -1):
        b += 'ldr r0,[sp];' + ''.join(f'add r1,r0,#{SZ<<i};bl k{2*j+(t>>i)};' for j in range(16 >> i))
    b += 'pop {r0,r1,r4-r11,pc};'
# kx(r0 first half, r1 second half and end of the first, r2 even twiddle index x): calls k{x} through a table of
# Thumb addresses, indexed by r2*2 bytes.
b += (
    '.global kx;.type kx,%function;.thumb_func;'
    'kx:push {r0,r1,r4-r11,lr};adr r3,9f;ldr r2,[r3,r2,lsl #1];blx r2;pop {r0,r1,r4-r11,pc};'
    '.align 2;9:'
) + ''.join(f'.word k{x}+1;' for x in range(0, 64, 2))
fn('fk', b)
open('build/kernels.s', 'w').write(o)
