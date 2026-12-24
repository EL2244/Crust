"""Writes kernels.s, the Thumb-2 assembly kernels that prover.c calls on the Cortex-M4.

Run as `python3 kernels.py` from this folder, with no arguments. It takes fn from the device kit's blake3_asm
(../../../shared/device-kit) and writes kernels.s here. fn(name, body) gives the text of one function. The bodies
below are runs of instructions separated by ';'. Arguments arrive in r0-r3.

Carry-less products by masked integer products follow T. Pornin's constant-time GHASH in BearSSL. A 32-bit operand
is split into four words, each keeping the bits at positions congruent to 0, 1, 2 or 3 mod 4. The cross products
are computed as integer products (umull, umlal). Each product keeps only the bits in its lane. Wider products are
built by Karatsuba from these 32 x 32 products.

K is GF(2)[x]/(x^64+x^4+x^3+x+1), two words. F is K[y]/(y^2+y+x^61), four words: the coefficient of 1, then the
coefficient of y. The remaining kernels work on 16 planes of words. They copy, add or mask them, or apply a matrix
through tables that hold the sums of each group of four inputs.
"""

import sys, itertools

sys.path.insert(0, '../../../shared/device-kit')
from blake3_asm import fn


def cl(n):
    """Emits n carry-less products of 32-bit words, computed in place on the stack.

    The operands of product i are at sp+4i and sp+4n+4i. They are replaced by the low and the high word of the
    64-bit product. The code uses r0-r12 and lr.
    """
    code = ''
    for word in range(n):
        # r0-r3 get the lanes 0..3 of the first operand (loaded in r3), and r4-r7 the lanes of the second (r7).
        # Lane 3 is masked last, so r3 and r7 are read before they are overwritten.
        code += f'ldr r3,[sp,#{4*word}];ldr r7,[sp,#{4*n+4*word}];' + ''.join(
            f'and r{lane},r3,#{0x11111111<<lane};and r{4+lane},r7,#{0x11111111<<lane};' for lane in range(4)
        )
        # Output lane z is the sum over q of lane q of the first operand times lane (z-q)%4 of the second.
        # The products are split into the groups listed here. Within a group they are summed as integers into
        # r8:r9 (the first group) or r10:r11 (the later groups). The group sums are then combined by XOR into
        # r8:r9, which keeps carries out of the bits that are kept.
        for out_lane, groups in enumerate(
            ([(0, 1), (2,), (3,)], [(0, 2), (1, 3)], [(0, 3), (1,), (2,)], [(0,), (1,), (2,), (3,)])
        ):
            for group_no, group in enumerate(groups):
                for pos, in_lane in enumerate(group):
                    code += (
                        f'{"umlal" if pos else "umull"} '
                        f'{"r10,r11" if group_no else "r8,r9"},r{in_lane},r{4+(out_lane-in_lane)%4};'
                    )
                if group_no:
                    code += 'eor r8,r10;eor r9,r11;'
            # Keep the bits of lane z of the 64-bit sum. r12 collects the low word and lr the high word.
            mask = 0x11111111 << out_lane
            code += (
                f'and r8,#{mask};and r9,#{mask};orr r12,r8;orr lr,r9;'
                if out_lane
                else f'and r12,r8,#{mask};and lr,r9,#{mask};'
            )
        code += f'str r12,[sp,#{4*word}];str lr,[sp,#{4*n+4*word}];'
    return code


def join(n):
    """Emits the Karatsuba step in threes, after cl(n), which leaves low words at sp+4i and high words at sp+4n+4i.

    For each t < n//3, the products 3t, 3t+1 and 3t+2 are taken to be L = x0*y0, H = x1*y1 and
    M = (x0+x1)*(y0+y1), for 64-bit x = x0 + x1*2^32 and y = y0 + y1*2^32. The 128-bit product
    L + (M+L+H)*2^32 + H*2^64 is left in r{4t}..r{4t+3}. r12 and lr are used as scratch.
    """
    code = ''
    for triple in range(n // 3):
        base = 4 * triple
        off = 12 * triple
        half = 4 * n
        code += (
            f'ldr r{base},[sp,#{off}];ldr r{base+1},[sp,#{half+off}];'  # L
            f'ldr r{base+2},[sp,#{off+4}];ldr r{base+3},[sp,#{half+4+off}];'  # H
            f'ldr r12,[sp,#{off+8}];ldr lr,[sp,#{half+8+off}];'  # M
            f'eor r{base+1},r{base+2};eor r{base+2},r{base+1},r{base+3};eor r{base+2},lr;'
            f'eor r{base+1},r{base};eor r{base+1},r12;'
        )
    return code


# red(q): reduces the 128-bit polynomial in r{q}..r{q+3} to an element of K in r{q},r{q+1}, modulo
# x^64+x^4+x^3+x+1. Each top word, r{q+3} then r{q+2}, is added into the two words below it, 64 bits down,
# shifted left by 0, 1, 3 and 4.
red = lambda q: ''.join(
    f'eor r{top-2},r{top};'
    + ''.join(
        f'eor r{top-2},r{top-2},r{top},lsl #{shift};' f'eor r{top-1},r{top-1},r{top},lsr #{32-shift};'
        for shift in (1, 3, 4)
    )
    for top in (q + 3, q + 2)
)

# mul(o,a,b): a*b in F.  kma(o,a,b): o += a*b in K
# mul: for each operand, with words x0..x3, nine words are pushed: x0, x1, x0^x1, x2, x3, x2^x3, x0^x2, x1^x3 and
# x0^x1^x2^x3. a is pushed first, so b's nine words are at sp and a's at sp+36. The saved o is at sp+72.
# cl(9) and join(9) then give L = alo*blo in r0-r3, H = ahi*bhi in r4-r7 and M = (alo+ahi)(blo+bhi) in r8-r11.
# With y^2 = y + x^61, the coefficient of y is M + L and the coefficient of 1 is L + x^61 H.
b = 'push {r0,r4-r11,lr};' + ''.join(
    f'ldm r{p},{{r3,r4,r6,r7}};eor r5,r3,r4;eor r8,r6,r7;eor r9,r3,r6;eor r10,r4,r7;eor r11,r9,r10;' f'push {{r3-r11}};'
    for p in (1, 2)
)
o = fn(
    'mul',
    b + cl(9) + join(9) + ''.join(f'eor r{8+i},r{i};' for i in range(4)) + red(8) + red(4)  # r8-r11 = M + L
    # L += x^61 H, for the reduced H in r4,r5: a shift by 29 bits, starting from word 1
    + 'eor r1,r1,r4,lsl #29;eor r2,r2,r4,lsr #3;eor r2,r2,r5,lsl #29;eor r3,r3,r5,lsr #3;'
    + red(0)
    + 'ldr r12,[sp,#72];add sp,#76;stm r12,{r0,r1,r8,r9};pop {r4-r11,pc}',
)
# kma: the stack holds a0, a1, a0^a1, b0, b1, b0^b1, then the saved o at sp+24.
o += fn(
    'kma',
    'push {r0,r4-r11,lr};ldm r1,{r3,r4};eor r5,r3,r4;ldm r2,{r6,r7};eor r8,r6,r7;push {r3-r8};'
    + cl(3)
    + join(3)
    + red(0)
    + 'ldr r12,[sp,#24];add sp,#28;ldm r12,{r2,r3};eor r0,r2;eor r1,r3;stm r12,{r0,r1};pop {r4-r11,pc}',
)
# fbf(lo,hi,t): lo += t*hi for lo, hi in F and t in K
# Stack: the words h0, h1, h0^h1, h2, h3, h2^h3 of hi at sp, then t0, t1, t0^t1 twice at sp+24, then the saved lo
# at sp+48. cl(6) and join(6) give t times each half of hi, in r0-r3 and r4-r7. These are reduced into r0,r1 and
# r4,r5 and added to lo.
b = (
    'push {r0,r4-r11,lr};ldm r2,{r3,r4};eor r5,r3,r4;push {r3-r5};push {r3-r5};'
    'ldm r1,{r3,r4,r6,r7};eor r5,r3,r4;eor r8,r6,r7;push {r3-r8};'
)
o += fn(
    'fbf',
    b
    + cl(6)
    + join(6)
    + red(0)
    + red(4)
    + 'ldr r12,[sp,#48];add sp,#52;ldm r12,{r8-r11};eor r0,r8;eor r1,r9;eor r4,r10;eor r5,r11;'
    'stm r12,{r0,r1,r4,r5};pop {r4-r11,pc}',
)
# cp8(d,s,n), xor8(d,s,n), zero8(d,n): n blocks of eight words
o += fn('cp8', 'push {r4-r10};1:ldm r1!,{r3-r10};stm r0!,{r3-r10};subs r2,#1;bne 1b;pop {r4-r10};bx lr')
# xor8 handles each block as two halves of four words.
o += fn(
    'xor8',
    'push {r4-r10};1:'
    + 'ldm r0,{r3-r6};ldm r1!,{r7-r10};eor r3,r7;eor r4,r8;eor r5,r9;eor r6,r10;stm r0!,{r3-r6};' * 2
    + 'subs r2,#1;bne 1b;pop {r4-r10};bx lr',
)
o += fn(
    'zero8',
    'push {r4,r5};mov r2,#0;mov r3,#0;mov r4,#0;mov r5,#0;'
    '1:stm r0!,{r2-r5};stm r0!,{r2-r5};subs r1,#1;bne 1b;pop {r4,r5};bx lr',
)
# cl160(acc,a,b,stride): acc (10 words) += a*b for binary polynomials of five words; b's words lie stride bytes apart.
# Five products a_i b_i and ten (a_i+a_j)(b_i+b_j).
# Stack: 120 bytes of scratch, then the saved acc at sp+120. put(off) writes the five words in r4-r8 at sp+off and
# the ten sums of pairs, in the order of pairs, at sp+off+20; a goes at sp and b at sp+60. After cl(15), product k
# has its low word at sp+4k and its high word at sp+60+4k. acc is held in r1-r10 while the products are added in.
pairs = list(itertools.combinations(range(5), 2))
b = 'push {r0,r4-r11,lr};sub sp,#120;ldm r1,{r4-r8};'
put = lambda off: ''.join(f'str r{4+i},[sp,#{off+4*i}];' for i in range(5)) + ''.join(
    f'eor r9,r{4+i},r{4+j};str r9,[sp,#{off+20+4*k}];' for k, (i, j) in enumerate(pairs)
)
b += (
    put(0)
    + ''.join(f'ldr r{4+i},[r2];' + 'add r2,r3;' * (i < 4) for i in range(5))
    + put(60)
    + cl(15)
    + 'ldr r0,[sp,#120];ldm r0,{r1-r10};'
)
# (a_i+a_j)(b_i+b_j) is added at word i+j.
for k, (i, j) in enumerate(pairs):
    b += f'ldr r11,[sp,#{20+4*k}];ldr r12,[sp,#{80+4*k}];eor r{1+i+j},r11;eor r{2+i+j},r12;'
# a_i b_i, with low word L and high word H, is added times x^(32i) (1 + x^32 + ... + x^128): L at word i,
# L^H at words i+1 to i+4 and H at word i+5.
for i in range(5):
    b += f'ldr r11,[sp,#{4*i}];ldr r12,[sp,#{60+4*i}];eor r{1+i},r11;eor r{6+i},r12;eor r11,r12;' + ''.join(
        f'eor r{2+i+j},r11;' for j in range(4)
    )
o += fn('cl160', b + 'stm r0,{r1-r10};add sp,#124;pop {r4-r11,pc}')
# table5(T,c): for the 16 components of a row, 640 bytes apart with words 128 bytes apart, the 16 sums of each group of
# four. Words 0 to 3 of a sum lie at T+256g+16n, word 4 at 1024 more.
# Each pass of the loop (lr counts four groups) handles one group of components c0..c3 in r4-r7, word j at a
# time. Sum n holds the components c_q for the bits q set in n; sums 1 to 15 are written. R lists the registers
# that hold sums 1 to 7: c0, c1, c0+c1, c2, c0+c2, c1+c2, c0+c1+c2. Sum 8 is c3, and sums 9 to 15 are those of R
# plus c3.
b = 'push {r4-r11,lr};mov lr,#4;1:'
for j in range(5):
    st = lambda r, n: f'str r{r},[r0,#{16*n+(4*j if j<4 else 1024)}];'
    b += ''.join(f'ldr r{4+q},[r1,#{640*q+128*j}];' for q in range(4)) + (
        'eor r8,r4,r5;eor r9,r4,r6;eor r10,r5,r6;eor r11,r8,r6;'
    )
    R = [4, 5, 8, 6, 9, 10, 11]
    b += (
        ''.join(st(r, n + 1) for n, r in enumerate(R))
        + st(7, 8)
        + ''.join(f'eor r{r},r7;' for r in R)
        + ''.join(st(r, n + 9) for n, r in enumerate(R))
    )
o += fn('table5', b + 'add r0,#256;add r1,#2560;subs lr,#1;bne 1b;pop {r4-r11,pc}')
# apply5(acc,t,T): acc (16 planes of five words) += c*row, for the matrix t of c and the table of the row
# t is 16 words, one for each plane. Byte q of a word is the offset 16n of a sum in group q of the table, which
# is added through uxtab at T+256q. The end of t, t+64, is kept at sp.
o += fn(
    'apply5',
    'push {r4-r11,lr};add r3,r1,#64;push {r3};1:ldr r3,[r1],#4;ldm r0,{r4-r8};'
    + ''.join(
        f'uxtab r9,r2,r3,ror #{8*q};' + f'ldr r10,[r9,#{256*q}];ldr r11,[r9,#{256*q+4}];ldr r12,[r9,#{256*q+8}];'
        f'ldr lr,[r9,#{256*q+12}];ldr r9,[r9,#{256*q+1024}];'
        f'eor r4,r10;eor r5,r11;eor r6,r12;eor r7,lr;eor r8,r9;'
        for q in range(4)
    )
    + 'stm r0!,{r4-r8};ldr r3,[sp];cmp r1,r3;bne 1b;pop {r3-r11,pc}',
)
# andacc(o,a,b): o[j] += a & b[j] for 16 groups of five words
# a is held in r3-r7, and the end of b, b+320, is kept at sp.
o += fn(
    'andacc',
    'push {r4-r11,lr};ldm r1,{r3-r7};add r1,r2,#320;push {r1};'
    '1:ldm r2!,{r8-r12};and r8,r3;and r9,r4;and r10,r5;and r11,r6;and r12,r7;'
    + 'ldr r1,[r0];ldr lr,[r0,#4];eor r8,r1;eor r9,lr;ldr r1,[r0,#8];ldr lr,[r0,#12];eor r10,r1;eor r11,lr;'
    'ldr r1,[r0,#16];ldr lr,[sp];eor r12,r1;stm r0!,{r8-r12};cmp r2,lr;bne 1b;pop {r3-r11,pc}',
)
# spread(acc,c,stride,w): adds the five words of c to row b of acc (five words a row) for each bit b of the public word
# w. c is loaded into r4-r8. w is bit-reversed, so clz counts the rows skipped before the next set bit. r0 starts one
# row (20 bytes) before acc and moves on 20*(clz+1) bytes, while w is shifted past that bit.
o += fn(
    'spread',
    'push {r4-r11,lr};'
    + ''.join(f'ldr r{4+i},[r1];' + 'add r1,r2;' * (i < 4) for i in range(5))
    + 'rbit r3,r3;sub r0,#20;cbz r3,2f;'
    '1:clz r1,r3;add r1,#1;lsl r3,r1;add r1,r1,r1,lsl #2;add r0,r0,r1,lsl #2;'
    'ldm r0,{r1,r2,r9,r10,r11};eor r1,r4;eor r2,r5;eor r9,r6;eor r10,r7;eor r11,r8;'
    'stm r0,{r1,r2,r9,r10,r11};cmp r3,#0;bne 1b;2:pop {r4-r11,pc}',
)
# macc(a,w,bits): a[i] += w where bit i of the secret word is set, i < 32
# w (four words) is held in r4-r7. Each a[i] is four words. sbfx turns bit i into a mask of all zeros or all ones,
# so every entry is loaded, masked and stored without a branch. Each of the 8 passes takes four bits, then shifts
# them out.
o += fn(
    'macc',
    'push {r4-r11};ldm r1,{r4-r7};mov r3,#8;1:'
    + ''.join(
        f'ldm r0,{{r8-r11}};sbfx r12,r2,#{i},#1;'
        + ''.join(f'and r1,r12,r{4+j};eor r{8+j},r1;' for j in range(4))
        + 'stm r0!,{r8-r11};'
        for i in range(4)
    )
    + 'lsr r2,#4;subs r3,#1;bne 1b;pop {r4-r11};bx lr',
)
# bfm(x,y,t,T): x += c*y on 16 planes of three words, for a public c given as the matrix t; T is 1 kB of scratch.  bfly
# also sets y += x.
# First the planes of y are split into four groups of four, and T gets the sums of each group, built as in table5:
# sum n of group g, word j, at T+256g+16n+4j, with sums 1 to 15 written. Then for each plane r of x, the four
# bytes of t[r] are offsets into the tables of groups 0 to 3, and the four sums they select are added to x[r],
# which is held in r4-r6. For bfly, y[r] is then loaded into r7-r9 and the new x[r] is added to it.
for name in ('bfm', 'bfly'):
    b = 'push {r4-r11,lr};'
    for g in range(4):
        for j in range(3):
            st = lambda r, n: f'str r{r},[r3,#{256*g+16*n+4*j}];'
            b += ''.join(f'ldr r{4+q},[r1,#{12*(4*g+q)+4*j}];' for q in range(4)) + (
                'eor r8,r4,r5;eor r9,r4,r6;eor r10,r5,r6;eor r11,r8,r6;'
            )
            R = [4, 5, 8, 6, 9, 10, 11]
            b += (
                ''.join(st(r, n + 1) for n, r in enumerate(R))
                + st(7, 8)
                + ''.join(f'eor r{r},r7;' for r in R)
                + ''.join(st(r, n + 9) for n, r in enumerate(R))
            )
    for r in range(16):
        b += f'ldr r10,[r2,#{4*r}];'
        # h = 0 takes bytes 0 and 1 (groups 0 and 1), h = 1 bytes 2 and 3 (groups 2 and 3, at 512 more).
        for h in (0, 1):
            b += f'uxtab r11,r3,r10,ror #{16*h};uxtab r12,r3,r10,ror #{16*h+8};'
            if h == 0:
                b += ''.join(f'ldr r{4+j},[r0,#{12*r+4*j}];' for j in range(3))
            A = 512 * h
            b += (
                f'ldr r7,[r11,#{A}];ldr r8,[r11,#{A+4}];ldr r11,[r11,#{A+8}];'
                f'ldr r9,[r12,#{A+256}];ldr lr,[r12,#{A+260}];ldr r12,[r12,#{A+264}];'
                f'eor r4,r7;eor r5,r8;eor r6,r11;eor r4,r9;eor r5,lr;eor r6,r12;'
            )
        if name == 'bfly':
            b += ''.join(f'ldr r{7+j},[r1,#{12*r+4*j}];' for j in range(3))
        b += ''.join(f'str r{4+j},[r0,#{12*r+4*j}];' for j in range(3))
        if name == 'bfly':
            b += ''.join(f'eor r{7+j},r{4+j};' for j in range(3)) + ''.join(
                f'str r{7+j},[r1,#{12*r+4*j}];' for j in range(3)
            )
    o += fn(name, b + 'pop {r4-r11,pc}')
# gather(o,p): o[3u+a] = p[2560a + 160u]
# Word offsets; u < 16. r1, r2 and r3 point to p, p+10240 and p+20480 bytes (a = 0, 1, 2). Each step of the loop
# takes two values of u, 2s and 2s+1, and writes six words. To keep the ldr offsets small, the offset is taken
# mod 6 steps of 640 bytes, and the three pointers move on by 3840 bytes after every third step.
o += fn(
    'gather',
    'push {r4-r11,lr};add r2,r1,#10240;add r3,r2,#10240;'
    + ''.join(
        ''.join(f'ldr r{4+3*k+a},[r{1+a},#{640*((2*u+k)%6)}];' for k in (0, 1) for a in range(3))
        + 'stm r0!,{r4-r9};'
        + ('add r1,#3840;add r2,#3840;add r3,#3840;' if u % 3 == 2 else '')
        for u in range(8)
    )
    + 'pop {r4-r11,pc}',
)
open('kernels.s', 'w').write('.syntax unified\n.thumb\n' + o)
