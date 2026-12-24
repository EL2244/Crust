"""Write kernels.s, the Cortex-M4 assembly kernels of signer.c.

Run with python3 from this folder; it imports blake3_asm from ../../../shared/device-kit. run.sh runs it
before the build. Each kernel is a string of ';'-separated Thumb-2 instructions, from which fn() of
blake3_asm builds a function. rounds() of blake3_asm emits the compression rounds.

A "word" below is 64 bits, held as two 32-bit registers or memory words, low half first. K is GF(2^64)
modulo x^64 + x^4 + x^3 + x + 1.

Kernels:
  hc       one hash call (compression) on twelve words.
  search   the least n >= in[11] for which some bits of the hash are zero.
  kma      o += a*b in K.
  g64      a 64-row table lookup that loads and masks every row.
  addleaf3, addleaf4   XOR 55 words into a leaf whose later blocks start with a label.

Carry-less products by masked integer products follow T. Pornin's constant-time GHASH in BearSSL: each
operand is split into four parts, each holding every fourth bit, and the parts are multiplied with the
integer multiplier.
"""

import sys

sys.path.insert(0, '../../../shared/device-kit')
from blake3_asm import rounds, fn

# hc(out,in,lo,hi): one hash call on twelve words; three words out, four if bit 31 of hi is set.
# in holds 24 32-bit words: in[0..7] is the chaining value, in[8..23] the message block.
# Stack: sp+0..63 holds the message block for rounds(); the 80-byte frame also gives rounds() sp+64..79.
# Counter low = lo in r8, counter high = hi with bit 31 cleared in r9, 64 in r10, 27 in r11.
# After the rounds, out and hi are popped into r12 and lr; bit 31 of hi decides the extra word r6,r7.
o = fn(
    'hc',
    'push {r0,r3,r4-r11,lr};sub sp,#80;'
    # copy the message block in[8..23] to sp+0..63
    'add r12,r1,#32;ldm r12!,{r4-r11};stm sp,{r4-r11};'
    'ldm r12,{r4-r11};add r12,sp,#32;stm r12,{r4-r11};'
    'mov r8,r2;bic r9,r3,#0x80000000;mov r10,#64;mov r11,#27;'
    'ldm r1,{r0-r7};' + rounds() + 'add sp,#80;pop {r12,lr};'
    # three words r0-r5 always, the fourth r6,r7 when hi was negative
    'stm r12!,{r0-r5};' 'cmp lr,#0;bpl 1f;stm r12,{r6,r7};' '1:pop {r4-r11,pc}',
)
# search(in,hi): the least n >= in[11] for which byte 15 and the low half of byte 16 of the hash are zero. The part
# of the first round that does not read n is made once, and the last round only as far as needed.
# n is the low half of in[11]: message word 14, at sp+56; only that half is incremented. n is returned in r0.
# Stack (144 bytes): sp+0..63 message block; sp+64..79 the four state words that rounds() keeps in memory;
# sp+80..127 registers r0-r11 and sp+128..143 the memory words, saved after the part of round 0 before G 7.
# Counter low is 0 in r8, counter high = hi in r9, 64 in r10, 27 in r11.
o += fn(
    'search',
    'push {r4-r11,lr};sub sp,#144;'
    # copy the message block in[8..23] to sp+0..63
    'add r12,r0,#32;ldm r12!,{r4-r11};stm sp,{r4-r11};'
    'ldm r12,{r4-r11};add r12,sp,#32;stm r12,{r4-r11};'
    'mov r8,#0;mov r9,r1;mov r10,#64;mov r11,#27;ldm r0,{r0-r7};'
    # round 0, G 0 to 6: these do not read message word 14
    + rounds(lambda r, g: r == 0 and g < 7, 0)
    # save the state: r0-r11 to sp+80..127, sp+64..79 to sp+128..143
    + 'add r12,sp,#80;stm r12!,{r0-r11};add lr,sp,#64;ldm lr,{r0-r3};stm r12,{r0-r3};'
    # loop: restore the saved state for the current n
    '1:add r12,sp,#128;ldm r12,{r0-r3};add r12,sp,#64;stm r12!,{r0-r3};' 'ldm r12,{r0-r11};'
    # the rest of the rounds, leaving out G 4 and G 6 of round 6
    + rounds(lambda r, g: (r > 0 or g == 7) and (r, g) not in ((6, 4), (6, 6)), 0)
    # r3 ^= the memory word at sp+76, whose top byte is tested as byte 15;
    # bits 7..10 of r4 ^ (r8 ror 1) are tested as the low half of byte 16
    + 'ldr r12,[sp,#76];eor r3,r12;eor r4,r4,r8,ror #1;ubfx r4,r4,#7,#4;'
    # r0 = n; done if all tested bits are zero, else n += 1 and try again
    'ldr r0,[sp,#56];orrs r4,r4,r3,lsr #24;beq 2f;' 'add r0,#1;str r0,[sp,#56];b 1b;' '2:add sp,#144;pop {r4-r11,pc}',
)


def cl(n):  # n products of 32-bit halves on the stack, then Karatsuba in threes
    """Emit n carry-less 32x32-bit products, then combine them by Karatsuba in threes.

    Input: factor i at sp+4*i and its partner at sp+4*n+4*i, for i < n.
    Each product replaces its factors: low half at sp+4*i, high half at sp+4*n+4*i.
    For a product, r0-r3 hold the first factor masked to bits equal to q mod 4 (q = 0..3) and r4-r7 the second.
    Output bit class c (bits equal to c mod 4) sums the integer products r{q} * r{4+(c-q)%4}: the products of a
    group are added with umull/umlal into r8:r9 or r10:r11, and groups are combined by XOR. Each class is masked
    and collected in r12 (low) and lr (high).

    Each three products L, H, M of halves a0*b0, a1*b1 and (a0^a1)*(b0^b1) give the 128-bit product
    in r{4t}..r{4t+3}: L.lo, L.hi^L.lo^H.lo^M.lo, H.lo^L.hi^H.hi^M.hi, H.hi.
    """
    code = ''
    for i in range(n):
        # r3 = first factor, r7 = second; r{q}, r{4+q} = their bits in class q
        code += f'ldr r3,[sp,#{4*i}];ldr r7,[sp,#{4*n+4*i}];' + ''.join(
            f'and r{q},r3,#{0x11111111<<q};and r{4+q},r7,#{0x11111111<<q};' for q in range(4)
        )
        # groups of first-factor classes q for each output class
        for cls, groups in enumerate(
            ([(0, 1), (2,), (3,)], [(0, 2), (1, 3)], [(0, 3), (1,), (2,)], [(0,), (1,), (2,), (3,)])
        ):
            for k, group in enumerate(groups):
                for pos, q in enumerate(group):
                    code += f'{"umlal" if pos else "umull"} {"r10,r11" if k else "r8,r9"},r{q},r{4+(cls-q)%4};'
                if k:
                    code += 'eor r8,r10;eor r9,r11;'
            # keep the bits of this class; the first class sets r12:lr, the others are ORed in
            mask = 0x11111111 << cls
            code += (
                f'and r8,#{mask};and r9,#{mask};orr r12,r8;orr lr,r9;'
                if cls
                else f'and r12,r8,#{mask};and lr,r9,#{mask};'
            )
        code += f'str r12,[sp,#{4*i}];str lr,[sp,#{4*n+4*i}];'
    for triple in range(n // 3):
        # q: first result register; off: offset of the triple's low halves; hi: offset of the high halves
        q = 4 * triple
        off = 12 * triple
        hi = 4 * n
        code += (
            # r{q}, r{q+1} = L; r{q+2}, r{q+3} = H; r12, lr = M
            f'ldr r{q},[sp,#{off}];ldr r{q+1},[sp,#{hi+off}];'
            f'ldr r{q+2},[sp,#{off+4}];ldr r{q+3},[sp,#{hi+4+off}];'
            f'ldr r12,[sp,#{off+8}];ldr lr,[sp,#{hi+8+off}];'
            f'eor r{q+1},r{q+2};eor r{q+2},r{q+1},r{q+3};eor r{q+2},lr;'
            f'eor r{q+1},r{q};eor r{q+1},r12;'
        )
    return code


# red(q): reduce the 128-bit product in r{q}..r{q+3} into r{q}, r{q+1}, modulo x^64 + x^4 + x^3 + x + 1.
# Register r{i} (i = q+3, then q+2) is folded into r{i-2}, r{i-1} as a product by 1 + x + x^3 + x^4.
red = lambda q: ''.join(
    f'eor r{i-2},r{i};'
    + ''.join(f'eor r{i-2},r{i-2},r{i},lsl #{shift};eor r{i-1},r{i-1},r{i},lsr #{32-shift};' for shift in (1, 3, 4))
    for i in (q + 3, q + 2)
)
# kma(o,a,b): o += a*b in K
# Stack for cl(3): sp+0,4,8 = a0, a1, a0^a1; sp+12,16,20 = b0, b1, b0^b1; sp+24 = o (pushed r0).
o += fn(
    'kma',
    'push {r0,r4-r11,lr};' 'ldm r1,{r3,r4};eor r5,r3,r4;ldm r2,{r6,r7};eor r8,r6,r7;push {r3-r8};' + cl(3) + red(0)
    # r0, r1 = a*b; add it to o
    + 'ldr r12,[sp,#24];add sp,#28;ldm r12,{r2,r3};eor r0,r2;eor r1,r3;stm r12,{r0,r1};' 'pop {r4-r11,pc}',
)
# g64(w,table,16): w becomes the sum of the rows that its bits select; every row is loaded and masked
# lr counts 16 passes of four rows (r4-r11). r2 holds the bits of w still to use: the low half, then after
# eight passes the high half, kept at sp+4. The sum is in r0 (low), r3 (high). w's address is at sp+0.
# Bit i of r2 becomes an all-ones or zero mask in r12 by sbfx. The label g64_mask is exported.
o += fn(
    'g64',
    'push {r4-r11,lr};mov lr,r2;ldm r0,{r2,r3};push {r0,r3};mov r0,#0;mov r3,#0;'
    '1:ldm r1!,{r4-r11};.global g64_mask;g64_mask:'
    + ''.join(
        f'sbfx r12,r2,#{i},#1;and r{4+2*i},r12;and r{5+2*i},r12;eor r0,r{4+2*i};eor r3,r{5+2*i};' for i in range(4)
    )
    # next four bits; after eight passes load the high half, after sixteen stop
    + 'lsr r2,#4;subs lr,#1;tst lr,#7;bne 1b;ldr r2,[sp,#4];cmp lr,#0;bne 1b;'
    'pop {r1,r2};stm r1,{r0,r3};pop {r4-r11,pc}',
)


# addleaf(leaf,d): adds 55 words to a leaf, whose blocks after the first start with room for a label of LW words
def addleaf(lw):
    """Emit the body of addleaf: XOR 110 32-bit words from d (r1) into the leaf (r0).

    The leaf is in blocks of 24 32-bit words; the first takes 24 words of d, each later one skips 2*lw
    words of label and takes the remaining 24 - 2*lw. Words are moved six at a time: leaf words in r2-r7,
    words of d in r8-r12 and lr.
    """
    code = 'push {r4-r11,lr};'
    left = 110
    # size of the first block; zero once it is done
    first = 24
    while left:
        count = min(first or 24 - 2 * lw, left)
        left -= count
        if not first:
            code += f'add r0,#{8*lw};'
        first = 0
        while count:
            chunk = min(6, count)
            count -= chunk
            dst = ['r2', 'r3', 'r4', 'r5', 'r6', 'r7'][:chunk]
            src = ['r8', 'r9', 'r10', 'r11', 'r12', 'lr'][:chunk]
            code += (
                'ldm r0,{%s};ldm r1!,{%s};' % (','.join(dst), ','.join(src))
                + ''.join(f'eor {x},{y};' for x, y in zip(dst, src))
                + 'stm r0!,{%s};' % ','.join(dst)
            )
    return code + 'pop {r4-r11,pc}'


o += fn('addleaf3', addleaf(3)) + fn('addleaf4', addleaf(4))
open('kernels.s', 'w').write('.syntax unified\n.thumb\n' + o)
