# kernels.py writes the Cortex-M4 kernels kernels_k16.s and kernels_k8.s and the tables tables16.h.
# It changes to its own folder first, so it can be run from anywhere; it rewrites all three files.
#
# A column is NW blocks (2 for k 16, 3 for k 8) of 16 words; word b of a block holds bit b of 32 symbols.
# Most of each kernel file comes from the shared generator in ../../../shared/aes-signer/device
# (module kernels, with the fields). This file adds three kernels of its own:
#   bt   builds four tables of the 16 sums of four words of y,
#   g32  adds the table entries picked by the set bits of a word,
#   ba   multiplies a column by a public symbol through the tables of bt and the matrix rows of TE.
# tables16.h holds the twiddles TW, the AES tables, the bases EP and FW, INV, the matrices TE and G3, G7.
import os, sys

os.chdir(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, '../../../shared/aes-signer/device')
from kernels import *  # the shared generator, with the fields

# bt(T,y): four tables of the 16 sums of four words of y.
# r0 = T (4 tables of 16 words, 64 bytes each), r1 = y (16 words, read with post-increment).
# For group g, r4-r7 hold y[4g..4g+3]; entry v of table g is the XOR of the words y[4g+j] with bit j of v set.
# R lists the registers that hold entries 1 to 7:
#   r4 = y0, r5 = y1, r8 = y0^y1, r6 = y2, r9 = y0^y2, r10 = y1^y2, r11 = y0^y1^y2.
# Entry 0 is r12 = 0, entry 8 is r7 = y3, and entries 9 to 15 are entries 1 to 7 XOR y3.
R = [4, 5, 8, 6, 9, 10, 11]
b = 'push {r4-r11};mov r12,#0;'
for g in range(4):
    # store register r as entry n of table g, at r0 + 64 g + 4 n
    st = lambda r, n: f'str r{r},[r0,#{64*g+4*n}];'
    b += (
        'ldm r1!,{r4-r7};'  # r4-r7 = y0, y1, y2, y3 of this group
        'eor r8,r4,r5;eor r9,r4,r6;eor r10,r5,r6;eor r11,r8,r6;'  # the sums of two and three words
        + st(12, 0)
        + ''.join(st(r, n + 1) for n, r in enumerate(R))
        + st(7, 8)
        + ''.join(f'eor r{r},r7;' for r in R)  # add y3 to entries 1 to 7
        + ''.join(st(r, n + 9) for n, r in enumerate(R))
    )
own = fn('bt', b + 'pop {r4-r11};bx lr')

# g32(r,t,bits,n): r += the t[i] whose bit is set, for n = 14, 18, 28 or 32.
# r0 = r (4 words, kept in r4-r7), r1 = t (entries of 4 words, read into r8-r11), r2 = bits, r3 = n.
# pick(n) emits n steps; step i loads t[i] and sets r12 to all ones if bit i of r2 is set, else to zero
# (sbfx), then an(i) from the shared generator completes the step.
# The loop at 1: takes 14 bits at a time and shifts them out of r2 while more than 9 remain;
# a remainder of 4 (for n = 18 or 32) is taken by the 4 steps before 2:.
pick = lambda n: ''.join(f'ldm r1!,{{r8-r11}};sbfx r12,r2,#{i},#1;' + an(i) for i in range(n))
own += fn(
    'g32',
    'push {r4-r11};ldm r0,{r4-r7};1:'
    + pick(14)
    + (
        'lsr r2,#14;subs r3,#14;cmp r3,#9;bgt 1b;'  # 14 more bits while over 9 remain
        'cmp r3,#0;beq 2f;'
    )
    + pick(4)
    + '2:stm r0,{r4-r7};pop {r4-r11};bx lr',
)

# ba(o,s,T,TE): o += s y for a public symbol s, with T = bt(y); the matrix of s is the sum of four rows of TE,
# one for each nibble of s.
# r0 = o (16 words), r1 = s, r2 = T, r3 = TE (64 matrices of 16 words, 64 bytes each).
# Setup: r8, r10, r11, r1 get nibbles 0 to 3 of s, then become pointers to the matrices
# TE[16 g + nibble g], at TE + 1024 g + 64 nibble (r3 steps by 1024 between them).
b = (
    'push {r4-r11,lr};'
    'ubfx r8,r1,#0,#4;ubfx r10,r1,#4,#4;ubfx r11,r1,#8,#4;lsr r1,#12;'
    + 'add r3,#1024;'.join(f'add {r},r3,{r},lsl #6;' for r in ('r8', 'r10', 'r11', 'r1'))
    + 'mov r9,#4;1:'  # r9 counts 4 passes of 4 rows
)
# One row: r3 = the XOR of the four matrix rows = row of the matrix of s. Byte q of r3 is a byte offset into
# table q of T (at T + 64 q); the four entries are looked up, XORed into the word of o in r12 and stored.
row = 'ldr r3,[r1],#4;ldr r4,[r8],#4;ldr r5,[r10],#4;ldr r6,[r11],#4;ldr r12,[r0];' 'eor r3,r4;eor r5,r6;eor r3,r5;'
row += (
    ''.join(f'uxtab r{4+q},r2,r3,ror #{8*q};' for q in range(4))  # r4+q = T + byte q of the row
    + ''.join(f'ldr r{4+q},[r{4+q},#{64*q}];' for q in range(4))  # entry of table q
    + ''.join(f'eor r12,r{4+q};' for q in range(4))
    + 'str r12,[r0],#4;'
)
own += fn('ba', b + 4 * row + 'subs r9,#1;bne 1b;pop {r4-r11,pc}')

# E ends a loop of the shared FFT and shift code: r0 advances 32 bytes and r1 counts down by 2.
E = 'add r0,#32;subs r1,#2;bpl 1b;'
# Each kernel file: the shared head and code for NW blocks to a column, the three kernels above, the FFTs,
# the shifts with n layers and the table SH.
for k, NW, n in ((16, 2, 6), (8, 3, 5)):  # n layers in a shift; with five, the sixth entry of SH is a filler
    open('kernels_k%d.s' % k, 'w').write(
        HEAD
        + hc(WHOLE)
        + bfm(NW, lambda p, j: 4 * p + 64 * j)
        + common(NW)
        + own
        + ffts(NW, 4, E, xor4, lambda i: (4 * NW << i) - 1)
        + shifts(NW, 4, E, n)
        + sh_table([min(i, n - 1) for i in range(6)])
    )

# EP: basis of the symbols. FW: basis of K, four symbols on 1, be_16, be_32 and be_16 be_32. INV: coordinates on FW
# of the powers of X
FW = [km(u, e) for u in (1, BE[16], BE[32], km(BE[16], BE[32])) for e in EP]
iv, _ = inv(FW, 64)
# TE[16 g + v]: matrix of the product by the symbol v << 4 g; byte q of row r is an offset into table q of bt.
# With c = col of that symbol, bit b of the nibble in byte q of row r is bit r of c[4 q + b],
# and the nibble is shifted left by 2 to make it a byte offset to a word.
TE = [
    [sum(sum((c[4 * q + b] >> r & 1) << b for b in range(4)) << (8 * q + 2) for q in range(4)) for r in range(16)]
    for g in range(4)
    for v in range(16)
    for c in [col(cmb(EP, v << 4 * g))]
]
t = 'static const u32 TW[12][16]={%s};\n' % ','.join(map(K, TW[:12])) + aes_tables(8, 8)
t += 'static const u64 EP[16]=%s,FW[64]=%s,INV[64]=%s;' % (K(EP), K(FW), K(iv(1 << i) for i in range(64)))
t += 'static const u32 TE[64][16]={%s};' % ','.join('{' + ','.join(map(str, r)) + '}' for r in TE)
# G3, G7: products by be_3 and be_7 in the subfields of 16 and 256 elements
open('tables16.h', 'w').write(t + 'static const u8 G3[4]=%s,G7[8]=%s;\n' % (K(col(BE[3])[:4]), K(col(BE[7])[:8])))
