# kernels.py writes the Cortex-M4 kernels kernelsN.s and the tables tablesN.h for columns of N field words.
# Run it as "python3 kernels.py 24" or "python3 kernels.py 32".
# Other generators import this file for the kernels and tables that they share with it.
#
# Method: each kernel is built as a string of Thumb-2 instructions separated by ';'. fn() makes one global
# function of that string, in its own section, one instruction per line. The kernels include:
# - a BLAKE3 compression (hc)
# - products by 16 x 16 bit matrices (bfm)
# - carry-less products with Karatsuba steps and reduction (mul, kma)
# - FFT butterflies
# - a conversion from bit planes to field words (cvt)
# Carry-less products by masked integer products follow T. Pornin's constant-time GHASH in BearSSL.
# The tables are C arrays computed with the field arithmetic imported from fields.
from fields import *
import random, itertools, sys

HEAD = '.syntax unified\n.thumb\n'


def fn(n, b):
    """Returns the assembly of the global Thumb function n.

    b is its body, with instructions separated by ';'. Each instruction becomes one line.
    """
    return ('.section .text.%s,"ax"\n.global %s\n.type %s,%%function\n' '.thumb_func\n%s:\n%s\n.size %s,.-%s\n') % (
        n,
        n,
        n,
        n,
        b.replace(';', '\n'),
        n,
        n,
    )


# The argument hi of hc is the high counter word, read as (length 64, flags 27); with the symbol WHOLE it is
# read as length | flags << 8.
# WHOLE is the code that reads hi in that second form:
# - r9 = 0 (high counter word)
# - r10 = length (bits 0-7 of hi)
# - r11 = flags (bits 8-15 of hi)
WHOLE = 'ldr r11,[sp,#124];mov r9,#0;uxtb r10,r11;ubfx r11,r11,#8,#8;'


def hc(hi):
    """Emits hc(o, cv, m, lo, hi): one BLAKE3 compression of the 64-byte block m under the chaining value cv.

    Arguments of the kernel: r0 = o, r1 = cv, r2 = m, r3 = lo (low counter word), and hi on the stack.
    hi (the argument here) is the code that reads hi and sets:
    - r9 = high counter word
    - r10 = block length
    - r11 = flags
    The kernel writes 32 bytes to o, or 64 bytes if bit 31 of hi is set.

    Stack after the prologue:
    - [sp,#0..63] the block
    - [sp,#64..79] state words v8..v11
    - [sp,#80] o
    - [sp,#84] cv
    - [sp,#124] hi
    Registers during the rounds:
    - r0-r3 = v0-v3
    - r4-r7 = v4-v7
    - r8-r11 = v12-v15
    - r12 = the word of v8..v11 in use
    - lr = the message word

    Because every rotation is folded into the shifted operand of the instruction that
    next reads the value, b and d are kept unrotated. Between G steps they lack their last rotations by 7 and 8,
    except before the first column step. The first column step takes v8..v11 from the IV with movw/movt.
    """
    code = (
        'push {r0,r1,r4-r11,lr};sub sp,#80;'
        'ldm r2!,{r4-r11};mov r12,sp;stm r12!,{r4-r11};ldm r2,{r4-r11};stm r12!,{r4-r11};'  # block to [sp]
        'mov r8,r3;' + hi + 'ldm r1,{r0-r7};'  # v12 = lo  # v0-v7 = cv
    )
    IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]
    PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]  # BLAKE3 message permutation
    order = list(range(16))  # message word order of the current round
    for rnd in range(7):
        for step in range(8):
            # step 0-3: columns (diag 0); step 4-7: diagonals (diag 1)
            lane = step % 4
            diag = step // 4
            ra, rb, c_off, rd = (
                'r%d' % lane,
                'r%d' % (4 + (lane + diag) % 4),
                64 + 4 * ((lane + 2 * diag) % 4),  # stack offset of c
                'r%d' % (8 + (lane + 3 * diag) % 4),
            )
            first = rnd == 0 and diag == 0
            # pending rotations of b and d from the previous G step
            rot7, rot8 = ('', '') if first else (',ror #7', ',ror #8')
            code += 'ldr lr,[sp,#%d];' % (4 * order[2 * step]) + (
                'movw r12,#%d;movt r12,#%d;' % (IV[lane] & 65535, IV[lane] >> 16)
                if first
                else 'ldr r12,[sp,#%d];' % c_off
            )
            code += (
                f'add {ra},{ra},{rb}{rot7};add {ra},{ra},lr;'  # a += b + m
                f'ldr lr,[sp,#{4*order[2*step+1]}];'
                f'eor {rd},{ra},{rd}{rot8};add r12,r12,{rd},ror #16;'  # d ^= a; c += d >>> 16
                f'eor {rb},r12,{rb}{rot7};add {ra},{ra},{rb},ror #12;add {ra},{ra},lr;'  # b ^= c; a += b >>> 12 + m
                f'eor {rd},{ra},{rd},ror #16;add r12,r12,{rd},ror #8;'  # d ^= a; c += d >>> 8
                f'eor {rb},r12,{rb},ror #12;str r12,[sp,#{c_off}];'  # b ^= c; store c
            )
        order = [order[p] for p in PERM]
    # r4-r7 = v4-v7 ^ v12-v15, with the pending rotations applied
    for lane in range(4):
        code += f'eor r{4+lane},r{4+lane},r{8+lane},ror #1;ror r{4+lane},r{4+lane},#7;'
    return fn(
        'hc',
        code + 'ldr r12,[sp,#64];ldr lr,[sp,#68];eor r0,r12;eor r1,lr;'
        'ldr r12,[sp,#72];ldr lr,[sp,#76];eor r2,r12;eor r3,lr;'  # r0-r3 = v0-v3 ^ v8-v11
        'ldr r12,[sp,#80];ldr lr,[sp,#124];stm r12!,{r0-r7};'  # first 32 bytes to o
        'cmp lr,#0;bpl 1f;'  # bit 31 of hi clear: done
        'ldr r0,[sp,#84];ldm r0,{r0-r7};'  # r0-r7 = cv
        + ''.join(f'eor r{4+i},r{4+i},r{8+i},ror #8;' for i in range(4))  # r4-r7 = cv4-cv7 ^ v12-v15
        + 'add lr,sp,#64;ldm lr,{r8-r11};eor r0,r8;eor r1,r9;eor r2,r10;eor r3,r11;'  # r0-r3 = cv0-cv3 ^ v8-v11
        'stm r12,{r0-r7};'  # second 32 bytes to o + 32
        '1:add sp,#88;pop {r4-r11,pc}',
    )


def bfm(n, at):
    """Emits bfm(x, y, rows, tab): x += M y for a 16 x 16 bit matrix M, on n = 2 or 3 words per plane.

    at(p, j) is the byte offset of word j of plane p.
    Kernel registers:
    - r0 = x
    - r1 = y
    - r2 = the 16 rows of M, one word each
    - r3 = a 1,024-byte table
    First, for each group g of 4 planes of y, the table gets the XOR of every subset s of the group. Word j of
    that XOR is at 256*g + 16*s + 4*j; bit q of s stands for plane 4*g + q. Entry 0 is not written.
    Then, for each row r, byte g of the row word is the offset (16 times a subset) into group g. Plane r of x
    gets the XOR of the four selected entries.
    """
    code = 'push {r4-r11,lr};'
    # registers for the entries read from groups 0 and 2 (U) and groups 1 and 3 (V)
    U = ['r7', 'r8', 'r11'][:n]
    V = ['r9', 'lr', 'r12'][:n]
    for group in range(4):
        for word in range(n):
            # store(r, n): register r{r} to table entry n of this group and word
            store = lambda r, n: f'str r{r},[r3,#{256*group+16*n+4*word}];'
            # r4-r7 = planes 4g..4g+3; r8-r11 = their XORs for subsets 3, 5, 6, 7
            code += ''.join(f'ldr r{4+q},[r1,#{at(4*group+q,word)}];' for q in range(4)) + (
                'eor r8,r4,r5;eor r9,r4,r6;eor r10,r5,r6;eor r11,r8,r6;'
            )
            # registers holding subsets 1 to 7; XORed with plane 3 (r7) they give subsets 9 to 15
            subset_regs = [4, 5, 8, 6, 9, 10, 11]
            code += (
                ''.join(store(reg, k + 1) for k, reg in enumerate(subset_regs))
                + store(7, 8)
                + ''.join(f'eor r{reg},r7;' for reg in subset_regs)
                + ''.join(store(reg, k + 9) for k, reg in enumerate(subset_regs))
            )
    for row in range(16):
        code += f'ldr r10,[r2,#{4*row}];'
        for half in (0, 1):
            # r11, r12 = entries picked by bytes 2*half and 2*half+1
            code += f'uxtab r11,r3,r10,ror #{16*half};uxtab r12,r3,r10,ror #{16*half+8};'
            if half == 0:
                code += ''.join(f'ldr r{4+j},[r0,#{at(row,j)}];' for j in range(n))
            code += ''.join(f'ldr {u},[r11,#{512*half+4*j}];' for j, u in enumerate(U)) + ''.join(
                f'ldr {v},[r12,#{512*half+256+4*j}];' for j, v in enumerate(V)
            )
            code += ''.join(f'eor r{4+j},{u};' for T in (U, V) for j, u in enumerate(T))
        code += ''.join(f'str r{4+j},[r0,#{at(row,j)}];' for j in range(n))
    return fn('bfm', code + 'pop {r4-r11,pc}')


def bfm4():
    """Emits bfm(x, y, rows, tab) as in bfm(), for 4 words per plane and planes 16 bytes apart.

    The table is built in the same way. The product is a loop over the 16 rows:
    - lr counts the rows
    - r1 takes the row word
    - r4-r7 hold the plane of x
    - r0 moves 16 bytes per plane
    """
    code = 'push {r4-r11,lr};'
    for group in range(4):
        for word in range(4):
            store = lambda r, n: f'str r{r},[r3,#{256*group+16*n+4*word}];'
            code += ''.join(f'ldr r{4+q},[r1,#{16*(4*group+q)+4*word}];' for q in range(4)) + (
                'eor r8,r4,r5;eor r9,r4,r6;eor r10,r5,r6;eor r11,r8,r6;'
            )
            subset_regs = [4, 5, 8, 6, 9, 10, 11]
            code += (
                ''.join(store(reg, k + 1) for k, reg in enumerate(subset_regs))
                + store(7, 8)
                + ''.join(f'eor r{reg},r7;' for reg in subset_regs)
                + ''.join(store(reg, k + 9) for k, reg in enumerate(subset_regs))
            )
    return fn(
        'bfm',
        code
        + 'mov lr,#16;1:ldr r1,[r2],#4;ldm r0,{r4-r7};'
        + ''.join(
            f'uxtab r11,r3,r1,ror #{8*q};'  # entry picked by byte q, in group q
            + ''.join(f'ldr r{8+j},[r11,#{256*q+4*j}];' for j in range(4))
            + ''.join(f'eor r{4+j},r{8+j};' for j in range(4))
            for q in range(4)
        )
        + 'stm r0!,{r4-r7};subs lr,#1;bne 1b;pop {r4-r11,pc}',
    )


# an(i): code that masks the words r8-r11 with r12 and XORs them into r4-r7 (i is not used)
an = lambda i: ''.join(f'and r{8+j},r12;eor r{4+j},r{8+j};' for j in range(4))


def cl(n):
    """Returns code, without a function frame, for n carry-less 32 x 32-bit products and their Karatsuba sums.

    Operand pair i is in [sp,#4*i] and [sp,#4*n+4*i]. It is replaced by the low and high words of its product.
    Each operand is split into four masked parts: bits q mod 4 in r{q} and r{4+q}. Bits z mod 4 of the product
    come from the integer products of parts q and (z - q) mod 4. Within a group these products are summed by
    umull/umlal, and the groups are combined by XOR. Masking the result with 0x11111111 << z keeps only bits
    z mod 4, accumulated in r12 (low) and lr (high).

    Then each triple t < n // 3 of products, a0 b0, a1 b1 and (a0 + a1)(b0 + b1), gives the 128-bit product
    of the 64-bit operands in r{4t}..r{4t+3}, low word first.
    Registers r0-r12 and lr are overwritten.
    """
    code = ''
    for pair in range(n):
        code += f'ldr r3,[sp,#{4*pair}];ldr r7,[sp,#{4*n+4*pair}];' + ''.join(
            f'and r{q},r3,#{0x11111111<<q};and r{4+q},r7,#{0x11111111<<q};' for q in range(4)
        )
        # for each bit class, the groups of part indices q whose products are summed
        for cls, groups in enumerate(
            ([(0, 1), (2,), (3,)], [(0, 2), (1, 3)], [(0, 3), (1,), (2,)], [(0,), (1,), (2,), (3,)])
        ):
            for gi, group in enumerate(groups):
                # the first group goes to r8,r9; later groups go to r10,r11 and are XORed into r8,r9
                for ui, q in enumerate(group):
                    code += f'{"umlal" if ui else "umull"} {"r10,r11" if gi else "r8,r9"},r{q},r{4+(cls-q)%4};'
                if gi:
                    code += 'eor r8,r10;eor r9,r11;'
            mask = 0x11111111 << cls
            code += (
                f'and r8,#{mask};and r9,#{mask};orr r12,r8;orr lr,r9;'
                if cls
                else f'and r12,r8,#{mask};and lr,r9,#{mask};'
            )
        code += f'str r12,[sp,#{4*pair}];str lr,[sp,#{4*n+4*pair}];'
    for trip in range(n // 3):
        q = 4 * trip
        lo_off = 12 * trip
        hi_off = 4 * n
        code += (
            f'ldr r{q},[sp,#{lo_off}];ldr r{q+1},[sp,#{hi_off+lo_off}];'  # a0 b0
            f'ldr r{q+2},[sp,#{lo_off+4}];ldr r{q+3},[sp,#{hi_off+4+lo_off}];'  # a1 b1
            f'ldr r12,[sp,#{lo_off+8}];ldr lr,[sp,#{hi_off+8+lo_off}];'  # (a0 + a1)(b0 + b1)
            f'eor r{q+1},r{q+2};eor r{q+2},r{q+1},r{q+3};eor r{q+2},lr;'  # middle words
            f'eor r{q+1},r{q};eor r{q+1},r12;'
        )
    return code


# red(q): reduces the 128-bit value in r<q>..r<q+3> (low word first) modulo x^64+x^4+x^3+x+1 into r<q>, r<q+1>.
# Word w is folded into words w-2 and w-1 by x^64 = 1+x+x^3+x^4: the plain eor is the 1, and the shifts by 1, 3, 4
# spill into word w-1. The top word goes first, because it spills into word q+2, which is folded next.
red = lambda q: ''.join(
    f'eor r{w-2},r{w};'
    + ''.join(f'eor r{w-2},r{w-2},r{w},lsl #{k};eor r{w-1},r{w-1},r{w},lsr #{32-k};' for k in (1, 3, 4))
    for w in (q + 3, q + 2)
)


def common(NW):
    """Emits the kernels that do not depend on the order of the words in a column.

    NW is the number of field words in a column divided by 8. Returns the assembly of gath, macc, cpy, mul, kma,
    pm2, x16, g64 and zap.
    """
    # gath(acc r0, table r1, bits r2, n r3): xors into the 16 bytes at r0 each 16-byte table entry k < n whose bit k
    # in r2 is set, two entries a turn. Accumulator in r4-r7, entry in r8-r11, all-ones or zero mask in r12.
    asm = fn(
        'gath',
        'push {r4-r11};ldm r0,{r4-r7};1:'
        + ''.join(f'ldm r1!,{{r8-r11}};sbfx r12,r2,#{i},#1;' + an(i) for i in range(2))
        + 'lsr r2,#2;subs r3,#2;bne 1b;stm r0,{r4-r7};pop {r4-r11};bx lr',
    )
    # macc(dst r0, x r1, bits r2, n r3): for each of the n 16-byte entries k at r0, xors the 16 bytes x into entry k
    # if bit k of r2 is set, four entries a turn. x is held in r4-r7, the entry in r8-r11; r1 then serves as scratch.
    asm += fn(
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
    # cpy(dst r0, src r1, n r2): copies n blocks of 64*NW bytes, 32 bytes per ldm/stm pair; does nothing if n is 0.
    asm += fn(
        'cpy',
        'push {r4-r11};cbz r2,2f;1:'
        + 'ldm r1!,{r4-r11};stm r0!,{r4-r11};' * (2 * NW)
        + 'subs r2,#1;bne 1b;2:pop {r4-r11};bx lr',
    )
    # mul(out r0, a r1, b r2): product of two 128-bit values by two levels of Karatsuba over 32-bit words.
    # Each operand w0..w3 is pushed as the nine words w0, w1, w0^w1, w2, w3, w2^w3, w0^w2, w1^w3, w0^w1^w2^w3;
    # b lies at sp..sp+32, a at sp+36..sp+68 and the saved r0 at sp+72. cl(9) forms the nine word products and
    # combines them into three 128-bit products in r0-r3, r4-r7 and r8-r11.
    head = 'push {r0,r4-r11,lr};'
    for p in (1, 2):
        head += (
            f'ldm r{p},{{r3,r4,r6,r7}};eor r5,r3,r4;eor r8,r6,r7;'
            f'eor r9,r3,r6;eor r10,r4,r7;eor r11,r9,r10;push {{r3-r11}};'
        )
    # r8-r11 ^= r0-r3; r8-r11 and r4-r7 are reduced to 64 bits; r4:r5 shifted up by 61 bits is xored into r0-r3,
    # which is reduced last. The four words r0, r1, r8, r9 go to out.
    asm += fn(
        'mul',
        head
        + cl(9)
        + ''.join(f'eor r{8+i},r{i};' for i in range(4))
        + red(8)
        + red(4)
        + 'eor r1,r1,r4,lsl #29;eor r2,r2,r4,lsr #3;eor r2,r2,r5,lsl #29;eor r3,r3,r5,lsr #3;'
        + red(0)
        + 'ldr r12,[sp,#72];add sp,#76;stm r12,{r0,r1,r8,r9};pop {r4-r11,pc}',
    )
    # kma(acc r0, a r1, b r2): acc ^= a*b for 64-bit a, b modulo x^64+x^4+x^3+x+1, by one level of Karatsuba.
    # The stack holds a0, a1, a0^a1, b0, b1, b0^b1 and the saved r0 at sp+24.
    asm += fn(
        'kma',
        'push {r0,r4-r11,lr};ldm r1,{r3,r4};eor r5,r3,r4;'
        'ldm r2,{r6,r7};eor r8,r6,r7;push {r3-r8};'
        + cl(3)
        + red(0)
        + 'ldr r12,[sp,#24];add sp,#28;ldm r12,{r2,r3};eor r0,r2;eor r1,r3;stm r12,{r0,r1};pop {r4-r11,pc}',
    )
    # pm2(out r0, table r1, x r2): out = xor over the 64 two-bit digits d_i of the 128-bit x of T[i][d_i], where
    # T[i][d] is the 16 bytes at r1 + 64 i + 16 d (1,024 bytes per word of x). Accumulator in r4-r7, entry in
    # r8-r11, the current word of x in r3, words left in lr.
    asm += fn(
        'pm2',
        'push {r4-r11,lr};mov r4,#0;mov r5,#0;mov r6,#0;mov r7,#0;mov lr,#4;1:ldr r3,[r2],#4;'
        + ''.join(
            f'ubfx r11,r3,#{2*i},#2;add r11,r1,r11,lsl #4;'
            + ''.join(f'ldr r{8+j},[r11,#{64*i+4*j}];' for j in range(4))
            + ''.join(f'eor r{4+j},r{8+j};' for j in range(4))
            for i in range(16)
        )
        + 'add r1,#1024;subs lr,#1;bne 1b;stm r0,{r4-r7};pop {r4-r11,pc}',
    )
    # x16(dst r0, src r1): xors the 64 bytes at r1 into the 64 bytes at r0.
    asm += fn(
        'x16',
        'push {r4-r9};'
        + ('ldm r0,{r2-r5};ldm r1!,{r6-r9};' 'eor r2,r6;eor r3,r7;eor r4,r8;eor r5,r9;stm r0!,{r2-r5};') * 4
        + 'pop {r4-r9};bx lr',
    )
    # g64(x r0, table r1): replaces the 64-bit x by the xor of the 8-byte table entries k for the set bits k of x,
    # four entries a turn. Accumulator in r0 (low) and r3 (high); r0 and the high word of x are pushed, and that
    # word is loaded into r2 from sp+4 after the first 32 bits. lr counts 16 turns.
    asm += fn(
        'g64',
        'push {r4-r11,lr};ldm r0,{r2,r3};push {r0,r3};mov r0,#0;mov r3,#0;mov lr,#16;1:ldm r1!,{r4-r11};'
        + ''.join(
            f'sbfx r12,r2,#{i},#1;and r{4+2*i},r12;and r{5+2*i},r12;' f'eor r0,r{4+2*i};eor r3,r{5+2*i};'
            for i in range(4)
        )
        + 'lsr r2,#4;subs lr,#1;tst lr,#7;bne 1b;ldr r2,[sp,#4];cmp lr,#0;bne 1b;'
        'pop {r1,r2};stm r1,{r0,r3};pop {r4-r11,pc}',
    )
    # zap(p r0, n r1): writes zeros to the n bytes at r0, 8 bytes at a time.
    return asm + fn('zap', 'mov r2,#0;mov r3,#0;1:strd r2,r3,[r0],#8;subs r1,#8;bgt 1b;bx lr')


# EP: 16 field elements; EP[i] is the product of BE[1], BE[2], BE[4], BE[8] for the bits 0, 1, 2, 3 set in i.
EP = [1]
for q in (1, 2, 4, 8):
    EP += [km(e, BE[q]) for e in EP]
# co(v): coordinates of v on EP. col(t): the columns co(t*e) for e in EP of the matrix of multiplication by t.
co, _ = inv(EP, 16)
col = lambda t: [co(km(t, e)) for e in EP]
# TW[j][r]: row r of the matrix of multiplication by BE[j], for j < 13; its 16 bits go four to a byte, into bits 4-7.
TW = [
    [sum(sum((c[4 * q + b] >> r & 1) << b for b in range(4)) << (8 * q + 4) for q in range(4)) for r in range(16)]
    for c in map(col, BE[:13])
]


def mat(x):
    """Returns, for each row r < 8, the columns b < 8 of the matrix of multiplication by cmb(BE, x) that are set."""
    c = col(cmb(BE, x))
    return [[b for b in range(8) if c[b] >> r & 1] for r in range(8)]


# Registers of the butterflies: Y holds the eight upper planes, X is the working set.
Y = ['r%d' % i for i in range(2, 10)]
X = ['r10', 'r11', 'r12', 'lr']


def loop(x, off, up, st, E):
    """Emits a pass of butterflies on eight planes st bytes apart, with twiddle t = cmb(BE, x).

    r0 points at the lower planes u and the upper planes v lie off bytes further. Each turn, from the label 1 to the
    end code E, loads v into Y = r2-r9 and xors into u the rows of t*v given by mat(x). With up set it also writes
    u + t*v + v over v; X = r10, r11, r12, lr then take two rows at a time (X[2+q] holds the new v), else four.
    If off is above 4000, r0 is moved by 4096 around the loads of v to keep the ldr offsets in range.
    """
    rows = mat(x)
    asm = (
        '1:'
        + 'add r0,#4096;' * (off > 4000)
        + ''.join(f'ldr {Y[q]},[r0,#{off%4096+st*q}];' for q in range(8))
        + 'sub r0,#4096;' * (off > 4000)
    )
    per = 2 if up else 4
    for row in range(0, 8, per):
        asm += ''.join(f'ldr {X[q]},[r0,#{st*(row+q)}];' for q in range(per))
        for q in range(per):
            asm += ''.join(f'eor {X[q]},{Y[z]};' for z in rows[row + q]) + (
                f'eor {X[2+q]},{X[q]},{Y[row+q]};' if up else ''
            )
        asm += ''.join(
            f'str {X[q]},[r0,#{st*(row+q)}];' + (f'str {X[2+q]},[r0,#{off+st*(row+q)}];' if up else '')
            for q in range(per)
        )
    return asm + E


# xor4(n), xor6(n): butterflies with twiddle 0, which xor the n bytes at r0 into the n bytes that follow them,
# 16 or 24 bytes a turn. xor4 keeps the end of the lower half in r6; xor6 needs r2-r12 and lr for data, so it
# stops when r0 is n bytes past the start saved at [sp].
xor4 = lambda n: (
    f'add r1,r0,#{n};mov r6,r1;1:ldm r0!,{{r2-r5}};ldm r1,{{r8-r11}};'
    f'eor r8,r2;eor r9,r3;eor r10,r4;eor r11,r5;stm r1!,{{r8-r11}};cmp r0,r6;bne 1b;'
)
xor6 = lambda n: (
    f'add r1,r0,#{n};1:ldm r0!,{{r2-r7}};ldm r1,{{r8-r12,lr}};'
    f'eor r8,r2;eor r9,r3;eor r10,r4;eor r11,r5;eor r12,r6;eor lr,r7;stm r1!,{{r8-r12,lr}};'
    f'ldr r2,[sp];sub r2,r0,r2;cmp r2,#{n};bne 1b;'
)


def ffts(NW, st, E, first, turns):
    """Emits fft0 and fft1, the layers 3, 2, 1, 0 of the butterflies on the blocks of one half.

    fft<h>(r0) saves r0 at [sp] and reloads it at each layer i. Blocks j run over [8h >> i, (8h+8) >> i); block j
    has halves of 64*NW << i bytes and twiddle cmb(BE, 2j). Block 0 uses first(n), the butterflies with twiddle 0
    on n bytes; the others use loop with the turn counter r1 set to turns(i). st is the distance between planes
    and E the code that ends a turn.
    """
    out = ''
    for half in (0, 1):
        body = 'push {r0,r4-r11,lr};'
        for layer in (3, 2, 1, 0):
            body += 'ldr r0,[sp];'
            for blk in range(half * 8 >> layer, half * 8 + 8 >> layer):
                if blk == 0:
                    body += first(64 * NW << layer)
                else:
                    # A pass leaves r0 at the upper half, so one more half-length reaches the next block.
                    body += (
                        (f'add r0,#{64*NW<<layer};' if blk > half * 8 >> layer else '')
                        + f'mov r1,#{turns(layer)};'
                        + loop(2 * blk, 64 * NW << layer, 1, st, E)
                    )
        out += fn('fft%d' % half, body + 'pop {r0,r4-r11,pc}')
    return out


def shifts(NW, st, E, n):
    """Emits sh<z><i> for z < 3 and i < n: a pass of loop without the upper output, which xors t*v into u.

    The twiddle is t = cmb(BE, 32*((2 << z) - 1) >> i) and v lies 64*NW << i bytes after u. The caller sets r0 to
    the data and r1 to the turn counter.
    """
    return ''.join(
        fn(
            f'sh{z}{i}',
            'push {r4-r11,lr};' + loop(32 * ((2 << z) - 1) >> i, 64 * NW << i, 0, st, E) + 'pop {r4-r11,pc}',
        )
        for z in range(3)
        for i in range(n)
    )


def sh_table(I):
    """Emits the read-only table SH of the addresses of sh<z><i>, for z < 3 and i in I, with z as the outer index."""
    return '.section .rodata.SH,"a"\n.align 2\n.global SH\nSH:\n' + ''.join(
        f'.word sh{z}{i}\n' for z in range(3) for i in I
    )


def e8(a, b):
    """Product of the bytes a and b in GF(2^8) modulo x^8+x^4+x^3+x+1 (283), the AES field."""
    prod = 0
    while b:
        if b & 1:
            prod ^= a
        b >>= 1
        a = a << 1 ^ (283 if a >> 7 else 0)
    return prod


def ef(a, j):
    """The byte a squared j times in the AES field, that is a^(2^j)."""
    for _ in range(j):
        a = e8(a, a)
    return a


# G: the powers 0..7 of the element 0x033ce8beddc8a656 of K.
# io maps a byte (bit i selects G[i]) into K, and bk maps back.
G = [1]
for i in range(7):
    G.append(km(G[-1], 0x033CE8BEDDC8A656))
io = lambda x: cmb(G, x)
bk, _ = inv(G, 8)
W = BE[8]
LC = [5, 254, 127, 90, 120, 89, 219, 110]


def tr(x):
    """Sum of x and its seven images under lfr(., 8), read back as a byte through bk."""
    acc = 0
    for k in range(8):
        acc ^= x
        x = lfr(x, 8)
    return bk(acc)


# tb[i]: tr of the basis element 1<<i.
# du inverts the map that sends 1<<b to the eight bytes tr((1<<b)*(1<<i)), i < 8, packed byte i at bit 8*i.
tb = [tr(1 << i) for i in range(64)]
du, _ = inv([sum(cmb(tb, km(1 << b, 1 << i)) << 8 * i for i in range(8)) for b in range(64)], 64)
# K formats 64-bit values as a C initializer; Lf formats 128-bit values as {low,high} pairs.
K = lambda v: '{' + ','.join(map(hex, v)) + '}'
Lf = lambda v: '{' + ','.join('{%s,%s}' % (hex(x & M64), hex(x >> 64)) for x in v) + '}'


# tables for the AES relation, with n interpolation points
def aes_tables(n, size=''):
    """C tables for the AES relation; n points go in PT, whose declared length is size (may be empty)."""
    return (
        'static const L TO[16]=%s,ZF[8]=%s,Z8[8]=%s,SQZ=%s;\n'
        'static const u64 SQX=%s,X8[8]=%s,DU[8]=%s,DA[8]=%s,DB[8]=%s,PT[%s]=%s;\n'
        'enum{OMG=%d};static const u8 FR[8][8]={%s};\n'
        % (
            Lf(G + [km(W, g) for g in G]),  # TO: G, then W times each element of G
            Lf(lfr(1 << 64, j) for j in range(8)),  # ZF[j] = lfr(2^64, j)
            Lf(lfr(1 << 64, 128 - 8 * j) for j in range(8)),  # Z8[j] = lfr(2^64, 128-8j)
            Lf([lfr(1 << 64, 127)])[1:-1],  # SQZ: one value, outer braces stripped
            hex(lfr(2, 63)),  # SQX
            K(lfr(2, 8 * j) for j in range(8)),  # X8[j] = lfr(2, 8j)
            K(du(1 << 8 * j) for j in range(8)),  # DU[j] = du(1<<8j)
            K(km(W, io(c)) for c in LC),  # DA: W times each LC byte in K
            K(io(ef(LC[(j + 1) % 8], 7)) ^ km(W, io(ef(LC[(j + 7) % 8], 1))) for j in range(8)),  # DB
            size,
            K(cmb(BE, j) for j in range(n)),  # PT: the n interpolation points
            bk(BE[1]),  # OMG: BE[1] as a byte
            ','.join(K(ef(1 << i, j) for i in range(8)) for j in range(8)),  # FR[j][i] = (1<<i)^(2^j)
        )
    )


# cvt(in,out): 16 planes x N nibbles -> N words of K; word = sum_i a eps_i u_i(X), deg(a eps_i) <= 60
def cvt(NW):  # returns the kernel and the multiplier a
    """Emit the kernel cvt and return (assembly, a).

    a is a random element of the kernel of the map k -> top three bits (>> 61) of EP[i] * x^k for all 16 i,
    so every a*EP[i] has degree at most 60. Among 3,000 tries, a minimizes a cost that charges each distinct
    coefficient mask needing an XOR (not 0 or one plane) and credits each zero mask.
    Per column (NW columns): r0 = input (+4 a column), the output pointer is saved on the stack (+64 a column),
    and the column counter is pushed after the saved r0, r1, so it lies just below them at [sp].
    """
    _, kbasis = inv([sum((km(e, 1 << k) >> 61) << 3 * i for i, e in enumerate(EP)) for k in range(64)], 0)
    rng = random.Random(1)
    accs = ['r1', 'r10', 'r11', 'r12', 'lr']  # accumulators for XORs of planes

    def plan(tg):
        # Greedy schedule that builds each mask in tg as an XOR of the planes in r2-r9 (mask bit i = r(2+i))
        # and of masks already in accumulators. Each round picks up to five accumulators in random order, gives each
        # a remaining mask made from the fewest sources, then pushes them.
        # Returns (cycle count, ops); ops holds instruction strings and lists of (register, mask) pushed.
        left = set(tg) - {0} - {1 << i for i in range(8)}
        held = [0] * 5
        ops = []
        cost = 0
        while left:
            used = []
            for d in rng.sample(range(5), min(5, len(left))):
                avail = [(1 << i, 'r%d' % (2 + i)) for i in range(8)] + [(v, accs[i]) for i, v in enumerate(held) if v]
                for k in (2, 3, 4, 5, 6):
                    found = [
                        (got, srcs)
                        for srcs in itertools.combinations(avail, k)
                        for got in [eval('^'.join(str(v[0]) for v in srcs))]
                        if got in left
                    ]
                    if found:
                        break
                got, srcs = rng.choice(found)
                # put the destination register first, if it is a source
                srcs = sorted(srcs, key=lambda v: v[1] != accs[d])
                ops.append(
                    f'eor {accs[d]},{srcs[0][1]},{srcs[1][1]};' + ''.join(f'eor {accs[d]},{v[1]};' for v in srcs[2:])
                )
                cost += k - 1
                held[d] = got
                left.remove(got)
                used.append(d)
            # ascending index is ascending register number, the order push stores them
            used.sort()
            ops.append([(accs[d], held[d]) for d in used])
            cost += 1 + len(used)
        return cost, ops

    # masks(a, hf)[b]: byte whose bit i is bit b of a * EP[8*hf+i], for b < 61
    masks = lambda a, hf: [sum((km(a, EP[8 * hf + i]) >> b & 1) << i for i in range(8)) for b in range(61)]
    a = min(
        (cmb(kbasis, rng.randrange(1, 1 << len(kbasis))) for _ in range(3000)),
        key=lambda a: sum(
            2.4 * len(set(m) - {0} - {1 << i for i in range(8)}) - 2 * m.count(0) for m in (masks(a, 0), masks(a, 1))
        ),
    )
    # stack: saved r0 (in), r1 (out), r4-r11, lr, then the column counter
    code = 'push {r0,r1,r4-r11,lr};mov r2,#%d;push {r2};1:' % NW
    # slot[half][mask]: bytes pushed (depth) when the mask's stack slot was the top, counted after the counter
    slot = [{}, {}]
    depth = 0
    for half in (0, 1):
        # planes 8*half .. 8*half+7 of this column into r2-r9
        code += ''.join(f'ldr r{2+i},[r0,#{32*NW*half+4*NW*i}];' for i in range(8))
        for x in min((plan(masks(a, half)) for _ in range(12)), key=lambda x: x[0])[1]:
            if type(x) == str:
                code += x
            else:
                code += 'push {%s};' % ','.join(r for r, v in x)
                depth += 4 * len(x)
                for i, (reg, val) in enumerate(x):
                    slot[half][val] = depth - 4 * i
    # 64 bytes of scratch at sp: eight words at sp+0 and eight at sp+32; nibble-bit masks in r10-r12
    depth += 64
    code += 'sub sp,#64;mov r10,#0x11111111;mov r11,#0x33333333;mov r12,#0x77777777;'
    both = masks(a, 0), masks(a, 1)
    # address of mask v of half hf: its pushed slot, or the input plane if it is a single plane
    addr = lambda hf, v: (
        f'[sp,#{depth-slot[hf][v]}]' if v in slot[hf] else f'[r0,#{32*NW*hf+4*NW*(v.bit_length()-1)}]'
    )
    # Group g covers coefficient bits 4g..4g+3 (only bit 60 for g = 15). Sub-bit s goes to word (s = 0) or r(2+s),
    # as the XOR of the masks of both halves. Word alternates r1 (even g) and r2 (odd g).
    for g in range(16):
        loads = eors = ''
        carry, prev_carry = ('r9', 'lr') if g & 1 else ('lr', 'r9')
        tmp = ['r6', 'r7', 'r8', carry]
        word = 'r2' if g & 1 else 'r1'
        nsub = 1 if g == 15 else 4
        for s in range(nsub):
            val = [(half, both[half][4 * g + s]) for half in (0, 1) if both[half][4 * g + s]]
            reg = word if s == 0 else f'r{2+s}'
            if not val:
                eors += f'mov {reg},#0;'
                continue
            loads += f'ldr {reg},{addr(*val[0])};'
            if val[1:]:
                loads += f'ldr {tmp[s]},{addr(*val[1])};'
                eors += f'eor {reg},{tmp[s]};'
        code += loads + eors
        if nsub > 1:
            # carry: the bits of each nibble of r3, r4, r5 that the shifts by 1, 2, 3 move past the nibble's top.
            # word ^= r3<<1 ^ r4<<2 ^ r5<<3 ^ carry<<4; carry is also added into the next group's word.
            code += (
                f'and {carry},r10,r3,lsr #3;and r6,r11,r4,lsr #2;eor {carry},r6;'
                f'and r6,r12,r5,lsr #1;eor {carry},r6;'
                f'eor {word},{word},r3,lsl #1;eor {word},{word},r4,lsl #2;eor {word},{word},r5,lsl #3;'
                f'eor {word},{word},{carry},lsl #4;'
            )
        if g:
            code += f'eor {word},{prev_carry};'
        if g & 1:
            # swap nibbles between r1 and r2 (odd nibbles of r1 with even nibbles of r2); store the pair
            code += (
                f'eor r6,r2,r1,lsr #4;and r6,#0x0f0f0f0f;eor r2,r6;eor r1,r1,r6,lsl #4;'
                f'str r1,[sp,#{g//2*4}];str r2,[sp,#{32+g//2*4}];'
            )
    # r1 = output pointer, saved above the counter
    code += f'ldr r1,[sp,#{depth+8}];'
    # Transpose the scratch: pop eight words, swap bytes within word pairs, then halfwords across pairs,
    # and store eight 64-bit K words (64 bytes) to the output.
    for p in (0, 1):
        code += 'pop {r2-r9};'
        for q in (2, 4, 6, 8):
            code += f'eor r10,r{q+1},r{q},lsr #8;and r10,#0x00ff00ff;eor r{q+1},r10;eor r{q},r{q},r10,lsl #8;'
        code += (
            'pkhbt r10,r2,r4,lsl #16;pkhtb r4,r4,r2,asr #16;pkhbt r11,r3,r5,lsl #16;pkhtb r5,r5,r3,asr #16;'
            'pkhbt r2,r6,r8,lsl #16;pkhtb r8,r8,r6,asr #16;pkhbt r3,r7,r9,lsl #16;pkhtb r9,r9,r7,asr #16;'
        )
        for m, (x, y) in enumerate(((10, 2), (11, 3), (4, 8), (5, 9))):
            code += f'str r{x},[r1,#{16*m+8*p}];str r{y},[r1,#{16*m+8*p+4}];'
    # drop the pushed masks, advance in by 4 and out by 64, count down the columns
    return (
        fn(
            'cvt',
            code + f'ldr r2,[sp,#{depth-64}];add r1,#64;add r0,#4;add sp,#{depth-64};'
            f'subs r2,#1;str r2,[sp];str r1,[sp,#8];bne 1b;'
            f'add sp,#12;pop {{r4-r11,pc}}',
        ),
        a,
    )


if __name__ == '__main__':
    # NW: field words per column divided by 8 (3 for 24, 4 for 32). E ends a turn of the butterfly loop:
    # next word, count down r1, and after every fourth turn step to the next block.
    NW = int(sys.argv[1]) // 8
    E = 'add r0,#4;subs r1,#1;tst r1,#3;bne 1b;' + (
        'add r0,#84;subs r1,#1;bpl 1b;' if NW == 3 else 'add r0,#112;cmp r1,#0;bne 1b;'
    )
    # hc reads hi from the stack: with WHOLE, length | flags << 8; otherwise length 64, flags 27
    o = (
        HEAD
        + hc('.ifdef WHOLE;' + WHOLE + '.else;ldr r9,[sp,#124];bic r9,#0x80000000;' 'mov r10,#64;mov r11,#27;.endif;')
        + (bfm(3, lambda p, j: 12 * p + 4 * j) if NW == 3 else bfm4())
        + common(NW)
    )
    b, a = cvt(NW)
    o += (
        ffts(NW, 4 * NW, E, xor6 if NW == 3 else xor4, lambda i: (8 << i) - (NW == 3))
        + shifts(NW, 4 * NW, E, 5)
        + b
        + sh_table(range(5))
    )
    open('kernels%d.s' % (8 * NW), 'w').write(o)
    # FW[i] = a * EP[i//4] * x^(i%4); INV is its inverse on the 64 basis elements
    FW = [km(km(a, EP[i // 4]), 1 << i % 4) for i in range(64)]
    iv, _ = inv(FW, 64)
    open('tables%d.h' % (8 * NW), 'w').write(
        (
            '// written by kernels.py\n'
            'static const u32 TW[][16]={%s\n'
            '#ifdef LONG_CODE /* more than 4,096 columns */\n'
            ',%s\n'
            '#endif\n'
            '};\n'
            'static const u64 INV[64]={%s};\n'
            '#ifndef ARM\n'
            'static const u64 FW[64]={%s};\n'
            '#endif\n'
        )
        % (
            ','.join('{' + ','.join(map(hex, r)) + '}' for r in TW[:12]),
            '{' + ','.join(map(hex, TW[12])) + '}',
            ','.join(hex(iv(1 << i)) for i in range(64)),
            ','.join(map(hex, FW)),
        )
        + aes_tables(8 * NW - 16)
    )
