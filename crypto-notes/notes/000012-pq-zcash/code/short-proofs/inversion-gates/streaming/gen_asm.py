"""Write the Thumb-2 assembly of the device kernels cmp, xof, uh3, uh2, tb and outw to standard output.

Usage: gen_asm.py core|fpu.  Only the first letter of the argument is read: an argument starting with 'f'
selects fpu mode, anything else core mode.  The mode decides where v8..v11 and the message live: on the
stack (core) or in the FPU registers s0..s19 (fpu).

- cmp: the BLAKE3 compression function, 7 rounds.
- xof: the keyed BLAKE3 XOF block of the empty message.
- uh3, uh2: one Horner chain of a linear hash over GF(2^8)[z]/(f), f = z^32+z^15+z^5+3, with table lookups.
- tb: extends a table by XOR with one row.
- outw: copies words from TB+384 to the address 0x40000004.

Within the hash, r0..r7 hold v0..v7 and r8..r11 hold v12..v15. The rotations of the G function are folded into
the next use: a register holds the value before its last rotation, and the next instruction to read it applies
that rotation through its shifted operand (',ror #n'). The c words v8..v11 occupy r12 (cmp) or the pair r12,
lr (xof) while in use.
"""

import sys

# True in fpu mode.
F = sys.argv[1][0] == 'f'
# BLAKE3 IV words 0..3; they are also the initial v8..v11.
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]
# Message word permutation applied after each round.
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
# State indices (a, b, c, d) of the eight G calls of a round: four columns, then four diagonals.
GI = [
    (0, 4, 8, 12),
    (1, 5, 9, 13),
    (2, 6, 10, 14),
    (3, 7, 11, 15),
    (0, 5, 10, 15),
    (1, 6, 11, 12),
    (2, 7, 8, 13),
    (3, 4, 9, 14),
]
# Register of each state word held in a core register: v0..v7 in r0..r7, v12..v15 in r8..r11.
R = {i: 'r%d' % i for i in range(8)}
R.update({12 + i: 'r%d' % (8 + i) for i in range(4)})
# Load register r from slot number i, or store it there: FPU register s<i> in fpu mode,
# the stack word at sp+4*i in core mode.
ld = lambda r, i: 'vmov %s,s%d' % (r, i) if F else 'ldr %s,[sp,#%d]' % (r, 4 * i)
st = lambda r, i: 'vmov s%d,%s' % (i, r) if F else 'str %s,[sp,#%d]' % (r, 4 * i)


def body():
    """Emit the 7 rounds of the BLAKE3 compression function used by cmp.

    v0..v7 and v12..v15 are in the registers of R.  Message word i is in slot i (slots 0..15) and is
    loaded into lr just before it is added.  The c word of the current G is in r12; the other c words are
    in slots 16..19 (v8 in slot 16, ..., v11 in slot 19).  In the first column step r12 is loaded with
    the IV instead, since v8..v11 start as IV.

    rot[i] is the rotation pending in the register of v_i; src(i) is the operand that reads v_i with that
    rotation applied.

    Returns the instructions as one string, and the index (8..11) of the v word left in r12.
    """
    # Entries are (text, destination, sources); only the text is used.
    out = []
    rot = {i: 0 for i in R}
    # Index of the c word held in r12, None before the first load.
    cur = None
    # msg[j] is the slot of the message word used at position j of this round.
    msg = list(range(16))
    src = lambda i: R[i] + (',ror #%d' % rot[i] if rot[i] else '')
    for rnd in range(7):
        for half in (0, 4):
            # The G whose c word is already in r12 goes first, which saves a store and a load.
            order = list(range(half, half + 4))
            order.sort(key=lambda g: GI[g][2] != cur)
            for g in order:
                a, b, c, d = GI[g]
                if c != cur:
                    # Save the old c word to its slot and bring in the new one.
                    if cur:
                        out.append((st('r12', 8 + cur), cur, ['r12']))
                    if rnd == half == 0:
                        out += [('movw r12,#%d\nmovt r12,#%d' % (IV[g] & 65535, IV[g] >> 16), 'r12', [])]
                    else:
                        out.append((ld('r12', 8 + c), 'r12', [c]))
                    cur = c
                # Two halves of G: rotations 16, 12, then 8, 7.  Each rotation is left pending in rot.
                for k, (rot_d, rot_b) in enumerate(((16, 12), (8, 7))):
                    ra, rb, rd = R[a], R[b], R[d]
                    out += [
                        (ld('lr', msg[2 * g + k]), 'lr', []),
                        # a += b + m
                        ('add %s,%s,%s' % (ra, ra, src(b)), ra, [ra, rb]),
                        ('add %s,lr' % ra, ra, [ra, 'lr']),
                        # d ^= a, rotation rot_d pending
                        ('eor %s,%s,%s' % (rd, ra, src(d)), rd, [ra, rd]),
                    ]
                    rot[d] = rot_d
                    # c += d; b ^= c, rotation rot_b pending
                    out += [
                        ('add r12,r12,%s' % src(d), 'r12', ['r12', rd]),
                        ('eor %s,r12,%s' % (rb, src(b)), rb, [rb, 'r12']),
                    ]
                    rot[b] = rot_b
        msg = [msg[i] for i in PERM]
    return '\n'.join(entry[0] for entry in out), cur


# Header of a global Thumb function called n.
fn = lambda n: print('.global %s\n.type %s,%%function\n.thumb_func\n%s:' % (n, n, n))
print('.syntax unified\n.thumb\n.text')
# Offset from sp of the saved r0 in cmp: above the 16 message words and v8..v11 in core mode.
N = 0 if F else 80
# Copy the 16 message words at the pointer register r into slots 0..15.  In core mode, first reserve 16 bytes
# for v8..v11 (slots 16..19), then push words 8..15 and words 0..7; r ends where it started.
cp = lambda r: (
    'vldm %s,{s0-s15}' % r
    if F
    else (
        'sub sp,#16\n'
        'add %s,#32\n'
        'ldm %s,{r4-r11}\n'  # message words 8..15
        'push {r4-r11}\n'
        'ldmdb %s!,{r4-r11}\n'  # message words 0..7
        'push {r4-r11}'
    )
    % (r, r, r)
)
# cmp: BLAKE3 compression.
# In: r0 = output buffer, whose words 8..11 hold v12..v15; r1 = chaining value (8 words, v0..v7);
# r2 = message block (16 words); r3 = flag.
# Out: words 0..7 at r0 get v[i]^v[i+8]; if r3 is nonzero, words 8..15 get v8..v15 as they are.
# Stack (core): sp+0..63 message, sp+64..79 v8..v11, sp+80 saved r0, sp+84 saved r3, then r4..r11, lr.
# Stack (fpu): message in s0..s15, v8..v11 in s16..s19, sp+0 saved r0, sp+4 saved r3.
fn('cmp')
b, c = body()
print(
    'push {r0,r3-r11,lr}\n' + cp('r2') + '\nadd r0,#32\n'
    'ldm r0,{r8-r11}\n'  # v12..v15
    'ldm r1,{r0-r7}\n' + b + '\n' + st('r12', 8 + c) + '\neor r%d,r12' % (c - 8)  # v0..v7 = chaining value
)
# v0..v3 ^= v8..v11 (the word left in r12 is done above).  Then apply the pending rotations:
# v12..v15 (r8..r11) owe 8, v4..v7 owe 7, and v4..v7 ^= v12..v15.
for i in range(4):
    if i + 8 != c:
        print(ld('r12', 16 + i) + '\neor r%d,r12' % i)
    print('ror r%d,#8\neor r%d,r%d,r%d,ror #7' % (8 + i, 4 + i, 8 + i, 4 + i))
# lr = saved r0 (output), r12 = saved r3 (flag); when the flag is set, also store v8..v15.
print(
    ('ldrd lr,r12,[sp,#%d]\n' 'stm lr!,{r0-r7}\n' 'cmp r12,#0\n' 'beq 1f') % N,
    *[ld('r%d' % i, 16 + i) for i in range(4)],
    ('stm lr,{r0-r3,r8-r11}\n' '1:add sp,#%d\n' 'pop {r4-r11,pc}') % (N + 8),
    sep='\n',
)
# xof(out,key,ctr): keyed BLAKE3 XOF block of the empty message; v8,v9 / v10,v11 alternate between r12,lr and
# the stack (s0..s3 in fpu mode).
# In: r0 = out (16 words), r1 = key (8 words), r2 = counter.  v12 = counter, v13 = 0, block length v14 = 0,
# flags v15 = 27 (CHUNK_START, CHUNK_END, ROOT, KEYED_HASH).  The message is zero, so G adds no message words.
# Out: words 0..7 = v[i]^v[i+8], words 8..15 = v[8+i]^key[i].
# Stack: sp+0..15 v8..v11 (pair p at sp+8*p), sp+16 saved r0, sp+20 saved r1, then r4..r11, lr.
fn('xof')
print(
    'push {r0,r1,r4-r11,lr}\n'
    'sub sp,#16\n'
    'mov r8,r2\n'
    'ldm r1,{r0-r7}\n'
    'mov r9,#0\n'
    'mov r10,#0\n'
    'mov r11,#27'
)
rot = {i: 0 for i in R}
s = lambda i: R[i] + (',ror #%d' % rot[i] if rot[i] else '')
# Pair index (0: v8,v9; 1: v10,v11) held in r12, lr.
cur = None
# Store or load pair number p from r12, lr.
sv = lambda p: 'vmov s%d,s%d,r12,lr' % (2 * p, 2 * p + 1) if F else 'strd r12,lr,[sp,#%d]' % (8 * p)
lv = lambda p: 'vmov r12,lr,s%d,s%d' % (2 * p, 2 * p + 1) if F else 'ldrd r12,lr,[sp,#%d]' % (8 * p)
for r in range(7):
    for g in range(8):
        a, b, c, d = GI[g]
        p = (c - 8) >> 1
        if p != cur:
            if cur != None:
                print(sv(cur))
            # First use of each pair: load the IV words instead.
            if r == 0 and g < 4:
                for q, n in ((0, 'r12'), (1, 'lr')):
                    print('movw %s,#%d\nmovt %s,#%d' % (n, IV[2 * p + q] & 65535, n, IV[2 * p + q] >> 16))
            else:
                print(lv(p))
            cur = p
        # Register of the c word: r12 for v8, v10, lr for v9, v11.
        Cc = ['r12', 'lr'][c & 1]
        # G without message words; rotations are left pending in rot.
        for x, y in ((16, 12), (8, 7)):
            print('add %s,%s,%s\neor %s,%s,%s' % (R[a], R[a], s(b), R[d], R[a], s(d)))
            rot[d] = x
            print('add %s,%s,%s\neor %s,%s,%s' % (Cc, Cc, s(d), R[b], Cc, s(b)))
            rot[b] = y
# The last G leaves v8, v9 in r12, lr.  v0..v3 ^= v8..v11, and v8..v11 are left at sp+0..15.
print('eor r0,r12\neor r1,lr\nstrd r12,lr,[sp]\n' + lv(1) + '\neor r2,r12\neor r3,lr')
if F:
    print('strd r12,lr,[sp,#8]')
# Pending rotations: 8 on v12..v15, 7 on v4..v7; and v4..v7 ^= v12..v15.
for i in range(4):
    print('ror r%d,#8\neor r%d,r%d,r%d,ror #7' % (8 + i, 4 + i, 8 + i, 4 + i))
# Store words 0..7, then load the key into r0..r7 for words 8..15.
print('ldrd r12,lr,[sp,#16]\nstm r12!,{r0-r7}\nldm lr,{r0-r7}')
for i in range(4):
    print('eor r%d,r%d' % (4 + i, 8 + i))
# r8..r11 = v8..v11 from the stack.
print('pop {r8-r11}')
for i in range(4):
    print('eor r%d,r%d' % (i, 8 + i))
print('stm r12,{r0-r7}\nadd sp,#8\npop {r4-r11,pc}')
# uhN(acc,idx,T): one Horner chain, steps x (7 times) and xz; f=z^32+z^15+z^5+3
# The accumulator is a polynomial of degree < 32 in z with coefficients in GF(2^8) = GF(2)[x]/(x^8+x^4+x^3+x+1),
# stored bit-sliced in r4..r11: plane j holds bit j of the 32 coefficients, bit k for z^k.
# In: r0 = acc (8 words, output only; the chain starts from zero), r1 = idx (index bytes, read forward),
# r2 = T.  Each pass multiplies by z, then does 8 steps of: multiply by x, XOR in N table entries.
# Each entry is the 8 words at T+8*byte, XORed into planes 0..7.  A pass reads 8*N bytes; the chain runs until
# 136*N bytes are read (17 passes).
# Stack: sp+0 saved r0 (acc), sp+4 end of idx, then r4..r11, lr.  r0, r3, r12 and lr are scratch in the loop.
for nt in (3, 2):
    fn('uh%d' % nt)
    print(
        'add r3,r1,#%d\npush {r0,r3-r11,lr}' % (136 * nt),
        *['mov r%d,#0' % i for i in range(4, 12)],
        # Loop top; r0 = bits 15, 5 and 0 for the reduction, lr = plane 7 before it is overwritten.
        '1:movw r0,#0x8021\nmov lr,r4',
        sep='\n',
    )
    # A[j] is the register of plane j at the loop top: r5..r11, r4.
    A = ['r%d' % (4 + (i + 1) % 8) for i in range(8)]
    # Multiply by z: shift each plane left by 1.  The coefficient c leaving at z^32 is reduced by
    # z^32 = z^15+z^5+3 with 3 = x+1: each plane's top bit goes to bits 15, 5, 0 of the same plane (c times
    # z^15+z^5+1), and to bit 0 of the next plane (c times x).  Plane 7's top bit wraps by x^8 = x^4+x^3+x+1
    # into planes 0, 1, 3, 4.  Planes are done from 7 down so each reads the old top bit of the plane below.
    for i in range(7, -1, -1):
        print(
            ('and r3,r0,%s,asr #31\n' 'eor %s,r3,%s,lsl #1\n' 'eor %s,%s,%s,lsr #31')
            % (A[i], A[i], A[i], A[i], A[i], A[i - 1] if i else 'lr')
        )
        if i in (1, 3, 4):
            print('eor %s,%s,lr,lsr #31' % (A[i], A[i]))
    for b in range(8):
        # Multiply by x: renumber the planes so plane 7 becomes plane 0, then XOR it into planes 1, 3, 4.
        # After 8 steps the numbering is back to that of the loop top.
        A = A[-1:] + A[:-1]
        for i in (1, 3, 4):
            print('eor %s,%s' % (A[i], A[0]))
        for j in range(nt):
            print(
                (
                    'ldrb r12,[r1],#1\n'  # next index byte
                    'add r12,r2,r12,lsl #3\n'  # entry at T+8*byte
                    'ldm r12!,{r0,r3,lr}\n'
                    'eor %s,r0\n'
                    'eor %s,r3\n'
                    'eor %s,lr\n'
                    'ldrd r0,r3,[r12],#8\n'
                    'eor %s,r0\n'
                    'eor %s,r3\n'
                    'ldm r12,{r0,r3,r12}\n'
                    'eor %s,r0\n'
                    'eor %s,r3\n'
                    'eor %s,r12'
                )
                % tuple(A)
            )
    # Loop until idx reaches its end, then store planes 0..7 (r5..r11, r4) to acc.
    print(
        'ldr r3,[sp,#4]\n'
        'cmp r1,r3\n'
        'bne 1b\n'
        'pop {r0,r3}\n'
        'stm r0!,{r5-r11}\n'
        'str r4,[r0]\n'
        'pop {r4-r11,pc}'
    )
# tb(T,row,n): T[n+e]=T[e]^row, e<n
# Entries are 8 words (32 bytes).  r0 = T, r1 = row, r2 = n.  row is held in r4..r11.  T[n] is written as row
# itself (equal to T[0]^row when T[0] is zero); the loop then reads T[1..n-1] through r0 and writes
# T[n+1..2n-1] through r1, half an entry at a time.  sp+0 holds &T[n], where the loop stops.
fn('tb')
print(
    'push {r4-r11,lr}\n'
    'ldm r1,{r4-r11}\n'
    'add r1,r0,r2,lsl #5\n'
    'push {r1}\n'
    'stm r1!,{r4-r11}\n'
    'add r0,#32\n'
    'b 2f\n'
    '1:'
)
for h in (4, 8):
    print(
        (
            'ldm r0!,{r2,r3,r12,lr}\n'
            'eor r2,r%d\n'
            'eor r3,r%d\n'
            'eor r12,r%d\n'
            'eor lr,r%d\n'
            'stm r1!,{r2,r3,r12,lr}'
        )
        % (h, h + 1, h + 2, h + 3)
    )
print('2:ldr r2,[sp]\ncmp r0,r2\nbne 1b\npop {r1,r4-r11,pc}')
# Two undefined instructions after tb.
print('udf #0\nudf #0')
# outw: writes up to r0 words from TB+384 to the address 0x40000004.  Each word is read twice, through r1 and r2;
# the copy stops early if the two reads differ or if the pointer passes TB+776 after a read.
fn('outw')
print('''push {r4,r5,lr}
ldr r1,=TB+384
ldr r2,=TB+384
ldr r4,=TB+776
ldr r5,=0x40000004
1:ldr r3,[r1],#4
ldr r12,[r2],#4
cmp r3,r12
bne 2f
cmp r2,r4
bhi 2f
str r3,[r5]
subs r0,#1
bgt 1b
2:pop {r4,r5,pc}''')
