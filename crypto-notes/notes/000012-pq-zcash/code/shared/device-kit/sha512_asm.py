# Writes sha512.s, which defines sha512_block, the SHA-512 compression for Cortex-M4. Run it as 'python3
# sha512_asm.py' in this folder; it reads the round constants from sha2_k.h.
#
# A 64-bit word is a pair of registers (high, low), and in memory it is two 32-bit words, high first.
# On entry r0 points at the output state, r1 at the input state (eight words) and r2 at the 128-byte block.
# The schedule goes onto the stack with the round constants added: 80 words from sp to sp + 640,
# with the saved r0 and r1 at sp + 640 and sp + 644.
# In the rounds c, d, g and h wait in FPU registers d0 to d3; a, b, e and f, and b ^ c, stay in core registers.
import re

# The 64-bit constants of sha2_k.h, each as (high, low) hex strings of eight digits.
K = re.findall(r'0x(\w{8})(\w{8})', open('sha2_k.h').read())

# a += b on register pairs: adds on the low halves, then adc on the high halves.
add = lambda a, b: ['adds %s,%s' % (a[1], b[1]), 'adc %s,%s' % (a[0], b[0])]

# The instruction m on each half: d = a m b.
both = lambda m, d, a, b: ['%s %s,%s,%s' % (m, d[i], a[i], b[i]) for i in (0, 1)]


def sigma(d, x, rot, shift=None):
    """Instructions that set the pair d to the XOR of x rotated right by each amount in rot, and of x shifted
    right by shift if it is given. The parts of each half are joined with eor, one shifted operand each.
    d must not share a register with x, since the high half of d is written before the low half is made."""
    code = []
    for half in (0, 1):  # half i of a right rotation by r takes x[i] >> r and the other half << 32 - r
        terms = []
        for amount in rot:
            # past 32 the two halves trade places
            source = half ^ (amount > 32)
            terms += [(x[source], 'lsr', amount % 32), (x[1 - source], 'lsl', 32 - amount % 32)]
        if shift:
            # the low half of x >> shift also takes the high half << 32 - shift
            terms += [(x[half], 'lsr', shift)] + [(x[0], 'lsl', 32 - shift)] * half
        code += ['%s %s,%s,#%d' % (terms[0][1], d[half], terms[0][0], terms[0][2])] + [
            'eor %s,%s,%s,%s #%d' % (d[half], d[half], *term) for term in terms[1:]
        ]
    return code


# The seven register pairs: (r0,r1), (r2,r3), ..., (r10,r11), (r12,lr).
R = [('r%d' % i, 'r%d' % (i + 1)) for i in range(0, 12, 2)] + [('r12', 'lr')]

# Moves between a pair and FPU register dN: get reads it, put writes it.
get = lambda p, d: 'vmov %s,%s,d%d' % (*p, d)
put = lambda d, p: 'vmov d%d,%s,%s' % (d, *p)

# Load and store the pair p at byte offset n from the base register b, high half first.
ld = lambda p, b, n: ['ldr %s,[%s,#%d]' % (p[i], b, n + 4 * i) for i in (0, 1)]
st = lambda p, b, n: ['str %s,[%s,#%d]' % (p[i], b, n + 4 * i) for i in (0, 1)]

# Save r0 (output) and r1 (input state) below the callee-saved registers, make room for 80 words,
# and copy the block's 16 words to the bottom of it.
o = ['push {r0,r1,r4-r11,lr}', 'sub sp,#640', 'mov r12,sp'] + ['ldm r2!,{r3-r10}', 'stm r12!,{r3-r10}'] * 4

# schedule: r12 points at word t - 16, lr at its constant
# w16, w15, w2 and w1 hold words t - 16, t - 15, t - 2 and t - 1; t is scratch and u takes a constant.
w16, w15, w2, w1, t, u = R[:6]
o += ['mov r12,sp', 'ldr lr,=sha512_k'] + ld(w16, 'sp', 0) + ld(w2, 'sp', 112) + ld(w1, 'sp', 120) + ['1:']
for i in range(4):
    # Word t = sigma1(w[t-2]) + w[t-7] + sigma0(w[t-15]) + w[t-16] lands at slot t (offset 128 from word t - 16),
    # and word t - 16 is replaced by itself plus its constant.
    o += (
        ld(u, 'lr', 8 * i)  # constant of word t - 16
        + ld(t, 'r12', 8 * i + 72)  # word t - 7
        + ld(w15, 'r12', 8 * i + 8)  # word t - 15
        + add(u, w16)
        + add(w16, t)
        + sigma(t, w15, (1, 8), 7)
        + add(w16, t)
        + sigma(t, w2, (19, 61), 6)
        + add(w16, t)
    )
    # The four names shift by one word; after four steps they are back on their first registers.
    o += st(u, 'r12', 8 * i) + st(w16, 'r12', 8 * i + 128)
    w16, w15, w2, w1 = w15, w2, w1, w16
# Four words a pass, until r12 reaches sp + 512 (word 64).
o += ['add lr,#32', 'add r12,#32', 'sub %s,r12,#512' % t[0], 'cmp sp,%s' % t[0], 'bne 1b']
# Add the constants to the last 16 words, two words at a time.
o += (['ldm r12,{r0-r3}', 'ldm lr!,{r4-r7}'] + add(R[0], R[2]) + add(R[1], R[3]) + ['stm r12!,{r0-r3}']) * 8

# rounds: sp runs along the schedule
# s8 keeps the end of the schedule. d0, d1 take c and d of the input state, d2, d3 take g and h;
# a, b, e and f go into core registers, and x holds b ^ c. h and t are loaded in each round.
a, b, x, e, f, h, t = R
o += (
    [
        'vmov s8,r12',
        'ldr r12,[sp,#644]',
        'add lr,r12,#16',
        'vldm lr,{d0,d1}',
        'add lr,#32',
        'vldm lr,{d2,d3}',
        'ldm r12,{r0-r5}',
    ]
    + both('eor', x, x, b)
    + ['add r12,#32', 'ldm r12,{r6-r9}', '2:']
)
for i in range(10):
    c, d = i & 1, 1 - (i & 1)  # d0, d1 hold c and d, and d2, d3 hold g and h, in turn
    # h += Ch(e, f, g) = (f & e) ^ (g & ~e); f's FPU slot becomes the next round's g.
    o += (
        [get(t, 2 + c), get(h, 2 + d), put(2 + d, f)]
        + both('and', f, f, e)
        + both('bic', t, t, e)
        + both('eor', f, f, t)
        + add(h, f)
    )
    # h += w + k and Sigma1(e), which makes T1; the new e = d + T1 goes into f, and b takes d's slot as the next c.
    o += (
        ['ldrd %s,%s,[sp],#8' % t]
        + add(h, t)
        + sigma(t, e, (14, 18, 41))
        + add(h, t)
        + [get(f, d), put(d, b)]
        + add(f, h)
    )
    # h += Sigma0(a) and Maj(a, b, c) = b ^ ((b ^ c) & (a ^ b)), which makes the new a; a ^ b is the next b ^ c.
    o += (
        sigma(t, a, (28, 34, 39))
        + add(h, t)
        + both('eor', t, a, b)
        + both('and', x, x, t)
        + both('eor', x, x, b)
        + add(h, x)
    )
    a, b, x, h, t, e, f = h, a, t, x, b, f, e
# Ten rounds bring every name back to its register pair.
assert [a, b, x, e, f, h, t] == R

# After 80 rounds d0 to d3 hold c, d, g and h. r12 takes the output pointer and lr the input state.
# c and d come into r4-r5 and r10-r11; e and f move to d0, d1 to free r6-r9 for loading.
o += ['vmov r12,s8', 'cmp sp,r12', 'bne 2b', 'pop {r12,lr}', get(x, 0), get(h, 1), 'vmov d0,r6,r7', 'vmov d1,r8,r9']
# Add input words 0 to 3 to a, b, c and d, and store them.
for p in (a, b, x, h):
    o += ['ldrd r6,r7,[lr],#8'] + add(p, R[3])
# Then e, f, g and h come into r0-r7 from d0 to d3, take input words 4 to 7, and are stored.
o += ['stm r12!,{r0-r5,r10,r11}'] + [get(R[i], i) for i in range(4)]
for p in R[:4]:
    o += ['ldrd r8,r9,[lr],#8'] + add(p, R[4])
# The constant table, each word as .word high,low.
o += ['stm r12,{r0-r7}', 'pop {r4-r11,pc}', '.ltorg', '.section .rodata.sha512_k,"a"', '.align 2', 'sha512_k:'] + [
    '.word 0x%s,0x%s' % k for k in K
]
open('sha512.s', 'w').write(
    '\n'.join(
        [
            '// written by sha512_asm.py',
            '.syntax unified',
            '.thumb',
            '.fpu fpv4-sp-d16',
            '.section .text.sha512_block,"ax"',
            '.global sha512_block',
            '.type sha512_block,%function',
            '.thumb_func',
            '.align 2',
            'sha512_block:',
        ]
        + o
    )
    + '\n'
)
