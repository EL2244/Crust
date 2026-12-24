"""Writes mac_asm.s, the Thumb-2 kernels of mac.h, for the Cortex-M4.

Run as `python3 mac_asm.py`; the file mac_asm.s is written in the current directory.

Each kernel adds a[.] v[i] / 2^32 to sum[i] for i = n, n + 1, ..., where a[.] are the three-byte candidates that
RejNTTPoly of FIPS 204 reads (top bit masked, candidates from q up skipped). A product goes through a signed
Montgomery reduction with q = 8380417. Two candidates are taken at a time while both are below q, and one at a
time otherwise. The kernels are mac_into24 (three-byte sum, 32-bit v), mac_from24 (32-bit sum, three-byte v)
and mac_32 (both 32-bit).
"""

Q = 8380417
NQINV = -pow(Q, -1, 2**32) % 2**32  # -1/q mod 2^32
R = 2**32 % Q - Q  # 2^32 mod q, taken in (-q, 0)


def kernel(name, ss, sv):  # bytes a coefficient of the sum and of v
    """Return the lines of assembly of the function `name` of mac.h.

    ss is the size in bytes of a coefficient of the sum, sv that of v (3 or 4 each).
    The function takes r0 sum, r1 v, r2 a, r3 MAC_RANGE(n, count), and returns the next place in r0.
    """
    # r0 sum, r1 v, r2 a, r3 end of a, r4 end of sum, r5 q, r6 -1/q; r12 2^32 mod q
    # r7, r8 candidates; r9 v word; r10 sum word; r11, lr the 64-bit product.
    # The stack holds r4-r11 and lr, and above them the end of sum.

    def emit_mac(a, v, s, lo, hi):
        """Return code that adds a * v / 2^32 (Montgomery) to the coefficient in register s.

        Registers v and s hold words as loaded; a three-byte coefficient is the low 24 bits, signed.
        lo and hi hold the 64-bit product; register a is overwritten with the Montgomery factor.
        For a three-byte sum the top byte of s, the next coefficient, is kept.
        """
        # a three-byte v is sign-extended in place
        code = ['sbfx %s,%s,#0,#24' % (v, v)] * (sv == 3)
        if ss == 3:
            # hi:lo = sum * (2^32 mod q) + a v; then add t q with t = lo * (-1/q), so hi is the new sum
            return code + [
                'sbfx %s,%s,#0,#24' % (hi, s),
                'smull %s,%s,%s,r12' % (lo, hi, hi),
                'smlal %s,%s,%s,%s' % (lo, hi, a, v),
                'mul %s,%s,r6' % (a, lo),
                'smlal %s,%s,%s,r5' % (lo, hi, a),
                'bfi %s,%s,#0,#24' % (s, hi),
            ]
        # 32-bit sum: s:lo = sum * 2^32 + a v + t q, with t = lo * (-1/q)
        return code + [
            'mov %s,#0' % lo,
            'smlal %s,%s,%s,%s' % (lo, s, a, v),
            'mul %s,%s,r6' % (a, lo),
            'smlal %s,%s,%s,r5' % (lo, s, a),
        ]

    # r7 = n, r3 = a + 3 count, r4 = sum + 256 ss, which is pushed for the return value
    asm = [
        'push {r4-r11,lr}',
        'uxth r7,r3',
        'lsr r3,#16',
        'add r3,r3,r3,lsl #1',
        'add r3,r2',
        'add r4,r0,#%d' % (256 * ss),
        'push {r4}',
    ]
    # r0 and r1 move to place n: n ss and n sv bytes on
    asm += ['add r0,r0,r7,lsl #2'] if ss == 4 else ['add r0,r7', 'add r0,r0,r7,lsl #1']
    asm += ['add r1,r1,r7,lsl #2'] if sv == 4 else ['add r1,r7', 'add r1,r1,r7,lsl #1']
    # r3 and r4 are lowered by one candidate and one place, so r2 < r3 and r0 < r4 mean room for a pair
    asm += ['ldr r5,=%d' % Q, 'ldr r6,=%d' % NQINV, 'ldr r12,=%d' % R, 'sub r3,#3', 'sub r4,#%d' % ss, 'b 2f']
    # the pair: the second sum is loaded after the first is stored when they share a word
    # 1: both candidates are masked to 23 bits; if either is q or more, the single step at 3 takes the first
    asm += [
        '1:ldr r7,[r2]',
        'ldr r8,[r2,#3]',
        'ldr r9,[r1]',
        'ldr r10,[r0]',
        'ubfx r7,r7,#0,#23',
        'ubfx r8,r8,#0,#23',
        'cmp r7,r5',
        'it lo',
        'cmplo r8,r5',
        'bhs 3f',
        'add r2,#6',
    ]
    asm += (
        emit_mac('r7', 'r9', 'r10', 'r11', 'lr')
        + ['str r10,[r0],#%d' % ss, 'ldr r9,[r1,#%d]' % sv, 'ldr r10,[r0]', 'add r1,#%d' % (2 * sv)]
        + emit_mac('r8', 'r9', 'r10', 'r11', 'lr')
        + ['str r10,[r0],#%d' % ss]
    )
    # 2: a pair while there is room for one; done when no candidate or no place is left; else one at 3
    asm += ['2:cmp r2,r3', 'it lo', 'cmplo r0,r4', 'blo 1b', 'bhi 4f', 'cmp r2,r3', 'bhi 4f', 'cmp r0,r4', 'bhi 4f']
    # 3: one candidate; one from q up is skipped without using a place
    asm += (
        ['3:ldr r7,[r2],#3', 'ubfx r7,r7,#0,#23', 'cmp r7,r5', 'bhs 2b', 'ldr r9,[r1],#%d' % sv, 'ldr r10,[r0]']
        + emit_mac('r7', 'r9', 'r10', 'r11', 'lr')
        + ['str r10,[r0],#%d' % ss, 'b 2b']
    )
    # 4: the places left are (end of sum - r0) / ss; the next place is 256 minus them
    asm += (
        ['4:pop {r4}', 'sub r0,r4,r0']
        + (['lsr r0,#2'] if ss == 4 else ['movs r1,#3', 'udiv r0,r0,r1'])
        + ['rsb r0,r0,#256', 'pop {r4-r11,pc}', '.ltorg']
    )
    return [
        '.section .text.%s,"ax"' % name,
        '.global ' + name,
        '.type %s,%%function' % name,
        '.thumb_func',
        '.align 2',
        name + ':',
    ] + asm


o = (
    ['// written by mac_asm.py', '.syntax unified', '.thumb']
    + kernel('mac_into24', 3, 4)
    + kernel('mac_from24', 4, 3)
    + kernel('mac_32', 4, 4)
)
open('mac_asm.s', 'w').write('\n'.join(o) + '\n')
