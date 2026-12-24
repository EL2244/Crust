"""Write and test Thumb-2 assembly (Cortex-M4) for the Poseidon2 permutation over p = 2^31 - 2^24 + 1.

gen(W) emits the function p2_W(o, in): it reads W canonical words from in and writes the W canonical
output words to o. The round constants, the internal diagonal and a reference test vector come from the
signer program: BIN (build/signer$D, D defaults to 5) is run with 'run=consts' and prints them as JSON.
perm() is a plain Python reference of the permutation.

Run python3 poseidon_asm.py from the directory that holds build/. It writes build/p2.s (widths 16 and 24)
and build/p2m.c, a driver that applies the function to a list of vectors. For each width it builds an ELF
with the emulator in shared/cortex-emulator, runs the reference vector, an all-zero vector, an all-(p-1)
vector and 500 random vectors, and prints whether the outputs match perm(), with cycles per call, flash
and stack.

Method: products are reduced by Montgomery reduction with 2^32 (R = 2^32 mod p). Full rounds are unsigned,
with umaal summing the 4x4 block product, the column term and the round constant in one 64-bit value.
Because the state is never brought back to plain form between rounds, its scale drifts from round to
round; the constants absorb the drift, each stored pre-multiplied by the scale of the state it acts on. In
the signed partial rounds, two lanes whose diagonal entries are d and -d are kept as their sum and
difference. One word table, walked by lr, holds the constants and the control words.
"""

import sys, os, struct, random, json, subprocess

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../shared/cortex-emulator'))
BIN = 'build/signer%s' % os.environ.get('D', '5')
# K[str(W)] = [first full-round constants, last full-round constants, partial-round constants,
#              internal diagonal, [test input, test output]]
K = json.loads(subprocess.check_output([BIN, 'run=consts']))
p = 2**31 - 2**24 + 1
R = 2**32 % p
iv = lambda x: pow(x, -1, p)
par = lambda W: K[str(W)]


def perm(W, x):
    """Reference Poseidon2 on a list x of W field elements; returns the output list.

    S-box x^3. External layer: each 4-lane block is multiplied by the circulant M4 = circ(2, 3, 1, 1),
    then every lane gets the sum of the same lane over all blocks. 4 full rounds, the partial rounds
    (S-box on lane 0, then x_i -> diag[i]*x_i + sum(x)), 4 full rounds.
    """
    rc_first, rc_last, rc_part, diag, _ = par(W)

    def external(x):
        # u = M4 applied to each block; lane i of a block gets block sum + x[i] + 2*x[next in block]
        u = [sum(x[i & ~3 : (i & ~3) + 4]) + x[i] + 2 * x[i & ~3 | i + 1 & 3] for i in range(W)]
        return [(u[i] + sum(u[i & 3 :: 4])) % p for i in range(W)]

    x = external(x)
    for r in range(4):
        x = external([pow(x[i] + rc_first[W * r + i], 3, p) for i in range(W)])
    for k in rc_part:
        x[0] = pow(x[0] + k, 3, p)
        s = sum(x)
        x = [(diag[i] * x[i] + s) % p for i in range(W)]
    for r in range(4):
        x = external([pow(x[i] + rc_last[W * r + i], 3, p) for i in range(W)])
    return x


def gen(W):
    """Return the assembly lines of p2_W(o, in) for width W (a multiple of 8).

    Registers throughout: r11 = p, r12 = -p^-1 mod 2^32 (for Montgomery reduction), lr = pointer into the
    word table at label 9. Stack slots (4 bytes each from sp): 0..W-1 the state, W..W+3 the column terms
    of the external layer, W+4 the saved output pointer r0, then the saved r4-r11 and return address.

    Table at label 9, in order:
      4 x (0, W constants)             first full rounds
      1, W constants, 0                external layer with partial constant 0 on lane 0, then partial rounds
      factors for the partial entry    k/2, k/(2 d_i) per pair, k
      one constant per later partial round, then 0; the word after it sits on a 128-byte boundary
      mu, per pair (mu*d_i, b_i*mu, b_j*mu), per lane of [0]+singles b_i*mu
      3 x (0, W constants)             last full rounds
      1, W zeros, 1                    final external layer, then output
    After each external layer a control word is read: 0 means add constants and cube (full round),
    nonzero means add constants only; the word after that is 0 for the partial rounds, nonzero for output.
    Table at label 7: partial-round multipliers d_i^2*R per pair, d_i*R per single lane, -2*R for lane 0.
    """
    rc_first, rc_last, rc_part, diag, _ = par(W)
    blocks = W // 4
    # signed representative of x mod p, as a 32-bit word
    centered = lambda x: ((x + p // 2) % p - p // 2) % 2**32
    # P holds p, I holds -p^-1 mod 2^32, T names lr, the table pointer
    P, I, T = 'r11', 'r12', 'lr'
    slot = lambda i: '[sp,#%d]' % (4 * i)
    next_word = lambda r: 'ldr %s,[lr],#4' % r
    # lanes i < j (both > 0) with diag[j] = -diag[i]; the other lanes > 0 are singles
    pairs = [
        (i, diag.index(p - diag[i])) for i in range(1, W) if p - diag[i] in diag[1:] and diag.index(p - diag[i]) > i
    ]
    singles = [i for i in range(1, W) if not any(i in q for q in pairs)]
    # Montgomery reduction of hi:lo ('u' unsigned, 's' signed): m = lo*I, hi:lo += m*p; result in hi
    mont_reduce = lambda s, lo, hi, m: ['mul %s,%s,%s' % (m, lo, I), '%smlal %s,%s,%s,%s' % (s, lo, hi, m, P)]
    # q = x^3 / R^2 mod p, via two multiplications each followed by a reduction; lo and m are scratch
    mont_cube = lambda s, x, lo, q, m: (
        ['%smull %s,%s,%s,%s' % (s, lo, q, x, x)]
        + mont_reduce(s, lo, q, m)
        + ['%smull %s,%s,%s,%s' % (s, lo, q, q, x)]
        + mont_reduce(s, lo, q, m)
    )
    load_const = lambda r, v: ['movw %s,#%d' % (r, v & 65535), 'movt %s,#%d' % (r, v >> 16)]
    M = [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]]

    # Column terms of the external layer (code at label 2). For lane j of the blocks:
    # rj = (sum over blocks of lane j) * R^2 / R, reduced; r5-r9 hold the other blocks' lanes.
    colsum_code = load_const('r10', R * R % p)
    for j in range(4):
        regs = ['r%d' % j, 'r5', 'r6', 'r7', 'r8', 'r9'][:blocks]
        colsum_code += (
            ['ldr %s,%s' % (reg, slot(4 * k + j)) for k, reg in enumerate(regs)]
            + ['umull r4,r%d,r%d,r10' % (j, j)]
            + ['umlal r4,r%d,%s,r10' % (j, reg) for reg in regs[1:]]
            + mont_reduce('u', 'r4', 'r%d' % j, 'r5')
        )
    # r8, r9, r10 = 1, 2, 3 hold the entries of M4, so entry e is register r(7+e).
    # Slots W..W+3 get M4 times the column sums, stored two at a time from r6, r7.
    colsum_code += ['mov r8,#1', 'mov r9,#2', 'mov r10,#3']
    for j in range(4):
        hi_reg = 'r%d' % (6 + j % 2)
        colsum_code += (
            ['um%s r4,%s,r%d,r%d' % ('lal' if k else 'ull', hi_reg, k, 7 + M[j][k]) for k in range(4)]
            + mont_reduce('u', 'r4', hi_reg, 'r5')
            + ['str r6,' + slot(W + j - 1), 'str r7,' + slot(W + j)] * (j % 2)
        )

    def full_round(sb):
        """Emit the rest of the external layer for all W lanes, adding one table constant per lane.

        r0-r3 hold the current block, r4 starts as the constant, r5 as the column term of the lane;
        umaal/umlal add the M4 row times the block, and r5 = the reduced sum. With sb true the lane is
        cubed into r7 (r6 scratch) before it is stored back to its slot.
        """
        code = []
        for i in range(W):
            code += (
                ['ldr r%d,%s' % (k, slot(i + k)) for k in range(4)] * (i % 4 == 0)
                + [next_word('r4'), 'ldr r5,' + slot(W + i % 4)]
                + ['um%s r4,r5,r%d,r%d' % ('lal' if k else 'aal', k, 7 + M[i % 4][k]) for k in range(4)]
                + mont_reduce('u', 'r4', 'r5', 'r6')
            )
            code += mont_cube('u', 'r5', 'r4', 'r7', 'r6') + ['str r7,' + slot(i)] if sb else ['str r5,' + slot(i)]
        return code

    # The stored state is scale times the true state. The external layer reduces once (scale/R) and the
    # cube gives (scale/R)^3/R^2; each round's constants are multiplied by the scale they meet.
    table = []
    scale = 1
    for rnd in range(4):
        table += [0] + [k * scale % p for k in rc_first[W * rnd : W * rnd + W]]
        scale = pow(scale * iv(R), 3, p) * iv(R * R) % p
    table += [1, rc_part[0] * scale % p] + [0] * (W - 1) + [0]
    # multiplying by entry_scale and reducing turns the state (scale/R) into Montgomery form (times R)
    entry_scale = R**3 * iv(scale) % p
    odd = len(rc_part) & 1

    # entry: r10 = c = R (2^32 mod p), r8:r9 = acc (64-bit lane sum), r7 = S (here a table factor,
    # in the rounds the reduced lane sum), r6 = y (lane 0)
    entry = load_const('r10', R) + [next_word('r7')]
    table.append(centered(entry_scale * iv(2)))
    for n, (i, j) in enumerate(pairs):
        # r3 = (x_i + x_j)/2 and r2 = (x_i - x_j)/(2 d_i), both times R; the half-sum goes into acc.
        # Each round only the slot holding the difference is updated, so the two swap roles every
        # round; the starting slots depend on the parity of the round count.
        entry += (
            ['ldr r0,' + slot(i), 'ldr r1,' + slot(j), next_word('r2'), 'smull r4,r3,r0,r7', 'smlal r4,r3,r1,r7']
            + mont_reduce('s', 'r4', 'r3', 'r5')
            + ['sub r0,r1', 'smull r4,r2,r0,r2']
            + mont_reduce('s', 'r4', 'r2', 'r5')
            + [
                'sm%s r8,r9,r3,r10' % ('lal' if n else 'ull'),
                'str r3,' + slot(j if odd else i),
                'str r2,' + slot(i if odd else j),
            ]
        )
        table.append(centered(entry_scale * iv(2 * diag[i])))
    # double acc (pairs added half-sums), then load k for the single lanes
    entry += [next_word('r7'), 'adds r8,r8', 'adc r9,r9']
    table.append(centered(entry_scale))
    for i in singles:
        entry += (
            ['ldr r0,' + slot(i), 'smull r4,r3,r0,r7']
            + mont_reduce('s', 'r4', 'r3', 'r5')
            + ['smlal r8,r9,r3,r10', 'str r3,' + slot(i)]
        )
    # r6 = lane 0; an odd round count starts at the second half-step
    entry += ['ldr r0,' + slot(0), 'smull r4,r6,r0,r7'] + mont_reduce('s', 'r4', 'r6', 'r5') + ['b 5f'] * odd
    diag_table = (
        [centered(diag[i] ** 2 * R) for i, _ in pairs] + [centered(diag[i] * R) for i in singles] + [centered(-2 * R)]
    )

    def partial_round(h):
        """Emit one partial round; h selects which slot of each pair (index h of the pair) is updated.

        Cubes lane 0 (r6 -> r0), adds it to acc and reduces acc into r7 = S. The next round's constant
        is read into r5 and lane 0 becomes -2*y^3 + S + constant. Each updated lane (pair difference
        slots and singles) becomes m*x + S with m from label 7, and its new value is added to acc,
        which is restarted on the first lane and doubled before the first single. Lanes are processed
        two at a time in r0/r1 and r2/r3.
        """
        lanes = [q[h] for q in pairs] + singles
        code = (
            mont_cube('s', 'r6', 'r4', 'r0', 'r5')
            + [
                'smlal r8,r9,r0,r10',
                'mul r5,r8,r12',
                'smlal r8,r9,r5,r11',
                'mov r7,r9',
                next_word('r5'),
                'ldr r6,7b+%d' % (4 * len(lanes)),
                'ldr r2,' + slot(lanes[0]),
                'ldr r3,7b',
                'smull r4,r6,r0,r6',
                'smlal r4,r6,r7,r10',
                'smlal r4,r6,r5,r10',
            ]
            + mont_reduce('s', 'r4', 'r6', 'r5')
        )
        # D = x*D + S, reduced (x is scratch), then added to acc
        lane_update = lambda n, x, D: (
            ['smull r4,%s,%s,%s' % (D, x, D), 'smlal r4,%s,r7,r10' % D]
            + mont_reduce('s', 'r4', D, x)
            + ['adds r8,r8', 'adc r9,r9'] * (n == len(pairs))
            + ['sm%s r8,r9,%s,r10' % ('lal' if n else 'ull', D)]
        )
        code += lane_update(0, 'r2', 'r3') + ['str r3,' + slot(lanes[0])]
        for n in range(1, len(lanes), 2):
            group = list(zip(range(n, len(lanes)), ('r0', 'r2'), ('r1', 'r3')))
            code += (
                sum((['ldr %s,%s' % (x, slot(lanes[m])), 'ldr %s,7b+%d' % (D, 4 * m)] for m, x, D in group), [])
                + sum((lane_update(*z) for z in group), [])
                + ['str %s,%s' % (D, slot(lanes[m])) for m, x, D in group]
            )
        return code

    # one constant (times R) per partial round after the first, then 0 for the last; the loop
    # 'tst lr,#127' stops when lr reaches index end, placed on a 128-byte boundary
    table += [centered(x * R) for x in rc_part[1:]] + [0]
    end = len(table)
    # The last full rounds are scaled backwards from the final scale R (after the last external layer's
    # reduction the state is plain): scales_last[k] is the scale whose round yields scales_last[k-1]
    # (R before index 0), found with cube roots, exponent 3^-1 mod p-1.
    cube_root_exp = pow(3, -1, p - 1)
    scale = R
    scales_last = []
    for rnd in range(3):
        scale = pow(scale * R * R, cube_root_exp, p) * R % p
        scales_last.append(scale)
    # mu: multiplier for leaving the partial rounds, so that the cube of the first last full round
    # produces scale scales_last[2]
    mu = pow(scale * R * R, cube_root_exp, p)
    exit_code = ['str r6,' + slot(0), next_word('r7')]
    table.append(centered(mu))
    # r4:r3 holds the product; add constant r5 times R, reduce, cube into r6, add p if negative, store
    finish_lane = lambda i: (
        ['smlal r4,r3,r5,r10']
        + mont_reduce('s', 'r4', 'r3', 'r5')
        + mont_cube('s', 'r3', 'r4', 'r6', 'r5')
        + ['and r5,r11,r6,asr #31', 'add r6,r5', 'str r6,' + slot(i)]
    )
    for i, j in pairs:
        # slot i holds the half-sum u, slot j the scaled difference v: x_i = u + d_i*v, x_j = u - d_i*v
        exit_code += (
            [
                'ldr r0,' + slot(i),
                'ldr r1,' + slot(j),
                next_word('r2'),
                next_word('r5'),
                'smull r4,r3,r0,r7',
                'smlal r4,r3,r1,r2',
            ]
            + finish_lane(i)
            + [next_word('r5'), 'rsb r2,r2,#0', 'smull r4,r3,r0,r7', 'smlal r4,r3,r1,r2']
            + finish_lane(j)
        )
        table += [centered(mu * diag[i]), centered(rc_last[i] * mu), centered(rc_last[j] * mu)]
    for i in [0] + singles:
        exit_code += ['ldr r0,' + slot(i), next_word('r5'), 'smull r4,r3,r0,r7'] + finish_lane(i)
        table.append(centered(rc_last[i] * mu))
    for rnd in range(1, 4):
        table += [0] + [k * scales_last[3 - rnd] % p for k in rc_last[W * rnd : W * rnd + W]]
    table += [1] + [0] * W + [1]
    n = 'p2_%d' % W
    # copy the input to the stack from its end, 8 words at a time, so slot 0 is lane 0
    copy_in = sum((['ldmdb r1!,{r2-r9}', 'push {r2-r9}'] for _ in range(W // 8)), [])
    # pop 8 lanes at a time, subtract p and add it back on borrow, store to the output pointer
    copy_out = ['ldr r0,' + slot(W + 4)] + sum(
        (
            ['pop {r1-r8}']
            + sum((['subs r%d,r11' % k, 'it cc', 'addcc r%d,r11' % k] for k in range(1, 9)), [])
            + ['stm r0!,{r1-r8}']
            for _ in range(W // 8)
        ),
        [],
    )
    return (
        [
            # table at label 9, padded so that index end falls on a 128-byte boundary
            '.section .text.%s,"ax"' % n,
            '.align 7',
            '.space %d' % (-4 * end % 128),
            '9:.word ' + ','.join(map(str, table)),
            '.global ' + n,
            '.thumb_func',
            '.type %s,%%function' % n,
            n + ':',
            # save r0 (output pointer), make room for the column terms, point r1 past the input
            'push {r0,r4-r11,lr}',
            'adr lr,9b',
            'sub sp,#16',
            'add r1,#%d' % (4 * W),
        ]
        + copy_in
        + load_const(P, p)
        + load_const(I, -pow(p, -1, 2**32) % 2**32)
        + ['b 2f', '1:']
        + full_round(1)
        + ['2:']
        + colsum_code
        + [next_word('r4'), 'cmp r4,#0', 'beq 1b']
        + full_round(0)
        + [next_word('r4'), 'cmp r4,#0', 'beq 3f']
        + copy_out
        + ['add sp,#20', 'pop {r4-r11,pc}', '.align 2', '7:.word ' + ','.join(map(str, diag_table)), '3:']
        + entry
        + ['4:']
        + partial_round(1)
        + ['5:']
        + partial_round(0)
        + ['tst lr,#127', 'bne 4b']
        + exit_code
        + ['b 2b']
    )


if __name__ == '__main__':
    from emulator import run, build

    open('build/p2.s', 'w').write('\n'.join(['.syntax unified', '.thumb'] + gen(16) + gen(24)) + '\n')
    # driver: count at 0x50030000 followed by the input vectors, outputs to 0x50000000
    open('build/p2m.c', 'w').write(
        'typedef unsigned u32;void F(u32*,u32*);'
        'void _start(void){u32*i=(u32*)0x50030000,*o=(u32*)0x50000000;'
        'volatile u32*m=(u32*)0x40000000;*m=0;'
        'for(u32 n=*i++;n--;i+=W,o+=W)F(o,i);*m=99;}'
    )
    random.seed(1)
    for W in (16, 24):
        build('build/p2_%d.elf' % W, ['build/p2m.c', 'build/p2.s'], '-O2 -DW=%d -DF=p2_%d' % (W, W))
        t = par(W)[4]
        xs = [t[0], [0] * W, [p - 1] * W] + [
            [random.choice((random.randrange(p), random.randrange(p), 0, p - 1)) for _ in range(W)] for _ in range(500)
        ]
        o = run('build/p2_%d.elf' % W, struct.pack('<%dI' % (1 + W * len(xs)), len(xs), *sum(xs, [])))
        y = struct.unpack_from('<%dI' % (W * len(xs)), o['out'])
        print(
            'width',
            W,
            'reference vector',
            perm(W, t[0]) == t[1] == list(y[:W]),
            'equal',
            sum(perm(W, x) == list(y[W * i : W * i + W]) for i, x in enumerate(xs)),
            'of',
            len(xs),
            'cycles',
            o['fn']['p2_%d' % W] / len(xs),
            'flash',
            o['flash'],
            'stack',
            o['stack'],
        )
