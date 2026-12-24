#!/usr/bin/env python3
"""Writes keccak4.h: Keccak-f[1600] on four states, for AArch64 cores without the SHA-3 instructions. Two states run in
the vector unit, while the other two run one after the other in the integer unit, with rotations deferred as Becker and
Kannwischer describe (ePrint 2022/1243). keccak4(state, out, n): lane i of the four states is the 32 bytes at state + 64
i, and the first n lanes of the result, 4 or 25, go to out in the same layout. keccak4_12 runs the last 12 rounds.

Run it with no arguments; it writes keccak4.h next to this file. The header declares keccak4 and keccak4_12 and holds
their assembly in a top-level __asm__ block.

Bytes 0-15 of each lane are the two vector states, lane i of both in v{i}. Bytes 16-23 and then 24-31 are the two
integer states, lane i in register A[i]. In the integer unit a lane's register holds its value rotated right by a
known amount, so rho and the rotations of theta fold into the shifted operands of eor and bic. The code runs in
blocks: one block is four integer rounds and two vector rounds, merged into one instruction stream. A table of round
constants and flags, one 80-byte entry per block, follows each function and drives the loop.
"""

import os

# Rho rotation offsets, by lane i = x + 5 y
RHO = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
# Iota round constants from the 8-bit LFSR with feedback 0x71: bit 2^j - 1 of constant r is LFSR output 7 r + j
RC, s = [], 1
for r in range(24):
    v = 0
    for j in range(7):
        v ^= (s & 1) << (1 << j) - 1
        s = (s << 1 ^ (s >> 7) * 0x71) & 255
    RC.append(v)
# Pi: lane (x, y) moves to (y, 2 x + 3 y)
PI = [i // 5 + 5 * ((2 * (i % 5) + 3 * (i // 5)) % 5) for i in range(25)]  # lane i moves to PI[i]
# BACK[i]: the lane that moves to lane i
BACK = [PI.index(i) for i in range(25)]
# Order in which the integer unit writes lanes in rho-pi: lane 1 first, then each time the lane whose old value the
# previous write read
cycle = [1]  # each lane is written after its old value was read
while BACK[cycle[-1]] != 1:
    cycle.append(BACK[cycle[-1]])
# Chi of one row, in place, as (kind, temporary, x): "t" sets T[t] = ~lane(x+1) & lane(x+2); "a" xors T[t] into
# lane x. Each lane is read by both "t" steps that need it before its own "a" step, so T[0]-T[2] suffice.
CHI = [
    ("t", 0, 0),
    ("t", 1, 1),
    ("t", 2, 2),
    ("a", 2, 2),
    ("t", 2, 3),
    ("a", 2, 3),
    ("t", 2, 4),
    ("a", 0, 0),
    ("a", 1, 1),
    ("a", 2, 4),
]
# Integer registers: lanes in x0-x17 and x19-x25 (x18, the platform register, is skipped); temporaries x26-x30
A = [r for r in range(31) if r != 18][:25]
T = [26, 27, 28, 29, 30]
# Stack slots: lane 1 during theta, table pointer, pointer to the next integer state, output pointer (n follows at 32)
SPILL, TABLE, STATE, OUT = 0, 8, 16, 24


def op(o, d, a, b, n=0):
    """One instruction 'o xd,xa,xb' whose last operand is rotated left by n, written as ror #(-n mod 64) and left
    out when n is 0 mod 64. Used for eor and bic."""
    return f"{o} x{d},x{a},x{b}" + (f",ror #{-n % 64}" if n % 64 else "")


def scalar(P, k, settle):
    """Round k of a block. The value of lane i is its register rotated left by P[i].

    Emits one Keccak round on the integer state (lane i in A[i]) as a list of instructions and updates P to the
    rotations after the round. k (0-3) selects the round constant at [T[3] + 8 k] in the block's table entry. With
    settle, each column sum is rotated into place before use. Lane 1 waits at [sp, SPILL] during theta and rho-pi.
    T[0]-T[4] hold the column sums, then D; in chi T[0]-T[2] are temporaries, T[3] the table pointer (reloaded from
    [sp, TABLE]) and T[4] the round constant.
    """
    code, sum_rot, columns = [f"str x{A[1]},[sp,#{SPILL}]"], [], []
    # Theta, column sums: T[x] holds C[x] rotated right by sum_rot[x], the least rotation in the column, so the
    # first lane enters unshifted
    for x in range(5):
        lanes = sorted(range(x, 25, 5), key=lambda j: (P[j], j))
        rot = P[lanes[0]]
        col_code = [op("eor", T[x], A[lanes[0]], A[lanes[1]], P[lanes[1]] - rot)] + [
            op("eor", T[x], T[x], A[j], P[j] - rot) for j in lanes[2:]
        ]
        if settle and rot:
            col_code.append(f"ror x{T[x]},x{T[x]},#{-rot % 64}")
            rot = 0
        columns.append(col_code)
        sum_rot.append(rot)
    # The five chains of eor are interleaved, one step of each column in turn
    code += [c[i] for i in range(5) for c in columns if i < len(c)]
    # D[x] = C[x-1] ^ (C[x+1] <<< 1) goes to dreg[x], rotated right by sum_rot[x-1]. In the order 0, 2, 4, 1, 3
    # each column sum is overwritten only after its last read.
    dreg = {0: A[1], 2: T[1], 4: T[3], 1: T[0], 3: T[2]}
    code += [op("eor", dreg[x], T[x - 1], T[(x + 1) % 5], sum_rot[(x + 1) % 5] + 1 - sum_rot[x - 1]) for x in dreg]
    # lane 1 waits on the stack, and its register holds D[0] until it is written; T[4] keeps a copy for later
    new_rot = [0] * 25
    # Lane 0 does not move (rho offset 0); it takes the rotation of D[0]
    code += [op("eor", A[0], dreg[0], A[0], P[0] - sum_rot[4]), f"mov x{T[4]},x{dreg[0]}"]
    dreg[0] = T[4]
    new_rot[0] = sum_rot[4]
    # Rest of theta, rho and pi along the cycle: A[dst] = lane src ^ D, rotated right by the rotation of that D;
    # the rho offset is deferred, so the new lane is A[dst] rotated left by new_rot[dst]. Lane 1 comes from the stack.
    for dst in cycle:
        src = BACK[dst]
        rot = sum_rot[src % 5 - 1]
        if src == 1:
            code.append(f"ldr x{A[dst]},[sp,#{SPILL}]")
        code.append(op("eor", A[dst], dreg[src % 5], A[dst] if src == 1 else A[src], P[src] - rot))
        new_rot[dst] = rot + RHO[src]
    code.append(f"ldr x{T[3]},[sp,#{TABLE}]")
    # Chi row by row in the order of CHI, on lanes u, v, w = x, x+1, x+2 of row y. T[t] carries the rotation of
    # lane w; a lane that takes it takes that rotation too, except lane 0, which keeps its own and shifts T[t] to it.
    # Iota: the round constant is loaded after the row of lanes 5-9 and xored into lane 0 after lanes 10-14.
    for y in range(0, 25, 5):
        for what, tmp, x in CHI:
            u, v, w = (y + (x + i) % 5 for i in range(3))
            if what == "t":
                code.append(op("bic", T[tmp], A[w], A[v], new_rot[v] - new_rot[w]))
            elif u:
                code.append(op("eor", A[u], T[tmp], A[u], new_rot[u] - new_rot[w]))
                P[u] = new_rot[w] % 64
            else:
                code.append(op("eor", A[u], A[u], T[tmp], new_rot[w] - new_rot[u]))
                P[u] = new_rot[u] % 64
        if y == 5:
            code.append(f"ldr x{T[4]},[x{T[3]},#{8 * k}]")
        if y == 10:
            code.append(op("eor", A[0], A[0], T[4], -P[0]))
    return code


def vector():
    """State v0-v24, spare v25-v31.

    Emits one Keccak round without iota on the two vector states: lane i of both states in v{i}, one per 64-bit half.
    v25-v29 hold the column sums, then D (D[0] in v30), then the chi temporaries; v30 and v31 take the rotations by 1,
    and v31 also holds the first lane of the rho-pi cycle. Iota is left to block.
    """
    veor = lambda d, a, b: f"eor v{d}.16b,v{a}.16b,v{b}.16b"
    # Theta: column sums C[x] in v25-v29
    code = [veor(25 + x, x, x + 5) for x in range(5)] + [
        veor(25 + x, 25 + x, x + y) for y in (10, 15, 20) for x in range(5)
    ]
    # D[x] = C[x-1] ^ (C[x+1] <<< 1) into dreg[x], in an order that overwrites each C after its last read. The
    # rotation by 1 is add (shift left by 1) and sri #63.
    dreg = {0: 30, 2: 26, 4: 28, 1: 25, 3: 27}
    for x in dreg:
        c, tmp = 25 + (x + 1) % 5, 30 if x == 0 else 31
        code += [f"add v{tmp}.2d,v{c}.2d,v{c}.2d", f"sri v{tmp}.2d,v{c}.2d,#63", veor(dreg[x], 25 + (x - 1) % 5, tmp)]

    # Shifts have one pipe on most cores, so other work is placed between them: first the sums with D, then the
    # rows that are complete.
    def order(start):
        """The rho-pi cycle that writes lane start first, then each time the lane the previous write read."""
        c = [start]
        while BACK[c[-1]] != start:
            c.append(BACK[c[-1]])
        return c

    # done(c): for each row, the step of cycle c after which its lanes other than lane 0 are all written
    done = lambda c: sorted(max(c.index(i) for i in range(y, y + 5) if i) for y in range(0, 25, 5))
    # The cycle whose rows complete earliest, by the sum of those steps
    c = min((order(s) for s in range(1, 25)), key=lambda c: sum(done(c)))
    # Lane c[0] is written first but read last, so its sum with D goes to v31
    at = lambda j: 31 if j == c[0] else j
    # Queue of work for the gaps between shifts: lane ^ D in cycle order, lane 0 last; chi joins at the end
    queue = [veor(at(j), j, dreg[j % 5]) for j in [c[0]] + c[1:] + [0]]
    code += queue[:3]
    queue = queue[3:]
    for step, dst in enumerate(c):
        src = BACK[dst]
        # Rho as shl and sri, each followed by one queued instruction
        code += (
            [f"shl v{dst}.2d,v{at(src)}.2d,#{RHO[src]}"]
            + queue[:1]
            + [f"sri v{dst}.2d,v{at(src)}.2d,#{64 - RHO[src]}"]
            + queue[1:2]
        )
        queue = queue[2:]
        # Chi of each row completed by this step: v25-v29 = ~lane(x+1) & lane(x+2), then xored into lane x
        for y in range(0, 25, 5):
            if step == max(c.index(i) for i in range(y, y + 5) if i):
                queue += [f"bic v{25 + x}.16b,v{y + (x + 2) % 5}.16b,v{y + (x + 1) % 5}.16b" for x in range(5)] + [
                    veor(y + x, y + x, 25 + x) for x in range(5)
                ]
    return code + queue


def merge(a, b):
    """Interleaves list b into list a, keeping the order of each: after the i-th element of a come the elements of
    b up to the fraction (i + 1) / len(a) of b, so b is spread evenly over a."""
    out, j = [], 0
    for i, x in enumerate(a):
        out.append(x)
        while j * len(a) < (i + 1) * len(b):
            out.append(b[j])
            j += 1
    return out


def block(P):
    """Emits one block: four integer rounds (k = 0-3) and two vector rounds, in two halves that each merge two
    integer rounds with one vector round. P holds the integer lanes' deferred rotations and is updated; only the
    last integer round settles its column sums. T[3] points to the block's table entry.

    Each half loads its vector round constant, stored twice, into v30 from [T[3] + 32 + 16 h] and ends with iota on
    v0. The second half also loads the block's flag from [T[3] + 64] into T[4], moves T[3] and the TABLE slot on by
    one 80-byte entry, and compares the flag with 1 after its last integer instruction.
    """
    code = []
    for half in range(2):
        pair = scalar(P, 2 * half, False) + scalar(P, 2 * half + 1, half == 1)
        pair.insert(len(pair) - 12, f"ldr q30,[x{T[3]},#{32 + 16 * half}]")
        if half:
            pair[-8:-8] = [f"ldr x{T[4]},[x{T[3]},#64]", f"add x{T[3]},x{T[3]},#80", f"str x{T[3]},[sp,#{TABLE}]"]
            pair.append(f"cmp x{T[4]},#1")
        code += merge(pair, vector()) + ["eor v0.16b,v0.16b,v30.16b"]
    return code


def function(name, rounds):
    """Emits the function name, the last `rounds` rounds of Keccak-f[1600] on four states, and its table .L{name}.

    Arguments: x0 = state, x1 = out, x2 = n (4 or 25). The vector states stay in v0-v24 for the whole call. The
    integer unit runs its first state for rounds / 4 blocks, stores it, then loads and runs its second state while
    the vector rounds continue. Stack: [sp, TABLE] table pointer, [sp, STATE] next integer state, [sp, OUT] output
    pointer for the integer state, [sp, 32] n, [sp, 48-207] callee-saved registers.
    """
    P = [0] * 25
    # The first block starts from unrotated lanes; the loop body starts from the rotations it leaves, and must
    # leave them again
    head = block(P)
    steady = P[:]
    loop = block(P)
    assert P == steady
    # 208-byte frame: x19-x30 at [sp, 48-143], d8-d15 at [sp, 144-207]
    save = (
        ["sub sp,sp,#208"]
        + [f"stp x{19 + 2 * i},x{20 + 2 * i},[sp,#{48 + 16 * i}]" for i in range(6)]
        + [f"stp d{8 + 2 * i},d{9 + 2 * i},[sp,#{144 + 16 * i}]" for i in range(4)]
    )
    ptr = T[0]
    # Store the table address, state, out and n; load the vector states (bytes 0-15 of each lane)
    code = (
        save
        + [f"adr x3,.L{name}", f"stp x3,x0,[sp,#{TABLE}]", f"stp x1,x2,[sp,#{OUT}]"]
        + [f"ldr q{i},[x0,#{64 * i}]" for i in range(25)]
    )
    # 1: load an integer state (bytes 16-23 of each lane, on the second pass 24-31) and move the STATE slot on by 8
    code += (
        ["1:", f"ldr x{ptr},[sp,#{STATE}]"]
        + [f"ldr x{A[i]},[x{ptr},#{64 * i + 16}]" for i in range(25)]
        + [f"add x{ptr},x{ptr},#8", f"str x{ptr},[sp,#{STATE}]"]
    )
    # 2: blocks until the flag is not 0; then ptr = output pointer of this integer state and T[1] = n
    code += head + ["2:"] + loop + ["b.lo 2b", f"ldp x{ptr},x{T[1]},[sp,#{OUT}]"]
    # Store lane i of the integer state, undoing its deferred rotation first
    put = lambda i: ([f"ror x{A[i]},x{A[i]},#{-P[i] % 64}"] if P[i] else []) + [f"str x{A[i]},[x{ptr},#{64 * i + 16}]"]
    # Lanes 0-3, then lanes 4-24 unless bit 2 of n is set (n = 4)
    code += [x for i in range(4) for x in put(i)] + [f"tbnz x{T[1]},#2,3f"] + [x for i in range(4, 25) for x in put(i)]
    # 3: move the OUT slot on by 8. Flag 1 (first integer state done): back to 1 for the second. Flag 2: out is
    # ptr - 16; store the vector states there, lanes 4-24 again only when bit 2 of n is clear
    code += ["3:", f"add x{ptr},x{ptr},#8", f"str x{ptr},[sp,#{OUT}]", "b.eq 1b", f"sub x{ptr},x{ptr},#16"] + [
        f"str q{i},[x{ptr},#{64 * i}]" for i in range(4)
    ]
    code += [f"tbnz x{T[1]},#2,4f"] + [f"str q{i},[x{ptr},#{64 * i}]" for i in range(4, 25)] + ["4:"]
    # Restore the callee-saved registers and return
    code += [x.replace("stp", "ldp") for x in save[1:]] + ["add sp,sp,#208", "ret"]
    # Table: one 80-byte entry per block, 2 * rounds / 4 blocks. Quads 0-3: the block's four integer round constants
    # (restarting for the second integer state); 4-5 and 6-7: the two vector round constants, each twice; 8: flag,
    # 0 except 1 at the last block of the first integer state and 2 at the last block of the second; 9: 0.
    rc, blocks, table = RC[24 - rounds :], rounds // 4, []
    for blk in range(
        2 * blocks
    ):  # four constants for the integer unit, two for the vector unit, and what follows the block
        last = blk % blocks == blocks - 1
        table += (
            rc[4 * (blk % blocks) :][:4] + [rc[2 * blk]] * 2 + [rc[2 * blk + 1]] * 2 + [(1 + blk // blocks) * last, 0]
        )
    return (  # hint #34 is bti c, the landing pad for calls through pointers
        [".p2align 6", f".weak {name}", f".hidden {name}", f".type {name},%function", f"{name}:", "hint #34"]
        + code
        + [f".size {name},.-{name}", ".p2align 4", f".L{name}:"]
        + [f".quad {x:#x}" for x in table]
    )


lines = [".text"] + function("keccak4", 24) + function("keccak4_12", 12)
open(os.path.dirname(os.path.abspath(__file__)) + "/keccak4.h", "w").write(
    '// written by gen_keccak4.py\n#pragma once\n#ifdef __cplusplus\nextern "C" {\n#endif\n'
    'void keccak4(const void *state, void *out, long n), keccak4_12(const void *state, void *out, long n);\n'
    '#ifdef __cplusplus\n}\n#endif\n__asm__(R"(\n' + "\n".join(lines) + '\n)");\n'
)
