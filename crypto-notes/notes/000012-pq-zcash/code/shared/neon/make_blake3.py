#!/usr/bin/env python3
"""Writes blake3.s: sixteen BLAKE3 compressions, twelve in three passes of the vector unit and four, at the
same time, in the integer unit. x0 out, x1 key (8 rows of 16 lanes), x2 message (16 rows), x3 counters (2 rows),
w4 length, w5 flags. b3_half writes 8 rows and b3_full 16; out may be the key for b3_half.
b3_fifteen is b3_half without lane 15, which fft_bottom_hash computes (make_additive_fft.py).

Run as `python3 make_blake3.py`; it writes blake3.s in the same folder.

A row holds 16 lanes of one 32-bit word each, 64 bytes. In a pass the vector unit computes four lanes (one q
register per state word) and the integer unit one lane, with the two instruction streams interleaved. b3_half
and b3_full loop twice, over vector lanes 0-3 and 4-7 with integer lanes 12 and 13, then make a last pass over
vector lanes 8-11 while the integer unit computes lanes 14 and 15 in sequence. b3_fifteen loops three times
instead, with integer lanes 12, 13 and 14, and no last pass."""

# The BLAKE3 IV, words 0-3, which start state words 8-11.
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]
# The message permutation applied to the schedule after each round.
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
# State words (a, b, c, d) of the four G functions: G[0] the column step, G[1] the diagonal step.
G = [
    [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15)],
    [(0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)],
]
# the stack: saved registers, then out, key and counters for the vector lanes, the same for the integer lane, length and
# flags, IV.
# Offsets: 0-95 x19-x30, 96-159 d8-d15, 160 vector out, 168 vector key, 176 vector counters, 184 integer out,
# 192 integer key, 200 integer counters, 208 length (w4), 212 flags (w5), 224 IV (16 bytes); 240 bytes in all.
OUT, KEY, COUNT, LENGTH, CONST = 160, 168, 176, 208, 224


def rounds(half_step):
    """Returns the instructions of the seven BLAKE3 rounds for one unit.

    half_step(i, a, b, c, d, m, u) returns the instructions of one half of G number i (0-3) on state words
    a, b, c, d with message word m; u = 0 is the half with rotations 16 and 12, u = 1 the half with 8 and 7.
    An entry None is skipped. The four G of a step are interleaved instruction by instruction, so that
    neighbouring instructions do not depend on each other. G number i of a step takes message words
    8 * step + 2 * i and 8 * step + 2 * i + 1 of the schedule, which starts as 0-15 and is permuted by PERM
    after each round.
    """
    schedule, code = list(range(16)), []
    for rnd in range(7):
        for diagonal in range(2):
            for part in range(2):
                steps = [half_step(i, *G[diagonal][i], schedule[8 * diagonal + 2 * i + part], part) for i in range(4)]
                code += [x for group in zip(*steps) for x in group if x]
        schedule = [schedule[p] for p in PERM]
    return code


def vector(full):
    """Returns (start, rounds, end), the instruction lists of one vector pass over four lanes.

    State words 0-15 are in v0-v15, scratch in v16-v19 (v16 + i for G number i), message words 0-10 in v20-v30,
    and the byte table of the rotation by 8 in v31. x2 points at the four lanes in message row 0; x26 holds
    the key, counter or out address, read from the stack, only in start and end. full makes end also write
    rows 8-15, state words 8-15 xored with the key.
    """

    def step(i, a, b, c, d, m, u):
        # Half of G: a += b + m; d = (d ^ a) ror 16 or 8; c += d; b = (b ^ c) ror 12 or 7.
        # Message words 11-15 are loaded into the scratch register first. rev32 on halfwords rotates by 16,
        # tbl with the table in v31 by 8; the rotation of b is shl and sri of the scratch copy b ^ c.
        scratch, rot = 16 + i, (12, 7)[u]
        return [
            f"ldr q{scratch},[x2,#{64 * m}]" if m > 10 else None,
            f"add v{a}.4s,v{a}.4s,v{b}.4s",
            f"add v{a}.4s,v{a}.4s,v{scratch if m > 10 else 20 + m}.4s",
            f"eor v{d}.16b,v{d}.16b,v{a}.16b",
            f"tbl v{d}.16b,{{v{d}.16b}},v31.16b" if u else f"rev32 v{d}.8h,v{d}.8h",
            f"add v{c}.4s,v{c}.4s,v{d}.4s",
            f"eor v{scratch}.16b,v{b}.16b,v{c}.16b",
            f"shl v{b}.4s,v{scratch}.4s,#{32 - rot}",
            f"sri v{b}.4s,v{scratch}.4s,#{rot}",
        ]

    # Key rows 0-7 into v0-v7, message rows 0-10 into v20-v30, counter rows 0-1 into v12-v13;
    # v8-v11 are the IV words and v14-v15 the length and flags, each broadcast to the four lanes.
    start = [f"ldr x26,[sp,#{KEY}]", f"ldr q16,[sp,#{CONST}]", f"ldr d17,[sp,#{LENGTH}]"] + [
        f"ldr q{i},[x26,#{64 * i}]" for i in range(8)
    ]
    start += (
        [f"ldr x26,[sp,#{COUNT}]"]
        + [f"ldr q{20 + i},[x2,#{64 * i}]" for i in range(11)]
        + [f"ldr q{12 + i},[x26,#{64 * i}]" for i in range(2)]
    )
    start += [f"dup v{8 + i}.4s,v16.s[{i}]" for i in range(4)] + [f"dup v{14 + i}.4s,v17.s[{i}]" for i in range(2)]
    # Output words 0-7 are state words 0-7 xor 8-15; words 8-15 are state words 8-15 xor the key, reloaded into v16-v23.
    end = [f"eor v{i}.16b,v{i}.16b,v{i + 8}.16b" for i in range(8)]
    if full:
        end += [f"ldr x26,[sp,#{KEY}]"] + [f"ldr q{16 + i},[x26,#{64 * i}]" for i in range(8)]
        end += [f"eor v{8 + i}.16b,v{8 + i}.16b,v{16 + i}.16b" for i in range(8)]
    return (
        start,
        rounds(step),
        end + [f"ldr x26,[sp,#{OUT}]"] + [f"str q{i},[x26,#{64 * i}]" for i in range(16 if full else 8)],
    )


W = [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22]  # the state
M = [0, 1, 3, 4, 5, 27, 28, 29]  # message words 0-7; scratch w23-w26; address in x30


def scalar(lane, full):
    """Returns (start, rounds, end), the instruction lists of one integer lane.

    State word i is in w(W[i]), which skips w18; message words 0-7 are in w(M[i]), and words 8-15 are loaded
    into w23 + i for G number i when used. x30 points at message row 0 of the first integer lane of the pass,
    lane (0 or 1) giving the offset from it. start reads the key and counter addresses into x24 and x25, end
    the out and key addresses into x23 and x24. full has end also write rows 8-15, state words 8-15 xored with
    the key, which it loads into the message registers.
    """

    def step(i, a, b, c, d, m, u):
        # Half of G: a += b + m; d = (d ^ a) ror 16 or 8; c += d; b = (b ^ c) ror 12 or 7.
        a, b, c, d = (f"w{W[x]}" for x in (a, b, c, d))
        return [
            f"ldr w{23 + i},[x30,#{64 * m + 4 * lane}]" if m > 7 else None,
            f"add {a},{a},{b}",
            f"add {a},{a},w{23 + i if m > 7 else M[m]}",
            f"eor {d},{d},{a}",
            f"ror {d},{d},#{(16, 8)[u]}",
            f"add {c},{c},{d}",
            f"eor {b},{b},{c}",
            f"ror {b},{b},#{(12, 7)[u]}",
        ]

    # Message words 0-7, key words into state words 0-7, the IV into 8-11, counters into 12-13,
    # and length and flags into 14-15.
    start = [f"ldp x24,x25,[sp,#{KEY + 24}]"] + [f"ldr w{M[i]},[x30,#{64 * i + 4 * lane}]" for i in range(8)]
    start += [f"ldr w{W[i]},[x24,#{64 * i + 4 * lane}]" for i in range(8)] + [
        f"ldp w{W[8 + i]},w{W[9 + i]},[sp,#{CONST + 4 * i}]" for i in (0, 2)
    ]
    start += [f"ldr w{W[12 + i]},[x25,#{64 * i + 4 * lane}]" for i in range(2)] + [
        f"ldp w{W[14]},w{W[15]},[sp,#{LENGTH}]"
    ]
    end = [f"ldp x23,x24,[sp,#{OUT + 24}]"] + [f"eor w{W[i]},w{W[i]},w{W[i + 8]}" for i in range(8)]
    if full:
        end += [f"ldr w{M[i]},[x24,#{64 * i + 4 * lane}]" for i in range(8)] + [
            f"eor w{W[8 + i]},w{W[8 + i]},w{M[i]}" for i in range(8)
        ]
    return start, rounds(step), end + [f"str w{W[i]},[x23,#{64 * i + 4 * lane}]" for i in range(16 if full else 8)]


def merge(a, b):  # an in-order core issues a vector instruction with the integer one after it, or two integer ones
    """Interleaves instruction lists a (vector) and b (integer), keeping the order within each.

    After a[i] come the next instructions of b: one while b keeps pace with a, three when more than two of b
    are due, so that b spreads evenly over a. The rest of b follows the end of a.
    """
    out, taken = [], 0
    for i, x in enumerate(a):
        due = (i + 1) * len(b) // len(a) - taken
        count = 3 if due > 2 else min(due, 1)
        out += [x] + b[taken : taken + count]
        taken += count
    return out + b[taken:]


def function(name, full, lanes=16):
    """Returns the lines of the function name, over lanes 16 or 15; full writes 16 output rows, else 8.

    It saves x19-x30 and d8-d15 (x18 stays untouched) and keeps on the stack the IV, length and flags, plus
    the out, key and counter addresses of the vector lanes and of the integer lane (see OUT above). The
    integer addresses start 48 bytes (12 lanes) further on. Each pass advances the vector addresses and x2 by
    16 bytes, four lanes, and the integer addresses and x30 by 4 bytes, one lane. x30 - x2 starts at 48 and
    drops by 12 per pass; the loop stops at 24 (two passes) for 16 lanes, at 12 (three passes) for 15.
    """
    save = [f"stp x{19 + 2 * i},x{20 + 2 * i},[sp,#{16 * i}]" for i in range(6)] + [
        f"stp d{8 + 2 * i},d{9 + 2 * i},[sp,#{96 + 16 * i}]" for i in range(4)
    ]
    # q16 gets the IV and q31 the byte table; x30 is the integer message address, lane 12.
    start = (
        ["sub sp,sp,#240"]
        + save
        + [
            "adr x6,b3_constants",
            "ldp q16,q31,[x6]",
            f"str q16,[sp,#{CONST}]",
            f"stp w4,w5,[sp,#{LENGTH}]",
            "add x30,x2,#48",
        ]
    )
    start += [
        f"stp x0,x1,[sp,#{OUT}]",
        "add x0,x0,#48",
        "add x1,x1,#48",
        f"stp x3,x0,[sp,#{COUNT}]",
        "add x3,x3,#48",
        f"stp x1,x3,[sp,#{KEY + 24}]",
    ]
    vec, lane_a, lane_b = vector(full), scalar(0, full), scalar(1, full)
    # two equal passes with one integer lane, then a pass with two; x26 serves the vector lanes only outside the rounds
    # x6-x8 get the vector out, key and counter addresses and x9-x11 the integer ones.
    step = [
        f"ldp x6,x7,[sp,#{OUT}]",
        f"ldp x8,x9,[sp,#{COUNT}]",
        f"ldp x10,x11,[sp,#{KEY + 24}]",
        "add x2,x2,#16",
        "add x30,x30,#4",
    ]
    step += [f"add x{r},x{r},#{16 if r < 9 else 4}" for r in range(6, 12)]
    step += [
        f"stp x6,x7,[sp,#{OUT}]",
        f"stp x8,x9,[sp,#{COUNT}]",
        f"stp x10,x11,[sp,#{KEY + 24}]",
        "sub x6,x30,x2",
        f"cmp x6,#{24 if lanes == 16 else 12}",
        "b.ne 1b",
    ]
    loop = ["1:"] + merge(vec[0], lane_a[0]) + merge(vec[1], lane_a[1]) + merge(vec[2], lane_a[2]) + step
    # Last pass: integer lane 14 ends and lane 15 starts and runs its rounds during the vector rounds.
    last = (
        merge(vec[0], lane_a[0])
        + merge(vec[1], lane_a[1] + lane_a[2] + lane_b[0] + lane_b[1])
        + merge(vec[2], lane_b[2])
        if lanes == 16
        else []
    )
    back = [x.replace("stp", "ldp") for x in save] + ["add sp,sp,#240", "ret"]
    return (  # hint #34 is bti c, the landing pad for calls through pointers
        [f".global {name}", f".type {name},%function", ".p2align 4", f"{name}:", "hint #34"]
        + start
        + loop
        + last
        + back
        + [f".size {name},.-{name}"]
    )


if __name__ == "__main__":
    # b3_constants: the IV, then the tbl indices that rotate each 32-bit word right by 8.
    lines = (
        [".text", ".p2align 4", "b3_constants:"]
        + [f".word {x:#x}" for x in IV]
        + [".byte 1,2,3,0,5,6,7,4,9,10,11,8,13,14,15,12"]
    )
    open(__file__.replace("make_blake3.py", "blake3.s"), "w").write(
        "// written by make_blake3.py\n"
        + "\n".join(lines + function("b3_half", False) + function("b3_full", True) + function("b3_fifteen", False, 15))
        + "\n"
    )
