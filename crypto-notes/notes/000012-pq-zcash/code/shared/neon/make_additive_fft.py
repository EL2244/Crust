#!/usr/bin/env python3
"""Writes additive_fft.s: layers of the additive FFT over GF(2)[X]/(X^64 + X^4 + X^3 + X + 1), two words a register.

Run as `python3 make_additive_fft.py`. It imports IV, W, merge and rounds from make_blake3.py in the same folder, and
writes additive_fft.s next to this file.

A factor t is stored as (t, mu) with mu = floor(t X^64 / P): the high word of h mu is the quotient of h t
(Barrett's method). The factor of group g in a layer is base + even[g]. A butterfly on registers l, h first sets
l to l + h t, reduced modulo P, and then h to h + l. Products alternate with other operations, since one pipe alone
multiplies.

fft_pass1, 2, 3(x0 data, x1 bytes between streams, x2 bytes in a stream, x3 groups, x4 even, x5 g, x6 bases,
x7 source - data, [sp] skip, [sp + 8] next):
  1 to 3 layers on 2, 4 or 8 streams, for groups g, g + 1, ..; after a group all streams move on by skip more bytes.
  Each step of the loop prefetches a line from next on, and two lines ahead in each stream.
fft_bottom(x0 16 points of 64 bytes, x1, x2 rows for the low and high halves of a point, x4 even, x5 g, x6 bases):
  the last three layers; 32-bit piece i of point j goes to lane j of row i.
fft_bottom_twice: the same for 8 points, each of which fills two lanes.
fft_bottom_hash, fft_bottom_twice_hash: the same, and in the integer unit lane 15 of a BLAKE3 call with length 64 and
  flags 27; x3 points to the addresses of its key, which is replaced, and of its message, and to its counter."""

from itertools import zip_longest
from make_blake3 import IV, W, merge, rounds

# Vector registers: A = v16..v23 hold the data of a butterfly network.
# T = seven pairs (v0, v1) .. (v12, v13): for the factors of three layers (1 + 2 + 4), the first register of a pair
# holds (t, mu) and the second the same words swapped, (mu, t).
# R = v14 holds 27 in both lanes, the low word X^4 + X^3 + X + 1 of P.
# TMP = v24..v31 are scratch; before the network, v24, v25, v26 hold the bases of layers 0, 1, 2.
A, T, R, TMP = (
    list(range(16, 24)),
    [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13)],
    14,
    list(range(24, 32)),
)
# Prologue: 64 bytes of stack, with d8..d15 saved at sp + 0 .. sp + 48.
SAVE = ["sub sp,sp,#64"] + [f"stp d{8 + 2 * i},d{9 + 2 * i},[sp,#{16 * i}]" for i in range(4)]
# Epilogue: restore d8..d15, free the stack and return.
BACK = [x.replace("stp", "ldp") for x in SAVE[1:]] + ["add sp,sp,#64", "ret"]


def halves(i, l, h, f):
    """Return (products, finish) for butterfly i on registers v{l}, v{h} with the factor in T[f].

    Even i uses v24..v27 and odd i v28..v31 as scratch, so the products of one butterfly can run while the
    previous one finishes. The products are h.lo mu, h.hi mu, h.lo t, h.hi t, then the high word of each
    h mu (the quotient) times 27. The finish adds these up, keeps the low word of each lane (h t mod P),
    adds it to l, and adds the new l to h.
    """
    q0, q1, p0, p1 = TMP[4 * (i % 2) :][:4]
    return (
        [
            f"pmull v{q0}.1q,v{h}.1d,v{T[f][1]}.1d",  # q0 = h.lo * mu
            f"pmull2 v{q1}.1q,v{h}.2d,v{T[f][0]}.2d",  # q1 = h.hi * mu
            f"pmull v{p0}.1q,v{h}.1d,v{T[f][0]}.1d",  # p0 = h.lo * t
            f"pmull2 v{p1}.1q,v{h}.2d,v{T[f][1]}.2d",  # p1 = h.hi * t
            f"pmull2 v{q0}.1q,v{q0}.2d,v{R}.2d",  # quotient of lane 0 times 27
            f"pmull2 v{q1}.1q,v{q1}.2d,v{R}.2d",  # quotient of lane 1 times 27
        ],
        [
            f"eor v{q0}.16b,v{q0}.16b,v{p0}.16b",
            f"eor v{q1}.16b,v{q1}.16b,v{p1}.16b",
            f"zip1 v{q0}.2d,v{q0}.2d,v{q1}.2d",  # low words: h t mod P in both lanes
            f"eor v{l}.16b,v{l}.16b,v{q0}.16b",  # l += h t
            f"eor v{h}.16b,v{h}.16b,v{l}.16b",  # h += l
        ],
    )


def network(k):
    """Return (steps, butterflies) for k = 1, 2 or 3 layers on the eight registers A.

    butterflies lists (l, h, f) as register numbers and an index into T. Step i has the products of butterfly i
    between the other operations of butterfly i - 1, so there is one step more than butterflies.
    """
    # (low, high, factor) as indices into A and T; the three layers use factors 0, then 1 and 2, then 3 to 6.
    butterflies = {
        3: [
            (0, 4, 0),
            (2, 6, 0),
            (1, 5, 0),
            (3, 7, 0),
            (0, 2, 1),
            (4, 6, 2),
            (1, 3, 1),
            (5, 7, 2),
            (0, 1, 3),
            (2, 3, 4),
            (4, 5, 5),
            (6, 7, 6),
        ],
        2: [(0, 4, 0), (1, 5, 0), (2, 6, 0), (3, 7, 0), (0, 2, 1), (1, 3, 1), (4, 6, 2), (5, 7, 2)],
        1: [(0, 4, 0), (1, 5, 0), (2, 6, 0), (3, 7, 0)],
    }[k]
    butterflies = [(A[l], A[h], f) for l, h, f in butterflies]
    parts = [([], [])] + [halves(i, *x) for i, x in enumerate(butterflies)] + [([], [])]
    # Alternate the lines of p (products) and e (finishing operations), dropping the gaps.
    interleave = lambda p, e: [x for y in zip_longest(p, e) for x in y if x]
    return [interleave(parts[i + 1][0], parts[i][1]) for i in range(len(butterflies) + 1)], butterflies


def pointers(k):
    """Set x15, x16, x17 to even + g * 16, * 32, * 64 (x4 even, x5 g): the factors of group g in layers 0, 1, 2."""
    return [f"add x{15 + l},x4,x5,lsl #{4 + l}" for l in range(k)]


def factors(k):
    """Load the factors of the next group for k layers into T, and advance x15, x16, x17 through even.

    v24.. get the bases of the layers from x6; layer l has 2^l factors, each base + even, stored in the first
    register of its pair in T; the second register gets the two words swapped.
    """
    asm = [f"ldr q{24 + l},[x6,#{16 * l}]" for l in range(k)] + ["ldr q0,[x15],#16"]
    if k > 1:
        asm += ["ldr q2,[x16]", "ldr q4,[x16,#16]", "add x16,x16,#32"]
    if k > 2:
        asm += [f"ldr q{6 + 2 * i},[x17,#{16 * i}]" for i in range(4)] + ["add x17,x17,#64"]
    count = (1 << k) - 1
    # Factor i belongs to layer bit_length(i + 1) - 1.
    asm += [f"eor v{T[i][0]}.16b,v{T[i][0]}.16b,v{24 + (i + 1).bit_length() - 1}.16b" for i in range(count)]
    return asm + [f"ext v{T[i][1]}.16b,v{T[i][0]}.16b,v{T[i][0]}.16b,#8" for i in range(count)]


# Common start: save d8..d15 and put 27 in both lanes of v14.
START = SAVE + ["mov x9,#27", f"dup v{R}.2d,x9"]


def fft_pass(k):
    """Code of fft_pass{k}: k layers on 2^k streams, each stream taking 8 / 2^k registers of A.

    Registers: x0, x8, x9, .. point to the streams in data; loads read at stream + x7, while stores write back at
    the stream and advance it. x15..x17 run through even; x4 holds skip (from [sp + 64] after the prologue), x5 the
    bytes left of a stream in the group, x3 the groups left. x30 holds x7 + 128, the offset of the prefetches two
    lines ahead; the return address is kept in d15. next ([sp + 72]) is tracked in x14, or in x1 with 8 streams,
    where x14 is a stream and x1 is free; with fewer streams x1 is scratch for the loads.
    """
    streams, per = 1 << k, 8 >> k  # streams, and registers a stream
    ptr = [0, 8, 9, 10, 11, 12, 13, 14][:streams]
    asm = START + pointers(k) + ["ldr x4,[sp,#64]"] + [f"add x{ptr[j]},x{ptr[j - 1]},x1" for j in range(1, streams)]
    ahead = 1 if per == 1 else 14
    asm += [f"ldr x{ahead},[sp,#72]", "fmov d15,x30", "add x30,x7,#128", "1:"] + factors(k) + ["mov x5,x2", "2:"]
    # Load the high halves first, in the order in which the first layer multiplies them.
    order = sorted(range(streams), key=lambda j: (j < streams // 2, j % 2, j))
    if per == 1:
        asm += [f"ldr q{A[j]},[x{ptr[j]},x7]" for j in order]
    for j in order if per > 1 else []:
        asm += [f"add x1,x{ptr[j]},x7"] + [
            f"ldp q{A[per * j + i]},q{A[per * j + i + 1]},[x1,#{16 * i}]" for i in range(0, per, 2)
        ]
    steps, butterflies = network(k)
    stored = set()
    for i, code in enumerate(steps):
        # Step 0 prefetches a line of next and moves on; step i = 1 .. streams prefetches stream i - 1 ahead.
        extra = (
            [f"prfm pldl2keep,[x{ahead}]", f"add x{ahead},x{ahead},#64"]
            if i == 0
            else [f"prfm pldl1keep,[x{ptr[i - 1]},x30]"] if i <= streams else []
        )
        asm += code[:1] + extra[:1] + code[1:2] + extra[1:] + code[2:]
        # Registers that butterflies i, i + 1, .. still use; a stream is stored as soon as it has none of them.
        later = {r for l, h, f in butterflies[i:] for r in (l, h)}
        for j in range(streams):
            regs = A[per * j : per * j + per]
            if j in stored or later & set(regs):
                continue
            stored.add(j)
            if per == 1:
                asm.append(f"str q{regs[0]},[x{ptr[j]}],#16")
            else:
                asm += [f"stp q{regs[i]},q{regs[i + 1]},[x{ptr[j]}],#32" for i in range(0, per, 2)]
    # After a group, every stream moves on by skip; then restore the return address.
    asm += (
        [f"subs x5,x5,#{16 * per}", "b.ne 2b"]
        + [f"add x{x},x{x},x4" for x in ptr]
        + ["subs x3,x3,#1", "b.ne 1b", "fmov x30,d15"]
    )
    return asm + BACK


def bottom(twice):
    """Code of fft_bottom (twice false) or fft_bottom_twice (twice true): the last three layers, then a transpose.

    The outer loop treats 8 points of 64 bytes from x0 as one group (twice without twice, once with twice), x3 being
    the byte offset of its lanes in a row (0, then 32). The inner loop, counted by x5, takes 16 bytes of each point:
    A[j] holds point j, and after the network the transpose writes 4 rows through x8, which starts at x1 + x3 and
    becomes x9 = x2 + x3 after two turns, for the high halves of the points.
    """
    asm = START + pointers(3) + ["mov x3,#0", "1:"] + factors(3) + ["add x8,x1,x3", "add x9,x2,x3", "mov x5,#4", "2:"]
    asm += (
        [f"ldr q{A[j]},[x0,#{64 * j}]" for j in (4, 6, 0, 2, 5, 7, 1, 3)] + ["add x0,x0,#16"] + sum(network(3)[0], [])
    )
    asm += transposed(twice, 8, 0)
    asm += ["add x8,x8,#256", "subs x5,x5,#1", "cmp x5,#2", "csel x8,x9,x8,eq", "cbnz x5,2b"]
    if not twice:
        # Past the other 7 points of the 8 just done; the next 8 points go to lanes 8..15.
        asm += ["add x0,x0,#448", "add x3,x3,#32", "cmp x3,#64", "b.ne 1b"]
    return asm + BACK


def transposed(twice, out, at):
    """Write the 32-bit pieces of A, which holds 16 bytes of points 0..7, to four 64-byte rows at x{out} + at.

    Without twice, piece i of point j goes to lane j of row i (32 bytes a row). With twice, each piece is
    written to two adjacent lanes: points 0..3 fill lanes 0..7 and points 4..7 lanes 8..15.
    v24..v31 are scratch.
    """
    tmp, asm = TMP, []
    if twice:
        for u in (0, 4):
            quad = A[u : u + 4]
            # Interleave the pieces of two points, then zip each with itself to double every piece.
            asm += [f"zip{1 + i % 2} v{tmp[i]}.4s,v{quad[i // 2 * 2]}.4s,v{quad[i // 2 * 2 + 1]}.4s" for i in range(4)]
            asm += [f"zip{1 + i % 2} v{quad[i]}.4s,v{tmp[i // 2]}.4s,v{tmp[i // 2]}.4s" for i in range(4)]
            asm += [f"zip{1 + i % 2} v{tmp[4 + i]}.4s,v{tmp[2 + i // 2]}.4s,v{tmp[2 + i // 2]}.4s" for i in range(4)]
            asm += [f"stp q{quad[i]},q{tmp[4 + i]},[x{out},#{at + 64 * i + 8 * u}]" for i in range(4)]
        return asm
    # A 4 x 4 transpose of 32-bit pieces within A[0..3] and within A[4..7].
    asm += [f"trn{1 + i % 2} v{tmp[i]}.4s,v{A[i // 2 * 2]}.4s,v{A[i // 2 * 2 + 1]}.4s" for i in range(8)]
    asm += [
        f"zip{1 + i // 2} v{A[u + i]}.2d,v{tmp[u + i % 2]}.2d,v{tmp[u + 2 + i % 2]}.2d"
        for i in range(4)
        for u in (0, 4)
    ]
    return asm + [f"stp q{A[i]},q{A[4 + i]},[x{out},#{at + 64 * i}]" for i in range(4)]


def bottom_hash(twice):
    """Code of fft_bottom_hash or fft_bottom_twice_hash: bottom(twice) unrolled, merged with one BLAKE3 call.

    Stack (192 bytes): d8..d15 at 0, x19..x30 at 64, the pointers x15, x16, x17 into even at 160, 168, 176, and the
    bases x6 at 184. x27 is scratch, x28 the key, x30 the message. The vector code handles 8 points per half (two
    halves, or one with twice), loads the factors of group g + half straight from even, and writes 16-byte columns
    0, 1 to rows at x1 and columns 2, 3 at x2. The integer code works on lane 15 (byte 60 of each 64-byte row) of
    the key and message. The state is held in the registers W and the counter read from [x3 + 16]; the first half
    of the output overwrites the key.
    """
    save_x = [f"stp x{19 + 2 * i},x{20 + 2 * i},[sp,#{64 + 16 * i}]" for i in range(6)]
    asm = (
        ["sub sp,sp,#192"]
        + SAVE[1:]
        + save_x
        + START[-2:]
        + pointers(3)
        + ["stp x15,x16,[sp,#160]", "stp x17,x6,[sp,#176]"]
    )
    asm += ["ldp x28,x30,[x3]", f"ldp w{W[12]},w{W[13]},[x3,#16]"]
    vec = []
    for half in range(1 if twice else 2):
        # The bases are reloaded for each half, since the network uses v24..v31 as scratch.
        vec += ["ldr x27,[sp,#184]"] + [f"ldr q{24 + layer},[x27,#{16 * layer}]" for layer in range(3)]
        for layer in range(3):
            vec += [f"ldr x27,[sp,#{160 + 8 * layer}]"] + [
                f"ldr q{T[(1 << layer) - 1 + i][0]},[x27,#{16 * ((half << layer) + i)}]" for i in range(1 << layer)
            ]
        vec += factors(3)[-14:]  # add the bases and make the swapped copies
        for column in range(4):
            vec += [f"ldr q{A[j]},[x0,#{512 * half + 64 * j + 16 * column}]" for j in (4, 6, 0, 2, 5, 7, 1, 3)] + sum(
                network(3)[0], []
            )
            vec += transposed(twice, 1 + column // 2, 256 * (column % 2) + 32 * half)
    # Message words 0..3 stay in these registers; later words are loaded right before their use.
    msg = [3, 4, 5, 29]

    def step(i, a, b, c, d, m, u):
        """Half u of a G function on state words a, b, c, d with message word m:
        a += b + m; d = (d ^ a) ror 16 or 8; c += d; b = (b ^ c) ror 12 or 7.
        Word m > 3 is loaded into w(23 + i) first; otherwise the first entry is None."""
        a, b, c, d = (f"w{W[x]}" for x in (a, b, c, d))
        return [
            f"ldr w{23 + i},[x30,#{64 * m + 60}]" if m > 3 else None,
            f"add {a},{a},{b}",
            f"add {a},{a},w{23 + i if m > 3 else msg[m]}",
            f"eor {d},{d},{a}",
            f"ror {d},{d},#{(16, 8)[u]}",
            f"add {c},{c},{d}",
            f"eor {b},{b},{c}",
            f"ror {b},{b},#{(12, 7)[u]}",
        ]

    # State: words 0..7 from the key, 8..11 the IV, 12, 13 the counter, 14 the length 64, 15 the flags 27.
    scalar = [f"ldr w{msg[i]},[x30,#{64 * i + 60}]" for i in range(4)] + [
        f"ldr w{W[i]},[x28,#{64 * i + 60}]" for i in range(8)
    ]
    scalar += [f"mov w{W[8 + i]},#{IV[i] & 65535}" for i in range(4)] + [
        f"movk w{W[8 + i]},#{IV[i] >> 16},lsl #16" for i in range(4)
    ]
    scalar += (
        [f"mov w{W[14]},#64", f"mov w{W[15]},#27"]
        + rounds(step)
        + [f"eor w{W[i]},w{W[i]},w{W[i + 8]}" for i in range(8)]
    )
    scalar += [f"str w{W[i]},[x28,#{64 * i + 60}]" for i in range(8)]
    return asm + merge(vec, scalar) + [x.replace("stp", "ldp") for x in SAVE[1:] + save_x] + ["add sp,sp,#192", "ret"]


lines = [".text"]
for name, code in [(f"fft_pass{k}", fft_pass(k)) for k in (1, 2, 3)] + [
    ("fft_bottom", bottom(False)),
    ("fft_bottom_twice", bottom(True)),
    ("fft_bottom_hash", bottom_hash(False)),
    ("fft_bottom_twice_hash", bottom_hash(True)),
]:
    # hint #34 is bti c, the landing pad for calls through pointers
    lines += [f".global {name}", f".type {name},%function", ".p2align 4", f"{name}:", "hint #34"]
    lines += code + [f".size {name},.-{name}"]
open(__file__.replace("make_additive_fft.py", "additive_fft.s"), "w").write(
    "// written by make_additive_fft.py\n" + "\n".join(lines) + "\n"
)
