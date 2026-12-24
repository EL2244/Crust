#!/usr/bin/env python3
"""Write the x86-64 assembly of FrodoKEM's routines, x86_64/*.s, or with --check compare it.

lean/ proves each routine from its bytes. lean/tools/programs.py reads the structure of a routine
from the text: the commas of the first line count the arguments, a mov to N(%rsp) writes a slot of
the frame and a vpbroadcastq from it with the vmovq that follows reads one, a loop is a label and a
jne back to it, a jump forward passes over a block, "// part NAME" names the straight run that
follows, and "// {" and "// }" group what is between them. A part of one name has one text in every
routine, and is proved once.

No word that is loaded into a general register or the flags reaches an address, a jump or a register
of the caller: on Zen 3 and Zen 4 such a load can hand on another word of the cache for a moment, and
time then follows that word. Pointers and counts come back from the frame by way of a vector
register. tools/reload/lint.py checks the rule.

Matrices are arrays of 16-bit words, row after row, and the arithmetic is modulo 2^16.
"""

import itertools
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent / "x86_64"
RHO = [
    0,
    1,
    62,
    28,
    27,
    36,
    44,
    6,
    55,
    20,
    3,
    10,
    43,
    25,
    39,
    41,
    45,
    15,
    21,
    8,
    18,
    2,
    61,
    56,
    14,
]


def round_constants():
    """The 24 round constants of Keccak-f[1600]."""
    found, register = [], 1
    for _ in range(24):
        constant = 0
        for j in range(7):
            constant |= (register & 1) << ((1 << j) - 1)
            register = ((register << 1) ^ (0x71 if register & 0x80 else 0)) & 0xFF
        found.append(constant)
    return found


def source(x, y):
    """The lane that pi moves to (x, y)."""
    return (x + 3 * y) % 5 + 5 * x


def x_(i):
    return f"%xmm{i}"


def y_(i):
    return f"%ymm{i}"


def z_(i):
    return f"%zmm{i}"


def part(name, code):
    return [f"// part {name}", *code]


def group(code):
    return ["// {", *code, "// }"]


def loop(label, code):
    return [f"@{label}:", *code, f"jne @{label}"]


def over(jump, label, code):
    return [f"{jump} @{label}", *code, f"@{label}:"]


def zero(registers):
    return [f"vpxor {x_(i)}, {x_(i)}, {x_(i)}" for i in registers]


def leave(evex):
    """The end of every routine. One that uses EVEX clears the registers that only EVEX names."""
    if not evex:
        return part("leave_vex", ["vzeroupper"])
    return part(
        "leave_evex",
        [*(f"vpxorq {x_(i)}, {x_(i)}, {x_(i)}" for i in range(16, 32)), "vzeroupper"],
    )


def mac(m, a, acc):
    """acc += the products of the word pairs of m and a, in 32-bit lanes."""
    return [f"vpdpwssd {z_(m)}, {z_(a)}, {z_(acc)}"]


def narrow(code):
    """The code on the low 256 bits of the same registers."""
    return [line.replace("%zmm", "%ymm") for line in code]


def fold(low, high, a, b, t):
    """a = low(a, b) + high(a, b), in 16-bit lanes."""
    return [f"{low} {b}, {a}, {t}", f"{high} {b}, {a}, {a}", f"vpaddw {t}, {a}, {a}"]


def sample():
    code = [
        "add %rdi, %rdx",
        *(f"vpbroadcastw {2 * i}(%rsi), {y_(4 + i)}" for i in range(12)),
    ]
    body = [
        "vmovdqu (%rdi), %ymm0",
        "vpsrlw $1, %ymm0, %ymm1",
        "vpsllw $15, %ymm0, %ymm0",
    ]
    body += ["vpsraw $15, %ymm0, %ymm0", "vpcmpgtw %ymm4, %ymm1, %ymm2"]
    for i in range(1, 12):
        body += [f"vpcmpgtw {y_(4 + i)}, %ymm1, %ymm3", "vpaddw %ymm3, %ymm2, %ymm2"]
    body += [
        "vpsubw %ymm2, %ymm0, %ymm2",
        "vpxor %ymm0, %ymm2, %ymm2",
        "vmovdqu %ymm2, (%rdi)",
    ]
    return (
        code + loop("word", [*body, "add $32, %rdi", "cmp %rdx, %rdi"]) + leave(False)
    )


def rows_as_avx2():
    """rdi out, rsi s, rdx rows, rcx n, r8 stride, r9 count of rows."""
    start = [
        "add %rcx, %rcx",
        "lea (%rcx,%rcx,2), %r10",
        "shl $4, %r9",
        "add %rdi, %r9",
    ]
    step = ["vmovdqu (%rdx), %ymm8"]
    for k in range(8):
        at = ("%rsi", "%r11")[k // 4] + ("", ",%rcx", ",%rcx,2", ",%r10")[k % 4]
        step += [f"vpmullw ({at}), %ymm8, %ymm9", f"vpaddw %ymm9, {y_(k)}, {y_(k)}"]
    step += ["add $32, %rsi", "add $32, %r11", "add $32, %rdx", "cmp %rax, %rsi"]
    end = []
    for size, d in (("wd", 1), ("dq", 2), ("qdq", 4)):
        for a in range(0, 8, 2 * d):
            end += fold(f"vpunpckl{size}", f"vpunpckh{size}", y_(a), y_(a + d), "%ymm8")
    end += [
        "vextracti128 $1, %ymm0, %xmm8",
        "vpaddw %xmm8, %xmm0, %xmm0",
        "vmovdqu %xmm0, (%rdi)",
    ]
    end += [
        "sub %rcx, %rsi",
        "sub %rcx, %rdx",
        "add %r8, %rdx",
        "add $16, %rdi",
        "cmp %r9, %rdi",
    ]
    head = [*zero(range(8)), "lea (%rsi,%rcx,4), %r11", "lea (%rsi,%rcx), %rax"]
    row = (
        part("as2_head", head)
        + loop("as_column", part("as2_step", step))
        + part("as2_end", end)
    )
    return group(part("as2_start", start) + loop("as_row", row))


def rows_sa_avx2():
    """rdi out, rsi s, rdx rows, rcx n, r8 stride: four rows, and two rows of out a pass."""
    start = ["add %rcx, %rcx", "lea (%r8,%r8,2), %r10", "lea (%rdi,%rcx,8), %r9"]
    out = ("(%rdi)", "(%rdi,%rcx)")
    head, step = [], []
    for k, at in enumerate(("(%rsi)", "(%rsi,%rcx)")):
        head += [f"vpbroadcastq {at}, %ymm8", "vpunpcklwd %ymm8, %ymm8, %ymm8"]
        head += [f"vpshufd ${0x55 * i:#x}, %ymm8, {y_(4 * k + i)}" for i in range(4)]
        step += [
            f"vpmullw (%rdx), {y_(4 * k)}, %ymm11",
            f"vpaddw {out[k]}, %ymm11, {y_(8 + k)}",
        ]
    for i, at in ((1, "(%rdx,%r8)"), (2, "(%rdx,%r8,2)"), (3, "(%rdx,%r10)")):
        step.append(f"vmovdqu {at}, %ymm10")
        for k in range(2):
            step += [
                f"vpmullw %ymm10, {y_(4 * k + i)}, %ymm11",
                f"vpaddw %ymm11, {y_(8 + k)}, {y_(8 + k)}",
            ]
    step += [f"vmovdqu {y_(8 + k)}, {out[k]}" for k in range(2)]
    step += ["add $32, %rdi", "add $32, %rdx", "cmp %rax, %rdi"]
    end = [
        "add %rcx, %rdi",
        "sub %rcx, %rdx",
        "lea (%rsi,%rcx,2), %rsi",
        "cmp %r9, %rdi",
    ]
    head.append("lea (%rdi,%rcx), %rax")
    pair = (
        part("sa2_head", head)
        + loop("sa_column", part("sa2_step", step))
        + part("sa2_end", end)
    )
    return group(part("sa2_start", start) + loop("sa_pair", pair))


# zmm31 holds 0x0000ffff in each 32-bit lane.
MASK = ["vpternlogq $0xff, %zmm31, %zmm31, %zmm31", "vpsrld $16, %zmm31, %zmm31"]


def blend(low, high, d):
    """d, which is low or high, takes the low word of each lane of low and the high word of high."""
    if d == low:
        return f"vpternlogq $0xe4, %zmm31, {z_(high)}, {z_(d)}"
    return f"vpternlogq $0xd8, %zmm31, {z_(low)}, {z_(d)}"


def rows_as_avx512(vl):
    """As rows_as_avx2, four rows by four rows of s a pass. Where 32 does not divide n, the first 16
    columns go alone. vl is the variant of 256 bits, 16 columns a step."""

    def step(width, size):
        code = [
            f"vmovdqu64 ({('%rdx', '%rax')[g // 2]}{',%r8' * (g % 2)}), %{width}{16 + g}"
            for g in range(4)
        ]
        for k in range(4):
            code.append(
                f"vmovdqu64 ({('%rsi', '%r10')[k // 2]}{',%rcx' * (k % 2)}), %{width}{20 + k}"
            )
            for g in range(4):
                code += mac(20 + k, 16 + g, 4 * g + k)
        return code + [f"add ${size}, {p}" for p in ("%rsi", "%r10", "%rdx", "%rax")]

    low, high = (f"vshufi64x2 ${i}," for i in (("0", "3"), ("0x88", "0xdd"))[not vl])
    head = [
        "vmovdqa64 %zmm0, %zmm30",
        "lea (%rsi,%rcx,2), %r10",
        "lea (%rdx,%r8,2), %rax",
    ]
    head += zero(range(16))
    odd = ["mov %rcx, %r11", "and $32, %r11", "cmp $0, %r11"]
    mid = ["mov %rcx, %r11", "shr $6, %r11", "shl $6, %r11", "add %rdx, %r11"]
    end = []
    for i in range(0, 16, 2):
        end += [f"vpslld $16, {z_(i + 1)}, {z_(i + 1)}", blend(i, i + 1, i)]
    for i in range(0, 16, 4):
        end += fold("vpunpckldq", "vpunpckhdq", z_(i), z_(i + 2), z_(i + 1))
    for i in (0, 4):
        end += fold("vpunpcklqdq", "vpunpckhqdq", z_(i), z_(i + 8), z_(i + 1))
    end += fold(low, high, z_(0), z_(4), z_(1))
    end += [
        "lea (%r10,%rcx), %rsi",
        "sub %rcx, %rdx",
        "sub $1, %r9",
        "mov %r9, %r11",
        "and $1, %r11",
    ]
    end += ["cmp $0, %r11"]
    store = ["vpunpcklqdq %zmm0, %zmm30, %zmm2", "vpunpckhqdq %zmm0, %zmm30, %zmm3"]
    if vl:
        store += ["vmovdqu64 %zmm2, (%rdi)", "vmovdqu64 %zmm3, 32(%rdi)"]
    else:
        store += [*fold(low, high, z_(2), z_(3), z_(1)), "vmovdqu64 %zmm2, (%rdi)"]
    store += [
        "mov %rcx, %r11",
        "shl $3, %r11",
        "sub %r11, %rsi",
        "lea (%rdx,%r8,4), %rdx",
        "add $64, %rdi",
        "cmp $0, %r9",
    ]
    start = ["add %rcx, %rcx", "shr $1, %r9", *MASK]
    if vl:
        half = [*head, "lea (%rdx,%rcx), %r11"]
        half += loop("column", [*step("ymm", 32), "cmp %r11, %rdx"]) + end
        return narrow(start + loop("quad", loop("half", half) + store)) + leave(True)
    half = part("as5_head", head + odd) + over(
        "je", "even", part("as5v_odd", step("ymm", 32))
    )
    half += part("as5_mid", mid) + loop(
        "column", part("as5v_step", [*step("zmm", 64), "cmp %r11, %rdx"])
    )
    half += part("as5_end", end)
    return (
        part("as5_start", start)
        + loop("quad", loop("half", half) + part("as5_store", store))
        + leave(True)
    )


def rows_sa_avx512(vl):
    """As rows_sa_avx2, with eight rows. Two rows are paired in 32-bit lanes, even columns in one
    register and odd columns in the next. Where 32 does not divide n, the first 16 columns go alone.
    vl is the variant of 256 bits, 16 columns a step."""

    def block(width, size, last):
        head = ["mov %rdx, %rax", "lea (%rdx,%r8), %r10"]
        for p in range(4):
            u, v, index = 16 + 2 * p, 17 + 2 * p, ",%r8,2" * (p % 2)
            if p == 2:
                head += ["lea (%rax,%r8,4), %rax", "lea (%r10,%r8,4), %r10"]
            head += [
                f"vmovdqu64 (%rax{index}), %{width}24",
                f"vmovdqu64 (%r10{index}), %{width}25",
            ]
            head += [f"vpslld $16, %zmm25, {z_(u)}", f"vpsrld $16, %zmm24, {z_(v)}"]
            head += [blend(24, u, u), blend(v, 25, v)]
        head += ["mov %rsi, %rax", "mov %rdi, %r10"]
        row = [f"vmovdqu64 (%r10), %{width}0", "vpsrld $16, %zmm0, %zmm1"]
        for p in range(4):
            row += [f"vpbroadcastd {4 * p}(%rax), {z_(8 + p)}"]
            row += mac(8 + p, 16 + 2 * p, 0) + mac(8 + p, 17 + 2 * p, 1)
        row += [
            "vpslld $16, %zmm1, %zmm1",
            blend(0, 1, 0),
            f"vmovdqu64 %{width}0, (%r10)",
        ]
        row += ["add %rcx, %rax", "add %rcx, %r10", "cmp %r9, %rax"]
        end = [f"add ${size}, %rdi", f"add ${size}, %rdx", *last]
        if vl:
            return head + loop("row", row) + end
        return (
            part(f"sa5_head_{width}", head)
            + loop(f"row_{width}", part(f"sa5v_row_{width}", row))
            + part(f"sa5_end_{width}", end)
        )

    start = ["add %rcx, %rcx", "lea (%rsi,%rcx,8), %r9", "lea (%rdx,%rcx), %r11", *MASK]
    if vl:
        columns = loop("column", block("ymm", 32, ["cmp %r11, %rdx"]))
        return narrow(start + columns) + leave(True)
    start += ["mov %rcx, %rax", "and $32, %rax", "cmp $0, %rax"]
    code = part("sa5_start", start) + over("je", "even", block("ymm", 32, []))
    return code + loop("column", block("zmm", 64, ["cmp %r11, %rdx"])) + leave(True)


# The order of the instructions of a round, found by timing. Any order that keeps the dependences
# computes the same.
ROWS_ORDER = [
    3, 4, 0, 1, 9, 12, 2, 6, 7, 10, 13, 5, 8, 17, 18, 15, 14, 11, 16, 19, 21, 22, 28, 20, 23, 24,
    27, 25, 26, 30, 31, 29, 32, 35, 36, 33, 37, 34, 38, 39, 40, 46, 44, 41, 42, 47, 45, 43, 48,
    49, 53, 50, 52, 51, 54, 55, 59, 63, 61, 56, 62, 57, 58, 64, 65, 68, 66, 60, 67, 69, 70, 71,
    72, 73, 74, 75, 78, 76, 81, 79, 82, 83, 77, 85, 80, 84, 86, 87, 88, 96, 94, 89, 90, 91, 92,
    95, 93, 98, 97, 99, 100, 101, 103, 104, 105, 102, 106, 107, 108, 109,
]  # fmt: skip


def swap(lane):
    """A round leaves a lane in the register of lane swap(lane). Twice is the identity."""
    x, y = lane % 5, lane // 5
    return source((2 * x + 3 * y) % 5, y)


def rows_round(odd, constant):
    w = [swap(lane) if odd else lane for lane in range(25)]
    c, d, t, code = [25, 26, 27, 28, 29], [30, 31, 28, 29, 25], [26, 27], []
    for x in range(5):
        code.append(f"vmovdqa64 {z_(w[x])}, {z_(c[x])}")
        code += [
            f"vpternlogq $0x96, {z_(w[x + 5 * y + 5])}, {z_(w[x + 5 * y])}, {z_(c[x])}"
            for y in (1, 3)
        ]
    for x in (0, 1, 4, 3, 2):
        code += [f"vprolq $1, {z_(c[(x + 1) % 5])}, {z_(d[x])}"]
        code += [f"vpxorq {z_(c[(x + 4) % 5])}, {z_(d[x])}, {z_(d[x])}"]
    for y in range(5):
        s = [source(x, y) for x in range(5)]
        a, b = [w[lane] for lane in s], [w[swap(x + 5 * y)] for x in range(5)]
        code += [
            f"vpxorq {z_(d[s[x] % 5])}, {z_(a[x])}, {z_(t[0] if x == y == 0 else a[x])}"
            for x in range(5)
        ]
        fixed = next(x for x in range(5) if a[x] == b[x])
        first = 1 if fixed == 0 else 0
        moves, free = [(first, t[first])], a[first]
        while free != b[first]:
            moves.append((b.index(free), free))
            free = a[b.index(free)]
        moves.append((fixed, b[fixed]))
        code += [
            f"vprolq ${RHO[s[x]]}, {z_(a[x])}, {z_(to)}" for x, to in moves if RHO[s[x]]
        ]
        code.append(f"vmovdqa64 {z_(t[first])}, {z_(b[first])}")
        if y == 0:
            code += [
                f"vpbroadcastq {constant}, {z_(b[0])}",
                f"vpxorq {z_(t[0])}, {z_(b[0])}, {z_(b[0])}",
            ]
        else:
            code.append(f"vmovdqa64 {z_(b[1 - first])}, {z_(t[1 - first])}")
        q = b + t
        code += [
            f"vpternlogq $0xd2, {z_(q[x + 2])}, {z_(q[x + 1] if x else t[1])}, {z_(b[x])}"
            for x in range(5)
        ]
    return [code[i] for i in ROWS_ORDER]


def shake_rows_avx512(rows):
    """rdi out, rsi seed, rdx round constants, rcx first row, r8 blocks, r9 stride. Register l holds
    lane l of the eight states, or of four in 256 bits."""
    start = ["mov (%rsi), %rax", "shl $16, %rax", "add %rcx, %rax"]
    for r in range(rows):
        start += [f"mov %rax, {8 * r}(%rdi)", "add $1, %rax"]
    start += [
        "vmovdqu64 (%rdi), %zmm0",
        "vpbroadcastq 6(%rsi), %zmm1",
        "mov 8(%rsi), %rax",
        "shr $48, %rax",
    ]
    start += ["add $0x1f0000, %rax", "vpbroadcastq %rax, %zmm2"]
    start += [f"vpxorq {x_(i)}, {x_(i)}, {x_(i)}" for i in range(3, 25) if i != 20]
    start += [
        "movabs $0x8000000000000000, %rax",
        "vpbroadcastq %rax, %zmm20",
        "xor %ecx, %ecx",
    ]
    rounds = part(f"rows{rows}_even", rows_round(0, "(%rdx,%rax)")) + part(
        f"rows{rows}_odd", rows_round(1, "8(%rdx,%rax)")
    )
    rounds += part("rows8_count", ["add $16, %rax", "cmp $192, %rax"])
    out = ["lea (%rdi,%r9), %rsi", "lea (%rdi,%r9,4), %r10", "lea (%rsi,%r9,4), %r11"]
    out = out[: rows // 2 - 1]
    for i in range(0, 21, 2):
        for h, (p, q) in enumerate((("%rdi", "%r10"), ("%rsi", "%r11"))):
            at = (f"({p})", f"({p},%r9,2)", f"({q})", f"({q},%r9,2)")
            out += [f"vpunpck{'lh'[h]}qdq {z_(i + 1)}, {z_(i)}, {z_(30 + h)}"]
            out += [f"vmovdqu64 {x_(30 + h)}, {8 * i}{at[0]}"]
            out += [
                f"vextracti32x4 ${lane}, {z_(30 + h)}, {8 * i}{at[lane]}"
                for lane in range(1, rows // 2)
            ]
    out += ["add $168, %rdi", "add $1, %rcx", "cmp %r8, %rcx"]
    code = start + loop("block", ["xor %eax, %eax", *loop("round", rounds), *out])
    return (code if rows == 8 else narrow(code)) + leave(True)


# The frame of shake_rows4_avx2, from the first multiple of 32 in it: two copies of the four states,
# and the masks with which vpshufb rotates by 8 and by 56.
STATES, MASKS, ROWS_FRAME = (0, 800), {8: 1600, 56: 1632}, 1696


def rows_round_avx2(odd, constant):
    """A round from one copy of the states to the other. Registers 0 to 4 hold the parities of the
    columns before it and after it."""
    old, new, code = STATES[odd], STATES[1 - odd], []
    for x in range(5):
        c, d, t = y_((x + 1) % 5), y_(5 + x), y_(10 + x)
        code += [f"vpsrlq $63, {c}, {t}", f"vpsllq $1, {c}, {d}"]
        code += [f"vpxor {y_((x + 4) % 5)}, {t}, {t}", f"vpxor {t}, {d}, {d}"]
    for y in range(5):
        for x in range(5):
            i, b, t = source(x, y), y_(10 + x), y_(15 if y else (x + 1) % 5)
            code.append(f"vpxor {old + 32 * i}(%r10), {y_(5 + i % 5)}, {b}")
            if RHO[i] in MASKS:
                code.append(f"vpshufb {MASKS[RHO[i]]}(%r10), {b}, {b}")
            elif RHO[i]:
                code += [
                    f"vpsllq ${RHO[i]}, {b}, {t}",
                    f"vpsrlq ${64 - RHO[i]}, {b}, {b}",
                ]
                code.append(f"vpor {t}, {b}, {b}")
        for x in range(5):
            u = y_((x, 15, 15, 15, 5 + x)[y])
            code.append(f"vpandn {y_(10 + (x + 2) % 5)}, {y_(10 + (x + 1) % 5)}, {u}")
            code.append(f"vpxor {y_(10 + x)}, {u}, {u}")
            if x == y == 0:
                code += [f"vpbroadcastq {constant}, %ymm15", f"vpxor %ymm15, {u}, {u}"]
            code.append(f"vmovdqu {u}, {new + 32 * (x + 5 * y)}(%r10)")
            code += [f"vpxor {u}, {y_(x)}, {y_(x)}"] if y else []
    return code


def shake_rows4_avx2():
    """As shake_rows_avx512(4), with the states in the frame, at r10."""
    start = [
        f"sub ${ROWS_FRAME}, %rsp",
        "lea 31(%rsp), %r10",
        "shr $5, %r10",
        "shl $5, %r10",
    ]
    for count, at in MASKS.items():
        for half in range(2):
            mask = sum(8 * half + (b - count // 8) % 8 << 8 * b for b in range(8))
            start.append(f"movabs ${mask:#x}, %rax")
            start += [
                f"mov %rax, {at + 8 * half + 16 * lane}(%r10)" for lane in range(2)
            ]
    lanes = ["mov (%rsi), %rax", "shl $16, %rax", "add %rcx, %rax"]
    for r in range(4):
        lanes += [f"mov %rax, {8 * r}(%r10)", "add $1, %rax"]
    lanes += ["vpbroadcastq 6(%rsi), %ymm1", "mov 8(%rsi), %rax", "shr $48, %rax"]
    lanes += ["add $0x1f0000, %rax", "vmovq %rax, %xmm2", "vpbroadcastq %xmm2, %ymm2"]
    lanes += ["movabs $0x8000000000000000, %rax", "vmovq %rax, %xmm0"]
    lanes += ["vpbroadcastq %xmm0, %ymm0", *zero([3, 4])]
    for i in range(1, 25):
        lanes.append(f"vmovdqu {y_({1: 1, 2: 2, 20: 0}.get(i, 3))}, {32 * i}(%r10)")
    lanes += ["vpxor (%r10), %ymm0, %ymm0", "xor %ecx, %ecx"]
    rounds = part("rows4a_even", rows_round_avx2(0, "(%rdx,%rax)"))
    rounds += part("rows4a_odd", rows_round_avx2(1, "8(%rdx,%rax)"))
    rounds += part("rows8_count", ["add $16, %rax", "cmp $192, %rax"])
    out = ["lea (%rdi,%r9), %rsi"]
    for i in range(0, 21, 2):
        out.append(f"vmovdqu {32 * i}(%r10), %ymm5")
        for h, p in enumerate(("%rdi", "%rsi")):
            out += [f"vpunpck{'lh'[h]}qdq {32 * i + 32}(%r10), %ymm5, {y_(6 + h)}"]
            out += [f"vmovdqu {x_(6 + h)}, {8 * i}({p})"]
            out += [f"vextracti128 $1, {y_(6 + h)}, {8 * i}({p},%r9,2)"]
    out += ["add $168, %rdi", "add $1, %rcx", "cmp %r8, %rcx"]
    code = start + part("rows4a_lanes", lanes)
    code += loop("block", ["xor %eax, %eax", *loop("round", rounds), *out])
    return [*code, f"add ${ROWS_FRAME}, %rsp", *leave(False)]


# Chi writes a ^ (~b & c) over a copy of one of the three. On AMD's processors the result waits
# less for that operand than for the other two. For each of the three rows of registers: x and the
# operand, 0 to 2, in the order of writing. These and the order were found by timing.
PAIR_CHI = (
    ((3, 1), (2, 2), (4, 0), (0, 0), (1, 2)),
    ((0, 2), (4, 0), (3, 2), (2, 2), (1, 1)),
    ((3, 1), (2, 1), (4, 0), (1, 2), (0, 1)),
)
PAIR_ORDER = [
    3, 9, 0, 1, 10, 11, 2, 4, 5, 12, 13, 14, 15, 16, 6, 29, 20, 7, 8, 18, 27, 25, 22, 19, 23, 24,
    34, 17, 21, 28, 26, 38, 36, 35, 37, 51, 30, 41, 64, 50, 52, 40, 53, 33, 32, 43, 44, 31, 42, 65,
    63, 66, 39, 49, 62, 59, 45, 56, 75, 46, 54, 55, 58, 76, 60, 57, 47, 77, 61, 69, 48, 67, 68, 70,
    71, 72, 73, 74, 79, 78, 81, 82, 80, 83, 84, 85,
]  # fmt: skip


def pair_round():
    """A round of both states, one in each half of the registers. Register x holds lanes (x, 0) and
    (x, 1), register 5 + x lanes (x, 2) and (x, 3), and register 10 + x lane (x, 4) twice.
    """
    code, p, q, s, t = [], range(5), range(5, 10), range(10, 15), range(15, 30)

    def tern(table, d, b, c):
        code.append(f"vpternlogq ${table:#x}, {y_(c)}, {y_(b)}, {y_(d)}")

    for x in range(5):
        code += [
            f"vpxorq {y_(p[x])}, {y_(q[x])}, {y_(t[x])}",
            f"vpshufd $0x4e, {y_(t[x])}, {y_(t[10 + x])}",
        ]
        tern(0x96, t[10 + x], t[x], s[x])
    code += [f"vprolq $1, {y_(t[10 + x])}, {y_(t[5 + x])}" for x in range(5)]
    for b in (p, q, s):
        for x in range(5):
            tern(0x96, b[x], t[10 + (x + 4) % 5], t[5 + (x + 1) % 5])
    for g, rows in enumerate(((0, 1), (2, 3), (4, 4))):
        for x in range(5):
            low, high = ((p, p, q, q, s)[x][source(x, y) % 5] for y in rows)
            if (g, x) != (2, 4):
                code.append(
                    f"vpunpck{'lh'[x % 2]}qdq {y_(high)}, {y_(low)}, {y_(t[5 * g + x])}"
                )
    for g, (b, chi) in enumerate(zip((p, q, s), PAIR_CHI, strict=True)):
        # The last reader of an operand needs no copy: the rotation writes to its register.
        row = list(t[5 * g : 5 * g + 5])
        for i, (x, k) in enumerate(chi):
            if (g, x) != (0, 0) and all((x + k - y) % 5 > 2 for y, _ in chi[i + 1 :]):
                row[(x + k) % 5] = b[x]
        for x in (4, 0, 1, 2, 3):
            u = s[1] if (g, x) == (2, 4) else t[5 * g + x]
            count = (
                f"vprolq ${RHO[source(x, 4)]}"
                if g == 2
                else f"vprolvq {32 * (5 * g + x)}(%rsi)"
            )
            code.append(f"{count}, {y_(u)}, {y_(row[x])}")
        for x, k in chi:
            others = [row[(x + j) % 5] for j in range(3)]
            kept = others.pop(k)
            if g == x == 0:
                code.append(f"vpxorq (%rax), {y_(kept)}, {y_(b[0])}")
            elif kept != b[x]:
                code.append(f"vmovdqa64 {y_(kept)}, {y_(b[x])}")
            tern((0xD2, 0xC6, 0x9C)[k], b[x], *others)
    return [code[i] for i in PAIR_ORDER]


def sponge2():
    """rdi the two states, rsi the table, rdx in, rcx out, r8 blocks, r9 rate in + 2^16 rate out."""

    def places(r, base=0):
        low = base + 8 * (r % 5 + 10 * (r // 5))
        return low, low + (40 if r < 10 else 0)

    def load(r, at, pointer):
        return [
            f"vmovq {at[0]}({pointer}), {x_(r)}",
            f"vpinsrq $1, {at[1]}({pointer}), {x_(r)}, {x_(r)}",
        ]

    def store(r, at, pointer):
        high = [
            f"vpunpckhqdq {x_(r)}, {x_(r)}, %xmm15",
            f"vmovq %xmm15, {at[1]}({pointer})",
        ]
        return [f"vmovq {x_(r)}, {at[0]}({pointer})", *(high if at[1] != at[0] else [])]

    start = ["mov %r9, %r10", "shr $16, %r10", "and $255, %r9", "lea 1088(%rsi), %r11"]
    absorb, absorb_more, squeeze, squeeze_more, end = [], zero([15]), [], [], []
    for r in range(15):
        add, high = (
            f"vpxor %ymm15, {y_(r)}, {y_(r)}",
            f"vextracti128 $1, {y_(r)}, %xmm15",
        )
        start += load(r, places(r), "%rdi") + load(15, places(r, 200), "%rdi")
        start.append(f"vinserti128 $1, %xmm15, {y_(r)}, {y_(r)}")
        end += [*store(r, places(r), "%rdi"), high, *store(15, places(r, 200), "%rdi")]
        # Lanes 0 to 16 are in both rates, and lanes 17 to 20 in the rate of 168 bytes.
        if r < 10:
            absorb += [*load(15, places(r), "%rdx")[: 2 if r < 7 else 1], add]
            squeeze += [high, *store(15, places(r), "%rcx")[: 3 if r < 7 else 1]]
        if 7 <= r <= 10:
            absorb_more += [*load(15, places(r), "%rdx")[r < 10 :], add]
            squeeze_more += [high, *store(15, places(r), "%rcx")[r < 10 :]]
    absorb += ["cmp $168, %r9", *over("jne", "in", absorb_more), "add %r9, %rdx"]
    squeeze += ["cmp $168, %r10", *over("jne", "out", squeeze_more), "add %r10, %rcx"]
    block = ["cmp $0, %r9", *over("je", "permute", absorb), "lea 320(%rsi), %rax"]
    block += loop("round", [*pair_round(), "add $32, %rax", "cmp %r11, %rax"])
    block += [
        "cmp $0, %r10",
        *over("je", "next", squeeze),
        "sub $1, %r8",
        "cmp $0, %r8",
    ]
    return start + loop("block", block) + end + leave(True)


# The scratch, at r14. 25 records of a Keccak state and the constant of the round that follows; what
# a variant keeps; eight rows, of S or of A; and the tables G and F. The state of AES after two
# rounds on the block of (i, j) is F[i] xor G[j / 8].
RECORD, KEYS = 208, 5248
SUMS, INDEX, ROWS, ROW = KEYS + 512, KEYS + 1024, KEYS + 1152, 2688
G = ROWS + 8 * ROW
F = G + ROW + 128
# The frame.
SAVED = ("rbx", "rbp", "r12", "r13", "r14", "r15")
OUT, POS, LAST, LEFT, MOST, XOUT, RATE, N2, ADVANCE, S, RK, AT = range(6, 18)
B, D, T = ("rax", "rbx", "rcx", "rdx", "rbp"), ("r8", "r9", "r10", "r11", "r12"), "r13"


def put(slot, register):
    return f"mov %{register}, {8 * slot}(%rsp)"


def get(via, *pairs):
    """Registers from slots, by way of the vector register via."""
    return [
        line
        for register, slot in pairs
        for line in (
            f"vpbroadcastq {8 * slot}(%rsp), {x_(via)}",
            f"vmovq {x_(via)}, %{register}",
        )
    ]


def rider():
    """A round of the interleaved Keccak from the record at rsi to the next, in five pieces."""
    theta = [
        f"{'xor' if i > 4 else 'mov'} {8 * i}(%rsi), %{B[i % 5]}" for i in range(25)
    ]
    for x in range(5):
        theta += [
            f"rorx $63, %{B[(x + 1) % 5]}, %{D[x]}",
            f"xor %{B[(x + 4) % 5]}, %{D[x]}",
        ]
    units = [part("ride_theta", theta)]
    for y in range(5):
        rho, chi = [], []
        for x in range(5):
            i = source(x, y)
            rho += [f"mov {8 * i}(%rsi), %{B[x]}", f"xor %{D[i % 5]}, %{B[x]}"]
            rho += [f"rorx ${64 - RHO[i]}, %{B[x]}, %{B[x]}"] if i else []
            chi += [
                f"andn %{B[(x + 2) % 5]}, %{B[(x + 1) % 5]}, %{T}",
                f"xor %{B[x]}, %{T}",
            ]
            chi += [f"xor 200(%rsi), %{T}"] if x == y == 0 else []
            chi += [f"mov %{T}, {RECORD + 8 * (x + 5 * y)}(%rsi)"]
        units += [part(f"ride_rho{y}", rho), part(f"ride_chi{y}", chi)]
    return [
        [x for unit in units[a:b] for x in unit] for a, b in itertools.pairwise(CUTS)
    ]


CUTS = (0, 1, 4, 6, 9, 11)


def table(name, offset, increment, start):
    body = [
        "vmovd %eax, %xmm0",
        "vpxor %xmm1, %xmm0, %xmm0",
        "vaesenc %xmm2, %xmm0, %xmm0",
    ]
    body += ["vaesenc %xmm3, %xmm0, %xmm0", f"vmovdqu %xmm0, {offset}(%r14,%rcx)"]
    body += [f"add ${increment}, %rax", "add $16, %rcx", "cmp %r15, %rcx"]
    start = [*start, "xor %eax, %eax", "xor %ecx, %ecx"]
    return part(f"aes_{name}_start", start) + loop(name, part(f"aes_{name}", body))


def aes(name, log, advance, shape, init, head, step, end, via):
    """rdi out, rsi s, rdx round keys, rcx xout, r8 scratch, r9 n + 2^16 blocks + 2^32 rate.

    A pass of the outer loop makes some rows or columns of the product in steps, and rdi goes up by
    2^log a step, to 2 n. While Keccak rounds are left, one is interleaved with every five steps.
    POS is the position of the pass. shape sets r11, the POS at which the outer loop ends, and r12,
    the first advance of POS, from r9 = 2 n. init has rdi, rsi, rdx, r9 and r14; head has r8 = POS,
    rax = the round keys and r14; step has rdi and r14; end has r8 = POS, rdi = out, rsi = s,
    rcx = 2 n and r14. init and end keep r14, head and step every general register. No part leaves
    a value in the vector register via, which is 16 or above in the variants that use EVEX."""
    code = part("aes_enter", [f"sub ${8 * (AT + 1)}, %rsp"]) + [
        put(i, r) for i, r in enumerate(SAVED)
    ]
    unpack = [
        "mov %r8, %r14",
        "mov %r9, %rax",
        "shr $32, %rax",
        "mov %r9, %rbx",
        "shl $32, %rbx",
    ]
    unpack += [
        "shr $48, %rbx",
        "lea (%rbx,%rbx,2), %rbx",
        "shl $3, %rbx",
        "shl $48, %r9",
        "shr $47, %r9",
    ]
    most = [
        "mov %r9, %rbp",
        "sub $1, %rbp",
        f"shr ${log}, %rbp",
        "mov $13108, %r10d",
        "imul %r10, %rbp",
    ]
    most += ["shr $16, %rbp", "xor %r10d, %r10d"]
    code += part("aes_unpack", unpack) + part(f"{name}_shape", most + shape)
    slots = (OUT, POS, LAST, LEFT, MOST, XOUT, RATE, N2, ADVANCE, S, RK, AT)
    code += map(put, slots, "rdi r10 r11 rbx rbp rcx rax r9 r12 rsi rdx r14".split())
    constants = []
    for i, constant in enumerate(round_constants()):
        constants += [
            f"movabs ${constant:#x}, %rax",
            f"mov %rax, {RECORD * i + 200}(%r14)",
        ]
    keys = [f"vmovdqu {16 * r}(%rdx), {x_(r + 1)}" for r in range(3)]
    tables = table("f", F, 1, [*keys, "mov %r9, %r15", "shl $3, %r15"])
    tables += table(
        "g", G, 8 << 16, [f"vpxor {F}(%r14), %xmm3, %xmm3", "mov %r9, %r15"]
    )
    code += part("aes_constants", constants) + group(tables) + group(init)

    step = group(
        part(f"{name}_step", step) + part(f"aes_index{log}", [f"add ${1 << log}, %rdi"])
    )
    copy = []
    for w in range(25):
        copy += [f"mov {24 * RECORD + 8 * w}(%r14), %r8", f"mov %r8, {8 * w}(%r14)"]
        copy += [f"mov %r8, {8 * w}(%r13)"] if w < 17 else []
    more = [
        x
        for w in range(17, 21)
        for x in (f"mov {8 * w}(%r14), %r8", f"mov %r8, {8 * w}(%r13)")
    ]
    block = [
        *get(via, ("r13", XOUT), ("r9", RATE)),
        *part("ride_copy", [*copy, "cmp $168, %r9"]),
    ]
    block += over("jne", "short", part("ride_more", more))
    block += [*part("ride_next", ["add %r9, %r13", "mov %r14, %rsi"]), put(XOUT, "r13")]
    ride = [x for piece in rider() for x in step + piece]
    ride += part(
        "ride_end",
        [f"add ${RECORD}, %rsi", f"lea {24 * RECORD}(%r14), %r13", "cmp %r13, %rsi"],
    )
    compare = part("aes_compare", ["cmp %r15, %rdi"])
    ride += over("jne", "on", block) + compare
    # r15 = min(LEFT, MOST), the rounds of this pass.
    count = [
        "xor %edi, %edi",
        "mov %r9, %r11",
        "sub %r10, %r11",
        "mov %r11, %r15",
        "sar $63, %r15",
    ]
    count += [
        "and %r11, %r15",
        "add %r10, %r15",
        "sub %r15, %r9",
        "lea (%r15,%r15,4), %r15",
    ]
    outer = [*get(via, ("r8", POS), ("rax", RK)), *part(f"{name}_head", head)]
    outer += [
        *get(via, ("rsi", AT), ("r9", LEFT), ("r10", MOST)),
        *part("aes_count", count),
        put(LEFT, "r9"),
    ]
    outer += (
        part(f"aes_scale{log}", [f"shl ${log}, %r15"])
        + compare
        + over("je", "rest", loop("ride", ride))
    )
    outer += [put(AT, "rsi"), *get(via, ("r15", N2)), *loop("step", step + compare)]
    outer += get(via, ("r8", POS), ("rdi", OUT), ("rsi", S), ("rcx", N2)) + group(end)
    outer += get(via, ("r8", POS), ("r10", ADVANCE), ("r11", LAST))
    outer += part(f"aes_advance{advance}", ["add %r10, %r8", f"mov ${advance}, %r10d"])
    outer += [put(POS, "r8"), put(ADVANCE, "r10"), *part("aes_last", ["cmp %r11, %r8"])]
    code += loop("outer", outer) + get(via, *zip(SAVED, range(6), strict=True))
    return code + part("aes_leave", [f"add ${8 * (AT + 1)}, %rsp"]) + leave(via >= 16)


def by_rows(advance):
    return ["mov %r9, %r11", "shl $3, %r11", f"mov ${advance}, %r12d"]


def aes_vex(kind, width):
    """Four rows of A a pass, stored and then multiplied."""
    name, r = ("vaes", y_) if width == 32 else ("aesni", x_)
    load = "vbroadcasti128" if width == 32 else "vmovdqu"
    head = [f"{load} {16 * (3 + q)}(%rax), {r(8 + q)}" for q in range(8)]
    head += [f"{load} {F + 16 * i}(%r14,%r8), {r(4 + i)}" for i in range(4)]
    step = [
        f"vmovdqu {G}(%r14,%rdi), {r(3)}",
        *(f"vpxor {r(4 + i)}, {r(3)}, {r(i)}" for i in range(4)),
    ]
    step += [
        f"vaesenc{'last' * (q == 7)} {r(8 + q)}, {r(i)}, {r(i)}"
        for q in range(8)
        for i in range(4)
    ]
    step += [f"vmovdqu {r(i)}, {ROWS + ROW * i}(%r14,%rdi)" for i in range(4)]
    call = [f"lea {ROWS}(%r14), %rdx", "shr $1, %rcx", f"mov ${ROW}, %r8d"]
    init = part("vex_init", ["lea (%rdi,%r9,8), %rax", *zero([0])])
    if kind == "as":
        end = (
            part("vex_as_call", ["add %r8, %rdi", "mov $4, %r9d", *call])
            + rows_as_avx2()
        )
    else:
        init += loop(
            "zero",
            part(
                "vex_zero", ["vmovdqu %ymm0, (%rdi)", "add $32, %rdi", "cmp %rax, %rdi"]
            ),
        )
        end = (
            part("vex_sa_call", ["shr $3, %r8", "add %r8, %rsi", *call])
            + rows_sa_avx2()
        )
    return aes(name, width.bit_length() - 1, 64, by_rows(64), init, head, step, end, 0)


def aes_avx512(kind, form):
    """A step multiplies two vectors of A, whose AES rounds run in stages over the steps before:
    8 rows by 8 columns in A S, 2 by 32 in S A (4 by 16 for wino). The variant is vnni (VPDPWSSD),
    vl (vnni in 256 bits, half as wide) or wino, Winograd's inner product, which halves the
    multiplications: (u + b) (v + a) = u a + v b + u v + a b."""
    name, sa, wino, vl = f"{kind}_{form}", kind == "sa", form == "wino", form == "vl"
    stages = {"vnni": (5, 3), "wino": (2, 2, 2, 2), "vl": (3, 3, 2)}[form]
    size = 32 if vl else 64
    free = iter(range(9 if wino else 16, 32))
    now = [next(free), next(free)]
    held = [[next(free), next(free)] for _ in stages]
    fixed = [next(free) for _ in range(1 if sa and not wino else 2)]
    spare = [next(free) for _ in range(2 if wino else 1)]
    in_registers = min(8, len(list(free)))
    log = (3 if wino else 2) if sa else 4
    broadcast = "vpbroadcastd" if sa else "vpbroadcastq" if wino else "vbroadcasti32x4"

    def key(r):
        return z_(34 - r) if r - 3 < in_registers else f"{KEYS + 64 * (r - 3)}(%r14)"

    def secret(k, half, to):
        return f"{broadcast} {ROWS + ROW * k + (half << log - 1)}(%r14,%rdi), {z_(to)}"

    def load(item, index):
        d = held[0]
        if not sa:
            code = [f"vbroadcasti32x4 {G + 16 * item}(%r14{index}), {z_(d[1])}"]
            return code + [
                f"vpxorq {z_(fixed[q])}, {z_(d[1])}, {z_(d[q])}" for q in range(2)
            ]
        index = index and f"{index},8"
        if wino:
            return [
                f"vpxorq {F + 64 * item}(%r14{index}), {z_(fixed[q])}, {z_(d[q])}"
                for q in range(2)
            ]
        code = []
        for q in range(2):
            code += [
                f"vbroadcasti32x4 {F + 32 * item + 16 * q}(%r14{index}), {z_(d[q])}"
            ]
            code += [f"vpxorq {z_(fixed[0])}, {z_(d[q])}, {z_(d[q])}"]
        return code

    pairing, last = [], f"{z_(held[-1][1])}, {z_(held[-1][0])}"
    for q in range(2):
        if sa and wino:
            pairing += [
                f"vmovdqu64 {INDEX + 64 * q}(%r14), {z_(now[q])}",
                f"vpermi2w {last}, {z_(now[q])}",
            ]
        elif sa or wino:
            pairing += [f"vpunpck{'lh'[q]}{'wd' if sa else 'qdq'} {last}, {z_(now[q])}"]

    def stage(i):
        first, code = 3 + sum(stages[:i]), []
        for r in range(first, first + stages[i]):
            for q in range(2):
                before = held[max(i - 1, 0) if r == first else i][q]
                after = (now if r == 10 and not pairing else held[i])[q]
                code.append(
                    f"vaesenc{'last' * (r == 10)} {key(r)}, {z_(before)}, {z_(after)}"
                )
        return code

    products = []
    for k in range(8):
        if wino:
            a, b = spare
            products += [
                secret(k, 1, a),
                f"vpaddw {z_(now[0])}, {z_(a)}, {z_(a)}",
                secret(k, 0, b),
            ]
            products += [
                f"vpaddw {z_(now[1])}, {z_(b)}, {z_(b)}",
                *mac(a, b, k),
            ]
        else:
            products.append(secret(k, 0, spare[0]))
            for q in range(2):
                products += mac(spare[0], now[q], 8 * q + k)
    products += mac(now[0], now[1], 8) if wino else []
    chains = [stage(i) for i in range(len(stages))]
    chains[0] = load(len(stages), ",%rdi") + chains[0]
    closing = pairing or [chains[-1].pop(-2), chains[-1].pop()]
    # Each later stage takes its operands before the stage before it writes them.
    rounds = [chain.pop(0) for chain in chains[:0:-1] for _ in range(2)]
    while any(chains):
        rounds += [
            chain.pop(0) for chain in chains[::-1] for _ in range(min(2, len(chain)))
        ]
    cut = (len(rounds) // 2, len(products) // 2) if wino else (len(rounds), 0)
    step = (
        rounds[: cut[0]]
        + products[: cut[1]]
        + rounds[cut[0] :]
        + products[cut[1] :]
        + closing
    )
    if sa and vl:
        # The next two rows are 4 bytes on in S and 32 in F.
        at, log = r"(\d+)(\(%r14,%rdi(,8)?\))", 3
        step += [
            re.sub(at, lambda m: f"{int(m[1]) + (32 if m[3] else 4)}{m[2]}", line)
            for line in step
        ]

    if sa and wino:
        head = [
            f"vbroadcasti32x4 {G + 16 * q}(%r14,%r8), {z_(fixed[q])}" for q in range(2)
        ]
    else:
        head = [
            f"vmovdqu64 {(G if sa else F) + size * q}(%r14,%r8), {z_(f)}"
            for q, f in enumerate(fixed)
        ]
    head += [f"vmovdqu64 {SUMS + 64 * k}(%r14), {z_(k)}" for k in range(8) if wino]
    head += zero([8] if wino else range(16))
    for item in range(len(stages)):
        head += load(item, "") + [
            x for i in range(len(stages) - item) for x in stage(i)
        ]
        head += [] if item else pairing

    copy = ["lea (%rsi,%rdi), %rax"]
    for k in range(8):
        copy += [
            "vmovdqu (%rax), %ymm0",
            f"vmovdqu %ymm0, {ROWS + ROW * k}(%r14,%rdi)",
            "add %r9, %rax",
        ]
    copy = loop("copy", part("zmm_copy", [*copy, "add $32, %rdi", "cmp %r9, %rdi"]))
    keys = []
    for r in range(3, 11):
        to = key(r) if r - 3 < in_registers else "%zmm0"
        keys += [f"vbroadcasti32x4 {16 * r}(%rdx), {to}", f"vmovdqu64 %zmm0, {key(r)}"][
            : 1 + (to != key(r))
        ]
    for i in range(16 if sa and wino else 0):
        # Word 2 c + r of vector q is column c of row 2 q + r.
        q, words = i // 8, [(i % 8 * 2 + w // 2, w % 2) for w in range(4)]
        value = sum(
            (c // 8 * 32 + (2 * q + r) * 8 + c % 8) << 16 * w
            for w, (c, r) in enumerate(words)
        )
        keys += [f"movabs ${value:#x}, %rax", f"mov %rax, {INDEX + 8 * i}(%r14)"]
    init = group(part("zmm_copy_start", ["xor %edi, %edi"]) + copy) + part(
        f"{name}_keys", keys
    )
    if wino:
        sums = [
            x
            for k in range(8)
            for x in (secret(k, 0, 9), secret(k, 1, 10), *mac(9, 10, k))
        ]
        init += part("wino_start", [*zero(range(9)), "xor %edi, %edi"])
        init += loop(
            "sums",
            part(f"{name}_sums", [*sums, f"add ${1 << log}, %rdi", "cmp %r9, %rdi"]),
        )
        negated = []
        for k in range(8):
            negated += [
                f"vpsubw {z_(k)}, %zmm8, {z_(k)}",
                f"vmovdqu64 {z_(k)}, {SUMS + 64 * k}(%r14)",
            ]
        init += part("wino_negated", negated)

    end = [
        "add %r8, %rdi",
        *(f"vpsubw %zmm8, {z_(k)}, {z_(k)}" for k in range(8) if wino),
    ]
    for k in range(8 if sa else 0):
        if wino:
            end += [
                f"vpmovdw {z_(k)}, {y_(k)}",
                f"vmovdqu {y_(k)}, (%rdi)",
                "add %rcx, %rdi",
            ]
            continue
        a, b, t = z_(k), z_(8 + k), z_(16)
        end += [
            f"vpunpcklwd {b}, {a}, {t}",
            f"vpunpckhwd {b}, {a}, {b}",
            f"vpunpcklwd {b}, {t}, {a}",
        ]
        end += [
            f"vpunpckhwd {b}, {t}, {b}",
            f"vpunpcklwd {b}, {a}, {a}",
            f"vmovdqu64 {a}, (%rdi)",
        ]
        end += ["add %rcx, %rdi"]
    for q in range(0 if sa else 2):
        w, t = [z_(9 + i if wino else 8 * q + 2 * i) for i in range(4)], z_(16)
        for i in range(4):
            if wino:
                end.append(f"vpunpck{'lh'[q]}wd {z_(2 * i + 1)}, {z_(2 * i)}, {w[i]}")
            else:
                end += fold("vpunpcklwd", "vpunpckhwd", w[i], z_(8 * q + 2 * i + 1), t)
        end += fold("vpunpckldq", "vpunpckhdq", w[0], w[1], t) + fold(
            "vpunpckldq", "vpunpckhdq", w[2], w[3], t
        )
        end += [
            f"vpunpcklqdq {w[2]}, {w[0]}, {w[0]}",
            f"vmovdqu64 {w[0]}, {size * q}(%rdi)",
        ]
    end = part(f"{name if wino or vl else kind + '_zmm'}_end", end)
    if vl:
        init, head, step, end = map(narrow, (init, head, step, end))
    if not sa:
        shape = by_rows(2 * size)
        return aes(name, log, 2 * size, shape, init, head, step, end, spare[0])
    first = ["mov %r9, %r12", "sub $1, %r12", "and $63, %r12", "add $1, %r12"]
    shape = ["mov %r9, %r11", *(["mov $32, %r12d"] if wino or vl else first)]
    return aes(name, log, 32 if wino else size, shape, init, head, step, end, spare[0])


AES = "u16 *out, const u16 *s, const u8 rk[176], u8 *xout, u8 *scratch, u64 shape"
AS = "u16 *out, const u16 *s, const u8 *rows, u64 n, u64 stride, u64 count"
SA = "u16 *out, const u16 *s, const u8 *rows, u64 n, u64 stride"
SHAKE = "u8 *out, const u8 seed[16], const u64 rc[24], u64 row, u64 blocks, u64 stride"
ROUTINES = {
    "sample": ("u16 *x, const u16 table[12], u64 bytes", sample()),
    "rows_as_avx2": (AS, rows_as_avx2() + leave(False)),
    "rows_sa_avx2": (SA, rows_sa_avx2() + leave(False)),
    "rows_as_vnni": (AS, rows_as_avx512(False)),
    "rows_sa_vnni": (SA, rows_sa_avx512(False)),
    "rows_as_vl": (AS, rows_as_avx512(True)),
    "rows_sa_vl": (SA, rows_sa_avx512(True)),
    "shake_rows8": (SHAKE, shake_rows_avx512(8)),
    "shake_rows4_vl": (SHAKE, shake_rows_avx512(4)),
    "shake_rows4_avx2": (SHAKE, shake_rows4_avx2()),
    "sponge2": (
        "u64 st[50], const u64 table[136], const u8 *in, u8 *out, u64 blocks, u64 rates",
        sponge2(),
    ),
    **{
        f"aes_{k}_{f}": (AES, aes_avx512(k, f))
        for k in ("as", "sa")
        for f in ("vnni", "wino", "vl")
    },
    **{
        f"aes_{k}_{f}": (AES, aes_vex(k, w))
        for k in ("as", "sa")
        for f, w in (("vaes", 32), ("aesni", 16))
    },
}


def shortest(line):
    """The order of the sources of a commutative VEX instruction that has the short prefix. LLVM
    chooses it and binutils does not, and the two must assemble the same bytes."""
    found = re.fullmatch(
        r"(vpaddw|vpmullw|vpx?or) (%[xy]mm)(\d+), %.mm(\d), (.*)", line
    )
    if found and int(found[3]) >= 8 > int(found[4]):
        return f"{found[1]} {found[2]}{found[4]}, {found[2]}{found[3]}, {found[5]}"
    return line


def rendered(name):
    arguments, code = ROUTINES[name]
    symbol = f"fastfrodo_frodo_{name}"
    lines = [f"// void {symbol}({arguments});", "//"]
    lines += [
        "// Generated by ../gen_frodo_x86_64.py. Its theorems are stated in lean/Challenge.lean.",
        "// lean/kernels.toml has the hash of the bytes, which a change here has to update.",
        "",
    ]
    lines += ["\t.balign 64", f"\t.globl {symbol}", f"\t.hidden {symbol}"]
    lines += [
        f"\t.type {symbol}, @function",
        f"{symbol}:",
        "\t.cfi_startproc",
        "\tendbr64",
    ]
    for before, line in itertools.pairwise(["", *code]):
        line = shortest(line).replace("@", f".L{symbol}_")
        lines.append(line if line.endswith(":") else f"\t{line}")
        if line.endswith(", %rsp"):
            sign = "-" * line.startswith("add")
            lines.append(f"\t.cfi_adjust_cfa_offset {sign}{line[5:-6]}")
        for i, register in enumerate(SAVED):
            lines += (
                [f"\t.cfi_rel_offset %{register}, {8 * i}"]
                if line == put(i, register)
                else []
            )
            restored = before.startswith(f"vpbroadcastq {8 * i}(%rsp)")
            lines += [f"\t.cfi_restore %{register}"] if restored else []
    lines += ["\tret", "\t.cfi_endproc", f"\t.size {symbol}, .-{symbol}", ""]
    return "\n".join(lines)


def main():
    status = 0
    for name in ROUTINES:
        path = HERE / f"{name}.s"
        if "--check" not in sys.argv:
            path.write_text(rendered(name), encoding="utf-8")
        elif path.read_text(encoding="utf-8") != rendered(name):
            print(f"{path} is not what the script writes", file=sys.stderr)
            status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
