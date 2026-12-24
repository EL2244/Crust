#!/usr/bin/env python3
"""gen.py x86_64|aarch64 > loops.S: one timing loop for each instruction form, shape and padding.

A loop takes a pointer to the operands A, B and C (64 bytes each), 64 zero bytes and a count. Its body is 32
units. A unit is the form, k NOPs, and an end that depends on the shape:
  fenced   LFENCE, which waits for the form to retire (x86-64)
  status   a read of FPSR that feeds the next unit (aarch64)
  latency  the result, masked to zero, feeds the next unit
  free     nothing
Registers 0, 1 and 10 hold A, B and C, 2 to 9 take results, and 12 is zero.
"""
import sys

WIDE, NARROW = range(24), (0, 9, 16, 23)
EIGHT = range(2, 10)


def x86(w):
    """The forms at register width w: name -> (features, text for result register d, how the result is fed on)."""
    r = lambda i: f"%{w}mm{i}"
    evex = "avx512" if w == "z" else "avx2"
    mov, band, xor = ("vmovdqa64", "vpandd", "vpxord") if w == "z" else ("vmovdqa", "vpand", "vpxor")
    op = lambda name, d, b=None: f"{name} {b or r(1)}, {r(0)}, {r(d)}"
    fresh = lambda name: lambda d: f"{mov} {r(10)}, {r(d)}; {op(name, d)}"
    summed = lambda name, add, d: f"{op(name, 11)}; {add} {r(11)}, {r(d)}, {r(d)}"
    load = lambda name: lambda d: f"{name} {16 * (d - 2)}(%rdi), {r(d)}"
    vector = lambda d: f"{band} {r(12)}, {r(d)}, {r(13)}; {xor} {r(13)}, {r(0)}, {r(0)}"
    last = lambda d: vector(9)
    address = lambda d: f"vmovq %xmm{d}, %rax; and %r11, %rax; add %rax, %rdi"
    scalar = lambda d: "and %r11, %rax; xor %rax, %r8"
    forms = {
        "vpdpwssd": ("vnni", fresh("vpdpwssd"), vector),
        "vpdpwssd-sum": ("vnni", lambda d: op("vpdpwssd", d), vector),
        "vpdpwssd-x8": ("vnni", lambda d: "; ".join(op("vpdpwssd", e) for e in EIGHT), last),
        "vpmaddwd": (evex, lambda d: op("vpmaddwd", d), vector),
        "vpmaddwd-x8": (evex, lambda d: "; ".join(summed("vpmaddwd", "vpaddd", e) for e in EIGHT), last),
        "vpbroadcastd": (evex, load("vpbroadcastd"), address),
        "vpbroadcastq": (evex, load("vpbroadcastq"), address),
        "vbroadcasti32x4": ("avx512", load("vbroadcasti32x4"), address),
    }
    if w == "y":
        forms |= {
            "vpmullw": ("avx2", lambda d: op("vpmullw", d), vector),
            "vpmullw-mem": ("avx2", lambda d: op("vpmullw", d, "64(%rdi)"), vector),
            "vpmullw-x8": ("avx2", lambda d: "; ".join(summed("vpmullw", "vpaddw", e) for e in EIGHT), last),
            "rorx": ("avx2", lambda d: f"rorx ${7 * d - 3}, %r8, %rax", scalar),
            "rol": ("avx2", lambda d: f"mov %r8, %rax; rol ${7 * d - 3}, %rax", scalar),
            "div": ("avx2", lambda d: "mov %r8, %rax; xor %edx, %edx; div %r10", scalar),
            "vdivpd": ("avx2", lambda d: op("vdivpd", d), vector),
            "planted": ("avx2", lambda d: op("vpaddw", d), vector),
        }
    width = {"y": ".256", "z": ".512"}[w]
    load = "vmovdqu64" if w == "z" else "vmovdqu"
    start = "; ".join(
        [f"{load} {64 * i}(%rdi), {r(v)}" for i, v in enumerate((0, 1, 10, 12))]
        + [f"{mov} {r(10)}, {r(d)}" for d in EIGHT]
        + ["mov (%rdi), %r8; mov 64(%rdi), %r10; or $1, %r10; mov 192(%rdi), %r11"]
    )
    # VDIVPD gets operands in [1, 2), since subnormal numbers cost over a hundred cycles on Intel cores.
    normal = "; vpcmpeqd %ymm13, %ymm13, %ymm13; vpsllq $54, %ymm13, %ymm13; vpsrlq $2, %ymm13, %ymm13" + "".join(
        f"; vpsrlq $12, {r(i)}, {r(i)}; vpor {r(13)}, {r(i)}, {r(i)}" for i in (0, 1)
    )
    plain = ("rorx", "rol", "div", "vdivpd", "planted")
    return {n + ("" if n in plain else width): (*f, start + normal * (n == "vdivpd")) for n, f in forms.items()}


def arm():
    mla = lambda d: f"mla v{d}.8h, v0.8h, v1.h[{d - 2}]"
    sdot = lambda d: f"sdot v{d}.4s, v0.16b, v1.4b[{d & 3}]"
    vector = lambda d: f"and v13.16b, v{d}.16b, v12.16b; eor v0.16b, v0.16b, v13.16b"
    start = "; ".join(
        [f"ldr q{v}, [x0, {64 * i}]" for i, v in enumerate((0, 1, 10, 12))]
        + [f"mov v{d}.16b, v10.16b" for d in EIGHT]
        + ["ldr x11, [x0, 192]"]
    )
    forms = {}
    for name, op in (("mla", mla), ("sdot", sdot)):
        forms[name] = (lambda d, op=op: f"mov v{d}.16b, v10.16b; {op(d)}", vector)
        forms[name + "-sum"] = (op, vector)
        forms[name + "-x8"] = (lambda d, op=op: "; ".join(map(op, EIGHT)), lambda d: vector(9))
    forms["fdiv"] = (lambda d: f"fdiv v{d}.4s, v0.4s, v1.4s", vector)
    forms["planted"] = (lambda d: f"add v{d}.8h, v0.8h, v1.8h", vector)
    return {n: ("neon", *f, start) for n, f in forms.items()}


if sys.argv[1:] not in (["x86_64"], ["aarch64"]):
    sys.exit("gen.py x86_64|aarch64")
# delay(n) takes n cycles, n a multiple of k: the counter is the dependent chain, and is counted down by a
# register because some cores fold immediates at renaming.
if sys.argv[1] == "x86_64":
    forms = x86("y") | x86("z")
    waits = ("fenced", "lfence")
    loop = lambda n, body: f"mov ${n}, %ecx\n.p2align 6\n1:\n{body}\ndec %ecx; jnz 1b"
    delay = lambda k: f"mov $1, %edx\n.p2align 5\n2: .rept {k}; sub %rdx, %rax; .endr; jnz 2b"
    plant = "lfence; mov 256(%rdi), %rax\n" + delay(4)
    chain = "mov %rdi, %rax\n" + delay(100)
    wide = loop(40, ".rept 40; xor %rax, %rdx; xor %rax, %rsi; xor %rax, %rdi; xor %rax, %r8; xor %rax, %r9; .endr")
    enter, leave, head = "", "vzeroupper; ret", ""
else:
    forms = arm()
    waits = ("status", "mrs x9, fpsr; and x9, x9, x11; dup v13.2d, x9; eor v0.16b, v0.16b, v13.16b")
    loop = lambda n, body: f"mov w13, {n}\n.p2align 6\n1:\n{body}\nsubs w13, w13, 1; b.ne 1b"
    delay = lambda k: f"mov x10, 1\n.p2align 5\n2: .rept {k}; sub x9, x9, x10; .endr; cbnz x9, 2b"
    plant = "fmov x9, d0; and x9, x9, x11; ldr x10, [x0, 256]; add x9, x9, x10\n" + delay(4)
    chain = "mov x9, x0\n" + delay(100)
    wide = loop(40, ".rept 40; eor x1, x1, x0; eor x2, x2, x0; eor x3, x3, x0; eor x4, x4, x0; eor x5, x5, x0; .endr")
    enter = "stp d8, d9, [sp, -48]!; stp d10, d11, [sp, 16]; stp d12, d13, [sp, 32]"
    leave = "ldp d12, d13, [sp, 32]; ldp d10, d11, [sp, 16]; ldp d8, d9, [sp], 48; ret"
    head = ".arch armv8.2-a+dotprod"

print(f"{head}\n.section .note.GNU-stack, \"\"\n.text")
for name, body in (("chain", chain), ("wide", wide)):
    print(f".globl {name}\n.p2align 6\n{name}:\n{body}\nret")
table = []
for name, (needs, op, feed, start) in forms.items():
    shapes = ((*waits, WIDE, 40), ("latency", None, NARROW, 120), ("free", "", NARROW, 400))
    for shape, end, pads, count in shapes:
        for k in pads:
            body = "\n".join(f"{op(d)}; {'nop; ' * k}{feed(d) if end is None else end}" for d in EIGHT)
            i = len(table)
            print(f".p2align 6\nloop{i}: {enter}\n{start}\n{loop(count, f'.rept 4{chr(10)}{body}{chr(10)}.endr')}")
            print(f"{plant if name == 'planted' else ''}\n{leave}")
            table.append((name, shape, needs, k, 32 * count))
print(".data")
for i, row in enumerate(table):
    print(*(f'{x}{i}: .asciz "{s}"' for x, s in zip("fsn", row)), sep="; ")
print(".p2align 3\n.globl loops\nloops:")
for i, row in enumerate(table):
    print(f".quad f{i}, s{i}, n{i}, {row[3]}, {row[4]}, loop{i}")
print(".quad 0")
