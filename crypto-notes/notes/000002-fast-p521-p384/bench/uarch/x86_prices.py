#!/usr/bin/env python3
"""Writes x86_prices.S and x86_tests.h: loops of one instruction or of a mix, for throughput and latency on an x86-64 core.

    python3 x86_prices.py build && cc -O2 -I.. -Ibuild -o build/x86_prices x86_prices.c build/x86_prices.S
    taskset -c 2-5 build/x86_prices [REGEX] > results/prices-CORE.csv

throughput: each instruction writes one of ten or twelve registers in turn, from registers that the loop never writes.
mix: a short pattern repeated; the count is of instructions, so two kinds that share their ports add their times.
latency: a chain; the count is of links, and a link is all the instructions named in the test.
forward: a chain of one store (or two) and the load that reads it back.
subnormal: as throughput, with operands or results below the normal range, beside the same loop on normal numbers."""
import os, sys

G = ["rax", "rbx", "rcx", "rbp", "r8", "r9", "r10", "r11", "r12", "r13"]  # written; r14, r15 and rdx are read; rsi is the buffer
W = {"128": "xmm", "256": "ymm", "512": "zmm"}
WORDS, ONES, SUB, TINY, FIVE, ROOM = 0, 64, 128, 192, 256, 1024  # offsets in the buffer: 52-bit words, 1.0, a subnormal number, 2^-520, 5, free room

SCALAR = dict(
    nop="nop", zero="xor {e}, {e}", add="add {d}, r14", lea="lea {d}, [r14 + r15]", cmov="cmovc {d}, r14", shl="shl {d}, 3", shlx="shlx {d}, r14, r15",
    rorx="rorx {d}, r14, 32", shld="shld {d}, r14, 6", bzhi="bzhi {d}, r14, r15", andn="andn {d}, r14, r15", imul="imul {d}, r14, 77", mulx="mulx {d}, {d2}, r14",
    adcx="adcx {d}, r14", adox="adox {d}, r14", load="mov {d}, [rsi + {o}]", store="mov [rsi + {o}], r14")
VECTOR = dict(  # {a}: written and read; {s}, {t}: read
    madd=("ifma", "vpmadd52luq {a}, {s}, {t}"), mul=("", "vpmuludq {a}, {s}, {t}"), fma=("", "vfmadd231pd {a}, {one}, {one}"), add=("", "vpaddq {a}, {s}, {t}"),
    logic=("", "vpand{q} {a}, {s}, {t}"), tern=("512", "vpternlogq {a}, {s}, {t}, 0x96"), shift=("", "vpsrlq {a}, {s}, 52"), shuffle=("", "vpshufd {a}, {s}, 0x4e"),
    perm=("", "vpermq {a}, {s}, 0x1b"), align=("512", "valignq {a}, {s}, {t}, 1"), permt2=("512", "vpermt2q {a}, {s}, {t}"),
    load=("", "{mov} {a}, [rsi + {o}]"), store=("", "{mov} [rsi + {o}], {s}"))
tests, text = [], [".intel_syntax noprefix", ".text"]


def function(name, mode, needs, count, body, reg=None, first=WORDS, sources=(WORDS, WORDS, ONES, ONES)):
    """Registers 0 to 11 start with the values at 'first', 12 to 15 with those at 'sources'.  All registers are loaded: some cores treat a register set from an immediate differently."""
    fn = f"t{len(tests)}"
    tests.append((name, mode, needs, count, fn))
    keep = ["rbx", "rbp", "r12", "r13", "r14", "r15"]
    lines = [f".globl {fn}", ".p2align 6", f"{fn}:"] + [f"push {r}" for r in keep] + [f"mov {r}, [rsi + {FIVE}]" for r in G + ["r14", "r15", "rdx"]]
    if reg:
        lines += [f"{move(reg)} {reg}{i}, [rsi + {o}]" for i, o in enumerate([first] * 12 + list(sources))]
    text.extend(lines + [".p2align 6", "1:"] + body + ["dec rdi", "jnz 1b", "vzeroupper"] + [f"pop {r}" for r in reversed(keep)] + ["ret"])


def move(reg):
    return "vmovdqa64" if reg == "zmm" else "vmovdqa"


def scalar(kind, i):
    d = G[i % 10]
    return SCALAR[kind].format(d=d, d2=G[(i + 5) % 10], e=d + "d" if d[1].isdigit() else "e" + d[1:], o=ROOM + 8 * (i % 64))


def vector(kind, bits, i, **other):
    reg = W[bits]
    names = dict(a=f"{reg}{i % 12}", s=f"{reg}12", t=f"{reg}13", one=f"{reg}14", q="q" if bits == "512" else "", mov=move(reg), o=ROOM + int(bits) // 8 * (i % 16))
    return VECTOR[kind][1].format(**{**names, **other})


def needs(bits, *kinds):
    found = {VECTOR[k][0] for k in kinds}
    return "ifma" if "ifma" in found else "512" if bits == "512" or "512" in found else ""


def has(kind, bits):
    return (kind, bits) != ("perm", "128")


for kind in SCALAR:
    if kind not in ("adcx", "adox"):
        function(kind, "throughput", "", 120, [scalar(kind, i) for i in range(120)])
for pattern in ("adcx adox", "adcx adox shlx", "adcx adox add add", "mulx adcx adox", "mulx add", "mulx add add", "mulx shld", "mulx bzhi", "imul bzhi", "shlx bzhi", "shlx rorx", "add load nop"):
    kinds = pattern.split()
    function("+".join(kinds), "mix", "", 40 * len(kinds), [scalar(k, i) for i, k in enumerate(kinds * 40)])
for name, link in dict(add="add rax, r14", adc="adc rax, r14", imul="imul rax, r14", mulx_low="mulx rbx, rdx, r14", mulx_high="mulx rdx, rbx, r14", shlx="shlx rax, rax, r15",
                       rorx="rorx rax, rax, 32", shld="shld rax, r14, 6", bzhi="bzhi rax, rax, r15", cmov="cmovc rax, r14").items():
    function(name, "latency", "", 96, [link] * 96)

for bits, reg in W.items():
    for kind in VECTOR:
        if has(kind, bits):
            function(f"{kind}_{bits}", "throughput", needs(bits, kind), 96, [vector(kind, bits, i) for i in range(96)], reg, ONES if kind == "fma" else WORDS)
    for m in ("madd", "mul"):  # the multiplications take ten registers in turn, so that sums do not wait
        for rest in ("add", "add add", f"{m} add", f"{m} add add", "shift", "perm", f"{m} perm", "shuffle"):
            kinds = [m] + rest.split()
            if all(has(k, bits) for k in kinds):
                function("+".join(kinds) + f"_{bits}", "mix", needs(bits, m), 24 * len(kinds), [vector(k, bits, i, a=f"{reg}{(kinds * 24)[:i].count(m) % 10 if k == m else 10 + i % 2}") for i, k in enumerate(kinds * 24)], reg)
    for a, b in (("add", "shift"), ("add", "perm"), ("shift", "perm"), ("shuffle", "perm"), ("shift", "shuffle")):
        if has(b, bits):
            function(f"{a}+{b}_{bits}", "mix", needs(bits, a), 96, [vector(k, bits, i) for i, k in enumerate([a, b] * 48)], reg)
    x, y = f"{reg}0", f"{reg}1"
    on = lambda kind, a=x, s=x: vector(kind, bits, 0, a=a, s=s)
    for kind in ("add", "logic", "shift", "shuffle", "perm", "align", "permt2", "mul"):
        if has(kind, bits):
            function(f"{kind}_{bits}", "latency", needs(bits, kind), 96, [on(kind)] * 96, reg)
    function(f"fma_{bits}", "latency", needs(bits, "fma"), 96, [vector("fma", bits, 0)] * 96, reg, ONES)
    function(f"madd_sum_{bits}", "latency", "ifma", 96, [vector("madd", bits, 0)] * 96, reg)
    function(f"madd_factor_{bits}", "latency", "ifma", 96, [on("madd")] * 96, reg)
    for then in ("add", "logic", "shift", "shuffle", "perm", "add add"):
        kinds = then.split()
        if has(kinds[0], bits):  # the result returns as the sum of the next multiply-add, or as its factor
            function(f"madd>{'>'.join(kinds)}>sum_{bits}", "latency", "ifma", 48, ([vector("madd", bits, 0)] + [on(k) for k in kinds]) * 48, reg)
            function(f"madd>{'>'.join(kinds)}>factor_{bits}", "latency", "ifma", 48, ([on("madd", y, x), on(kinds[0], x, y)] + [on(k) for k in kinds[1:]]) * 48, reg)
            function(f"mul>{'>'.join(kinds)}_{bits}", "latency", needs(bits, "mul"), 48, ([on("mul")] + [on(k) for k in kinds]) * 48, reg)
    size = int(bits) // 8
    store = f"{move(reg)} [rsi + {ROOM}], {x}"
    forward = lambda name, *link: function(f"{name}_{bits}", "forward", needs(bits, "load"), 48, list(link) * 48, reg)
    forward("whole", store, f"{move(reg)} {x}, [rsi + {ROOM}]")
    forward("broadcast_last_word", store, f"vpbroadcastq {x}, qword ptr [rsi + {ROOM + size - 8}]")
    if size > 16:
        half = W[str(int(bits) // 2)]
        forward("low_half", store, f"vmovdqa {half}0, [rsi + {ROOM}]")
        forward("high_half", store, f"vmovdqa {half}0, [rsi + {ROOM + size // 2}]")
        forward("half_at_one_word", store, f"vmovdqu {half}0, [rsi + {ROOM + 8}]")
        forward("two_half_stores", f"vmovdqa [rsi + {ROOM}], {half}0", f"vmovdqa [rsi + {ROOM + size // 2}], {half}0", f"{move(reg)} {x}, [rsi + {ROOM}]")
    forward("across_two_stores", store, f"{move(reg)} [rsi + {ROOM + size}], {x}", f"{move(reg).replace('qa', 'qu')} {x}, [rsi + {ROOM + 8}]")
    for name, op, s, t in (("fma_normal", "vfmadd231pd", ONES, ONES), ("fma_operand", "vfmadd231pd", SUB, ONES), ("mul_normal", "vmulpd", ONES, ONES), ("mul_operand", "vmulpd", SUB, ONES),
                           ("mul_result", "vmulpd", TINY, TINY), ("add_normal", "vaddpd", ONES, ONES), ("add_operand", "vaddpd", SUB, ONES)):
        function(f"{name}_{bits}", "subnormal", needs(bits, "fma"), 48, [f"{op} {reg}{i % 12}, {reg}12, {reg}13" for i in range(48)], reg, ONES, (s, t, ONES, ONES))

out = sys.argv[1]
os.makedirs(out, exist_ok=True)
open(f"{out}/x86_prices.S", "w").write("\n".join(text + ['.section .note.GNU-stack,"",@progbits']) + "\n")
open(f"{out}/x86_tests.h", "w").write("".join(f"void {t[4]}(long, void *);\n" for t in tests) + "static const struct test TESTS[] = {\n"
                                      + "".join('    {"%s", "%s", "%s", %d, %s},\n' % t for t in tests) + "};\n")
