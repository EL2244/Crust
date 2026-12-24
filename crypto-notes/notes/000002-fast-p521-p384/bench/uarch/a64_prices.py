#!/usr/bin/env python3
"""Writes a64_prices.S and a64_tests.h: loops of one instruction or of a mix, for throughput and latency on an AArch64 core.

    python3 a64_prices.py OUT_DIR [NAME=TEMPLATE:COUNT;TEMPLATE:COUNT ...]
    cc -O2 -o a64_prices a64_prices.c OUT_DIR/a64_prices.S -I OUT_DIR
    taskset -c 3 ./a64_prices [REGEX] > core.csv

A mix of one's own is named on the command line, for instance
    'mine=mul {dx}, {sx}, {tx}:2;umlal {av}.2d, {sv}.2s, {tv}.2s:3'   or, with SVE,   'mine@sve=fmla {az}.d, p0/m, {sz}.d, {tz}.d:1'
and timed as a mix named mine.

Only our own instructions on constant registers are timed: nothing here looks for a dependence of time on data.
Throughput: every instruction writes its own destination from registers that the loop never writes (accumulating forms
read their destination, which is last written 20 or more instructions before).  Latency: each instruction reads the
result of the one before.  Mixes repeat a short pattern.  The table TESTS below is the whole list."""
import os, re, sys

GD = [f"x{i}" for i in list(range(1, 16)) + list(range(19, 25))]      # destinations (21)
GS = ["x25", "x26", "x27"]                                              # sources, never written; x28 is the buffer
VD = [f"v{i}" for i in range(24)]
VS = ["v24", "v25", "v26", "v27", "v28", "v29", "v30", "v31"]
ZD = [f"z{i}" for i in range(24)]
ZS = ["z24", "z25", "z26", "z27"]

# name, needs, template.  {d} destination, {a} destination that is also read, {s}, {t}, {u} sources, {o} a memory offset.
# Register class from the first letter of the template's operand names: x, w, v, d, z.
ONE = [
    ("mul", "", "mul {dx}, {sx}, {tx}"), ("mul_w", "", "mul {dw}, {sw}, {tw}"), ("umulh", "", "umulh {dx}, {sx}, {tx}"),
    ("smulh", "", "smulh {dx}, {sx}, {tx}"), ("madd", "", "madd {ax}, {sx}, {tx}, {ax}"), ("madd_w", "", "madd {aw}, {sw}, {tw}, {aw}"),
    ("umull", "", "umull {dx}, {sw}, {tw}"), ("umaddl", "", "umaddl {ax}, {sw}, {tw}, {ax}"),
    ("add", "", "add {dx}, {sx}, {tx}"), ("adds", "", "adds {dx}, {sx}, {tx}"), ("adc", "", "adc {dx}, {sx}, {tx}"),
    ("add_lsl3", "", "add {dx}, {sx}, {tx}, lsl #3"), ("add_lsl6", "", "add {dx}, {sx}, {tx}, lsl #6"),
    ("add_lsr58", "", "add {dx}, {sx}, {tx}, lsr #58"), ("and_imm", "", "and {dx}, {sx}, #0x3ffffffffffffff"),
    ("lsr", "", "lsr {dx}, {sx}, #58"), ("extr", "", "extr {dx}, {sx}, {tx}, #58"), ("ubfx", "", "ubfx {dx}, {sx}, #58, #6"),
    ("bfi", "", "bfi {ax}, {sx}, #58, #6"), ("csel", "", "csel {dx}, {sx}, {tx}, cs"), ("csetm", "", "csetm {dx}, cs"),
    ("ccmp", "", "ccmp {sx}, {tx}, #0, eq"), ("cmp", "", "cmp {sx}, {tx}"),
    ("ldr", "", "ldr {dx}, [x28, #{o}]"), ("ldp", "", "ldp {dx}, {ex}, [x28, #{o}]"), ("str", "", "str {sx}, [x28, #{o}]"),
    ("stp", "", "stp {sx}, {tx}, [x28, #{o}]"), ("ldr_q", "", "ldr {dq}, [x28, #{o16}]"), ("ldp_q", "", "ldp {dq}, {eq}, [x28, #{o32}]"),
    ("str_q", "", "str {sq}, [x28, #{o16}]"),
    ("umull_v", "", "umull {dv}.2d, {sv}.2s, {tv}.2s"), ("umlal_v", "", "umlal {av}.2d, {sv}.2s, {tv}.2s"),
    ("umlal2_v", "", "umlal2 {av}.2d, {sv}.4s, {tv}.4s"), ("umlal_elem", "", "umlal {av}.2d, {sv}.2s, {tv}.s[1]"),
    ("mul_v4s", "", "mul {dv}.4s, {sv}.4s, {tv}.4s"), ("mla_v4s", "", "mla {av}.4s, {sv}.4s, {tv}.4s"),
    ("sqdmulh_v", "", "sqdmulh {dv}.4s, {sv}.4s, {tv}.4s"),
    ("add_v2d", "", "add {dv}.2d, {sv}.2d, {tv}.2d"), ("ushr_v", "", "ushr {dv}.2d, {sv}.2d, #29"),
    ("usra_v", "", "usra {av}.2d, {sv}.2d, #29"), ("sli_v", "", "sli {av}.2d, {sv}.2d, #29"),
    ("shrn_v", "", "shrn {dv}.2s, {sv}.2d, #29"), ("uzp1_v", "", "uzp1 {dv}.4s, {sv}.4s, {tv}.4s"),
    ("zip1_v", "", "zip1 {dv}.4s, {sv}.4s, {tv}.4s"), ("ext_v", "", "ext {dv}.16b, {sv}.16b, {tv}.16b, #8"),
    ("tbl1", "", "tbl {dv}.16b, {{v24.16b}}, {tv}.16b"), ("tbl2", "", "tbl {dv}.16b, {{v24.16b, v25.16b}}, {tv}.16b"),
    ("tbl4", "", "tbl {dv}.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, {tv}.16b"),
    ("and_v", "", "and {dv}.16b, {sv}.16b, {tv}.16b"), ("bsl_v", "", "bsl {av}.16b, {sv}.16b, {tv}.16b"),
    ("eor3_v", "sha3", "eor3 {dv}.16b, {sv}.16b, {tv}.16b, {uv}.16b"),
    ("fmla_v", "", "fmla {av}.2d, {sv}.2d, {tv}.2d"), ("fmul_v", "", "fmul {dv}.2d, {sv}.2d, {tv}.2d"),
    ("fadd_v", "", "fadd {dv}.2d, {sv}.2d, {tv}.2d"), ("frintn_v", "", "frintn {dv}.2d, {sv}.2d"),
    ("fmov_dx", "", "fmov {dd}, {sx}"), ("fmov_xd", "", "fmov {dx}, {sd}"), ("ins_dx", "", "ins {av}.d[1], {sx}"),
    ("umov_xd", "", "umov {dx}, {sv}.d[1]"), ("dup_v", "", "dup {dv}.2d, {sx}"),
    ("ucvtf_dx", "", "ucvtf {dd}, {sx}"), ("fcvtzs_xd", "", "fcvtzs {dx}, {sd}"),
    ("mul_z", "sve2", "mul {dz}.d, {sz}.d, {tz}.d"), ("umulh_z", "sve2", "umulh {dz}.d, {sz}.d, {tz}.d"),
    ("mulp_z", "sve", "mul {az}.d, p0/m, {az}.d, {tz}.d"), ("umulhp_z", "sve", "umulh {az}.d, p0/m, {az}.d, {tz}.d"),
    ("mla_z", "sve", "mla {az}.d, p0/m, {sz}.d, {tz}.d"), ("umlalb_z", "sve2", "umlalb {az}.d, {sz}.s, {tz}.s"),
    ("adclb_z", "sve2", "adclb {az}.d, {sz}.d, {tz}.d"), ("add_z", "sve", "add {dz}.d, {sz}.d, {tz}.d"),
    ("lsr_z", "sve", "lsr {dz}.d, {sz}.d, #29"), ("usra_z", "sve2", "usra {az}.d, {sz}.d, #29"),
    ("tbl_z", "sve", "tbl {dz}.d, {{{sz}.d}}, {tz}.d"), ("fmla_z", "sve", "fmla {az}.d, p0/m, {sz}.d, {tz}.d"),
]
# Latency: the first operand that is read is the result of the instruction before.  name, needs, template with {c} the chained register.
LAT = [
    ("mul", "", "mul {cx}, {cx}, x25"), ("umulh", "", "umulh {cx}, {cx}, x25"), ("madd_acc", "", "madd {cx}, x25, x26, {cx}"),
    ("madd_mul", "", "madd {cx}, {cx}, x25, x26"), ("umaddl_acc", "", "umaddl {cx}, w25, w26, {cx}"),
    ("add", "", "add {cx}, {cx}, x25"), ("adds", "", "adds {cx}, {cx}, x25"), ("adcs_flag", "", "adcs {cx}, x25, x26"),
    ("add_lsr58", "", "add {cx}, x25, {cx}, lsr #58"), ("add_lsl3", "", "add {cx}, x25, {cx}, lsl #3"),
    ("extr", "", "extr {cx}, {cx}, x25, #58"), ("csel", "", "csel {cx}, {cx}, x25, cs"),
    ("ldr_chain", "", "ldr {cx}, [{cx}]"),
    ("umlal_acc", "", "umlal {cv}.2d, v24.2s, v25.2s"), ("umlal_mul", "", "umlal v0.2d, {cv}.2s, v25.2s"),
    ("umull", "", "umull {cv}.2d, {cv}.2s, v25.2s"), ("add_v2d", "", "add {cv}.2d, {cv}.2d, v24.2d"),
    ("usra_acc", "", "usra {cv}.2d, v24.2d, #29"), ("ushr", "", "ushr {cv}.2d, {cv}.2d, #29"), ("uzp1", "", "uzp1 {cv}.4s, {cv}.4s, v24.4s"),
    ("fmla_acc", "", "fmla {cv}.2d, v24.2d, v25.2d"), ("fmul", "", "fmul {cv}.2d, {cv}.2d, v26.2d"),
    ("fmov_round", "", "fmov {cd}, {cx2}\n  fmov {cx2}, {cd}"), ("ins_umov_round", "", "ins {cv}.d[0], {cx2}\n  umov {cx2}, {cv}.d[0]"),
    ("mul_z", "sve2", "mul {cz}.d, {cz}.d, z24.d"), ("umulh_z", "sve2", "umulh {cz}.d, {cz}.d, z24.d"),
    ("mla_z_acc", "sve", "mla {cz}.d, p0/m, z24.d, z25.d"), ("umlalb_z_acc", "sve2", "umlalb {cz}.d, z24.s, z25.s"),
]
# Mixes: lists of (template, count) repeated in order.  They show whether two kinds of work share a pipe, a port or the front end.
MIX = [
    ("mul+umulh", "", [("mul {dx}, {sx}, {tx}", 1), ("umulh {dx}, {sx}, {tx}", 1)]),
    ("mul+umulh+2adds", "", [("mul {dx}, {sx}, {tx}", 1), ("umulh {dx}, {sx}, {tx}", 1), ("adds {dx}, {sx}, {tx}", 1), ("adcs {dx}, {sx}, {tx}", 1)]),
    ("mul+umulh+4add", "", [("mul {dx}, {sx}, {tx}", 1), ("umulh {dx}, {sx}, {tx}", 1), ("add {dx}, {sx}, {tx}", 4)]),
    ("madd+umulh+add", "", [("madd {ax}, {sx}, {tx}, {ax}", 1), ("umulh {dx}, {sx}, {tx}", 1), ("add {dx}, {sx}, {tx}", 1)]),
    ("mul+umulh+add_lsr", "", [("mul {dx}, {sx}, {tx}", 1), ("umulh {dx}, {sx}, {tx}", 1), ("add {dx}, {sx}, {tx}, lsr #6", 1)]),
    ("adds+3adcs", "", [("adds {dx}, {sx}, {tx}", 1), ("adcs {dx}, {sx}, {tx}", 3)]),
    ("adds+7adcs", "", [("adds {dx}, {sx}, {tx}", 1), ("adcs {dx}, {sx}, {tx}", 7)]),
    ("adds+adcs+add", "", [("adds {dx}, {sx}, {tx}", 1), ("adcs {dx}, {sx}, {tx}", 1), ("add {dx}, {sx}, {tx}", 2)]),
    ("umlal+add_v", "", [("umlal {av}.2d, {sv}.2s, {tv}.2s", 1), ("add {dv}.2d, {sv}.2d, {tv}.2d", 1)]),
    ("umlal+usra", "", [("umlal {av}.2d, {sv}.2s, {tv}.2s", 1), ("usra {av}.2d, {sv}.2d, #29", 1)]),
    ("umlal+mul+umulh", "", [("umlal {av}.2d, {sv}.2s, {tv}.2s", 2), ("mul {dx}, {sx}, {tx}", 1), ("umulh {dx}, {sx}, {tx}", 1)]),
    ("umlal+mul+umulh+2add", "", [("umlal {av}.2d, {sv}.2s, {tv}.2s", 2), ("mul {dx}, {sx}, {tx}", 1), ("umulh {dx}, {sx}, {tx}", 1), ("adds {dx}, {sx}, {tx}", 1), ("adcs {dx}, {sx}, {tx}", 1)]),
    ("fmla+madd", "", [("fmla {av}.2d, {sv}.2d, {tv}.2d", 2), ("madd {ax}, {sx}, {tx}, {ax}", 1)]),
    ("fmla+mul+umulh", "", [("fmla {av}.2d, {sv}.2d, {tv}.2d", 2), ("mul {dx}, {sx}, {tx}", 1), ("umulh {dx}, {sx}, {tx}", 1)]),
    ("mulz+umulhz+mul+umulh", "sve2", [("mul {dz}.d, {sz}.d, {tz}.d", 1), ("umulh {dz}.d, {sz}.d, {tz}.d", 1), ("mul {dx}, {sx}, {tx}", 1), ("umulh {dx}, {sx}, {tx}", 1)]),
    ("fmla+add_v", "", [("fmla {av}.2d, {sv}.2d, {tv}.2d", 1), ("add {dv}.2d, {sv}.2d, {tv}.2d", 1)]),
    ("umlal+usra+2add_v", "", [("umlal {av}.2d, {sv}.2s, {tv}.2s", 1), ("usra {av}.2d, {sv}.2d, #29", 1), ("add {dv}.2d, {sv}.2d, {tv}.2d", 2)]),
    ("fmla_half", "", [("fmla {av}.2d, {sv}.2d, {tv}.2d", 1)]),
    ("fmla_computed", "", [("fmla {av}.2d, {sv}.2d, {tv}.2d", 1)]),
    ("umlal+add_v_computed", "", [("umlal {av}.2d, {sv}.2s, {tv}.2s", 1), ("add {dv}.2d, {sv}.2d, {tv}.2d", 1)]),
    ("umlal_computed", "", [("umlal {av}.2d, {sv}.2s, {tv}.2s", 1)]),
    ("mla_z+1add_z", "sve", [("mla {az}.d, p0/m, {sz}.d, {tz}.d", 1), ("add {dz}.d, {sz}.d, {tz}.d", 1)]),
    ("mla_z+2add_z", "sve", [("mla {az}.d, p0/m, {sz}.d, {tz}.d", 1), ("add {dz}.d, {sz}.d, {tz}.d", 2)]),
    ("mla_z+3add_z", "sve", [("mla {az}.d, p0/m, {sz}.d, {tz}.d", 1), ("add {dz}.d, {sz}.d, {tz}.d", 3)]),
    ("mla_z+4add_z", "sve", [("mla {az}.d, p0/m, {sz}.d, {tz}.d", 1), ("add {dz}.d, {sz}.d, {tz}.d", 4)]),
    ("umulh_z+2add_z", "sve", [("umulh {az}.d, p0/m, {az}.d, {tz}.d", 1), ("add {dz}.d, {sz}.d, {tz}.d", 2)]),
    ("mla_z+fmla_z", "sve", [("mla {az}.d, p0/m, {sz}.d, {tz}.d", 1), ("fmla {az}.d, p0/m, {sz}.d, {tz}.d", 1)]),
    ("fmla_z+add_z", "sve", [("fmla {az}.d, p0/m, {sz}.d, {tz}.d", 1), ("add {dz}.d, {sz}.d, {tz}.d", 1)]),
    ("fmla_z_computed", "sve", [("fmla {az}.d, p0/m, {sz}.d, {tz}.d", 1)]),
    ("umlalb_z+add_z", "sve2", [("umlalb {az}.d, {sz}.s, {tz}.s", 1), ("add {dz}.d, {sz}.d, {tz}.d", 1)]),
    ("2umlal+2add_v+product", "", [("umlal {av}.2d, {sv}.2s, {tv}.2s", 2), ("add {dv}.2d, {sv}.2d, {tv}.2d", 2), ("mul {dx}, {sx}, {tx}", 1), ("umulh {dx}, {sx}, {tx}", 1), ("adds {dx}, {sx}, {tx}", 1), ("adcs {dx}, {sx}, {tx}", 1)]),
    ("4fmla+2add", "", [("fmla {av}.2d, {sv}.2d, {tv}.2d", 4), ("add {dx}, {sx}, {tx}", 2)]),
    ("4fmla+4add", "", [("fmla {av}.2d, {sv}.2d, {tv}.2d", 4), ("add {dx}, {sx}, {tx}", 4)]),
    ("4fmla+2ldr_q", "", [("fmla {av}.2d, {sv}.2d, {tv}.2d", 4), ("ldr {dq}, [x28, #{o16}]", 2)]),
    ("ldp+mul+umulh", "", [("ldp {dx}, {ex}, [x28, #{o}]", 1), ("mul {dx}, {sx}, {tx}", 1), ("umulh {dx}, {sx}, {tx}", 1)]),
]
SIZES = [1024, 3 * 1024, 8 * 1024, 32 * 1024]          # bytes of straight-line code: decode width against the micro-op cache
FINE = [384, 1024, 2048, 4096, 6144, 8192, 12288, 16384, 32768, 65536]


class Regs:
    def __init__(self):
        self.n = {"x": 0, "v": 0, "z": 0}
        self.s = 0

    def fill(self, t, i):
        """Registers for the i-th copy of template t."""
        def dest(c, shift=0):
            pool = {"x": GD, "v": VD, "z": ZD}[c]
            r = pool[(self.n[c] + shift) % len(pool)]
            return r
        def src(c, k):
            pool = {"x": GS, "v": VS, "z": ZS}[c]
            return pool[(i + k) % len(pool)]
        def conv(r, form):
            n = r[1:]
            return {"x": "x", "w": "w", "v": "v", "q": "q", "d": "d", "z": "z"}[form] + n
        out = t
        used = {}
        for m in re.finditer(r"\{([adstuec])([xwvqdz])\}", t):
            role, form = m.groups()
            cls = {"x": "x", "w": "x", "v": "v", "q": "v", "d": "v", "z": "z"}[form]
            if role in "ad":
                key = ("d", cls); used.setdefault(key, dest(cls))
                out = out.replace(m.group(0), conv(used[key], form))
            elif role == "e":
                key = ("e", cls); used.setdefault(key, dest(cls, 1))
                out = out.replace(m.group(0), conv(used[key], form))
            else:
                out = out.replace(m.group(0), conv(src(cls, "stu".index(role)), form))
        for cls in ("x", "v", "z"):
            if ("d", cls) in used: self.n[cls] += 1
            if ("e", cls) in used: self.n[cls] += 1
        self.s += 1
        o = self.s
        return out.replace("{o}", str(8 * (o % 60))).replace("{o16}", str(16 * (o % 60))).replace("{o32}", str(32 * (o % 30))).replace("{{", "{").replace("}}", "}")


def throughput(t, count=96):
    r = Regs()
    return [r.fill(t, i) for i in range(count)]


def mix(parts, count=96):
    r, out, i = Regs(), [], 0
    while len(out) < count:
        for t, k in parts:
            for _ in range(k):
                out.append(r.fill(t, i)); i += 1
    return out


def latency(t, count=64):
    out = []
    for i in range(count):
        s = t.replace("{cx2}", "x1").replace("{cx}", "x1").replace("{cv}", "v0").replace("{cd}", "d0").replace("{cz}", "z0")
        out.append(s)
    return out


def straight(size, kind="mixed"):
    """size bytes of independent instructions: the front end's width, from the micro-op cache or the decoder.
    mixed: adds and eors; eor, add: one kind; product: mul, umulh, adds, adcs and two adds, as in a product;
    both: a scalar product beside two vector multiply-adds and two vector additions; wide: fmla and add in turn."""
    r, out = Regs(), []
    pattern = {"mixed": ["eor {dx}, {sx}, {tx}", "add {dx}, {sx}, #%d"], "eor": ["eor {dx}, {sx}, {tx}"], "add": ["add {dx}, {sx}, #%d"],
               "product": ["mul {dx}, {sx}, {tx}", "umulh {dx}, {sx}, {tx}", "adds {dx}, {sx}, {tx}", "adcs {dx}, {sx}, {tx}", "add {dx}, {sx}, {tx}", "eor {dx}, {sx}, {tx}"],
               "both": ["umlal {av}.2d, {sv}.2s, {tv}.2s", "mul {dx}, {sx}, {tx}", "add {dv}.2d, {sv}.2d, {tv}.2d", "umulh {dx}, {sx}, {tx}",
                        "umlal {av}.2d, {sv}.2s, {tv}.2s", "adds {dx}, {sx}, {tx}", "add {dv}.2d, {sv}.2d, {tv}.2d", "adc {dx}, {sx}, {tx}"],
               "wide": ["fmla {av}.2d, {sv}.2d, {tv}.2d", "add {dx}, {sx}, {tx}"]}[kind]
    for i in range(size // 4):
        t = pattern[i % len(pattern)]
        out.append(r.fill(t.replace("%d", str(i % 4095 + 1)), i))
    return out


def sums(lag, columns, n=120):
    """Sums of word products in two words: the additions stand lag products behind their multiplications, and so many columns are built in turn."""
    t, out = [f"x{i}" for i in [1] + list(range(9, 18)) + list(range(19, 25))], []
    for i in range(n):
        j = (i - lag) % n
        a, b = (("x2", "x3"), ("x4", "x5"), ("x6", "x7"))[j % columns]
        out += [f"mul {t[2 * (i % 8)]}, x25, x26", f"umulh {t[2 * (i % 8) + 1]}, x25, x26", f"adds {a}, {a}, {t[2 * (j % 8)]}", f"adc {b}, {b}, {t[2 * (j % 8) + 1]}"]
    return out


ARCH = {"": "", "sha3": ".arch_extension sha3", "sve": ".arch_extension sve", "sve2": ".arch_extension sve2"}


def function(name, body, needs):
    lines = [f"  .p2align 6", f"  .globl t_{name}", f"  .type t_{name}, %function", f"t_{name}:",
             "  stp x29, x30, [sp, #-160]!", "  stp x19, x20, [sp, #16]", "  stp x21, x22, [sp, #32]", "  stp x23, x24, [sp, #48]",
             "  stp x25, x26, [sp, #64]", "  stp x27, x28, [sp, #80]", "  stp d8, d9, [sp, #96]", "  stp d10, d11, [sp, #112]",
             "  stp d12, d13, [sp, #128]", "  stp d14, d15, [sp, #144]", "  mov x28, x1"]
    for k, r in enumerate(GD + GS):                                     # constant, odd, different registers
        lines.append(f"  mov {r}, #{(2 * k + 3) * 97 + 1}")
    lines.append("  movk x25, #0x1234, lsl #48\n  movk x26, #0x0567, lsl #32")
    lines.append("  fmov d24, #1.5\n  fmov d25, #0.5\n  fmov d26, #1.0\n  fmov d27, #0.25")
    for k in range(24):
        lines.append(f"  fmov d{k}, #1.0")
    lines.append("  dup v28.2d, x25\n  dup v29.2d, x26\n  dup v30.2d, x27\n  dup v31.2d, x25\n  ins v24.d[1], x25\n  ins v25.d[1], x26")
    if needs.startswith("sve"):
        lines.append("  ptrue p0.d")
    if "computed" not in name:                                          # vector sources come from loads, but for the even ones, or all, in rows so named
        keep = range(25, 32, 2) if "half" in name else range(24, 32)
        lines += [f"  str q{k}, [sp, #-16]!\n  ldr q{k}, [sp], #16" for k in keep]
    if any("[x1]" in b for b in body):
        lines.append("  mov x1, x28")                                   # ldr_chain: x1 points to itself
    lines.append(f"  .p2align 6\nL{name}_loop:")
    lines += ["  " + b for b in body]
    lines += [f"  subs x0, x0, #1", f"  b.ne L{name}_loop",
              "  ldp d14, d15, [sp, #144]", "  ldp d12, d13, [sp, #128]", "  ldp d10, d11, [sp, #112]", "  ldp d8, d9, [sp, #96]",
              "  ldp x27, x28, [sp, #80]", "  ldp x25, x26, [sp, #64]", "  ldp x23, x24, [sp, #48]", "  ldp x21, x22, [sp, #32]",
              "  ldp x19, x20, [sp, #16]", "  ldp x29, x30, [sp], #160", "  ret", f"  .size t_{name}, .-t_{name}"]
    return "\n".join(([ARCH[needs]] if needs else []) + lines)


def main(out, extra=()):
    """extra: mixes given on the command line as NAME=TEMPLATE:COUNT;TEMPLATE:COUNT (templates as in MIX)."""
    for e in extra:
        name, spec = e.split("=", 1)
        name, needs = (name.split("@") + [""])[:2]          # name@sve, name@sve2, name@sha3
        MIX.append((name, needs, [(p.rsplit(":", 1)[0], int(p.rsplit(":", 1)[1])) for p in spec.split(";")]))
    tests, text = [], ["// Generated by a64_prices.py; do not edit.", ".text"]
    for name, needs, t in ONE:
        body = throughput(t)
        tests.append((name, "throughput", needs, len(body))); text.append(function(name + "_thr", body, needs))
    for name, needs, t in LAT:
        body = latency(t)
        n = len(body) * (2 if "\n" in t else 1)
        tests.append((name, "latency", needs, n)); text.append(function(name + "_lat", body, needs))
    for name, needs, parts in MIX:
        body = mix(parts)
        fn = re.sub(r"\W", "_", name)
        tests.append((name, "mix", needs, len(body), fn)); text.append(function(fn + "_mix", body, needs))
    for columns in (1, 2, 3):
        for lag in (0, 4, 7):
            body, nm = sums(lag, columns), f"sums_{columns}columns_lag{lag}"
            tests.append((nm, "mix", "", len(body), nm)); text.append(function(nm + "_mix", body, ""))
    for size in SIZES:
        body = straight(size)
        tests.append((f"straight_{size // 1024}k", "front", "", len(body))); text.append(function(f"straight_{size // 1024}k_front", body, ""))
    for kind in ("eor", "add", "product", "both", "wide"):
        for size in FINE:
            body = straight(size, kind)
            nm = f"{kind}_{size}b"
            tests.append((nm, "front", "", len(body))); text.append(function(nm + "_front", body, ""))
    text.append('  .section .note.GNU-stack,"",%progbits')
    open(os.path.join(out, "a64_prices.S"), "w").write("\n".join(text) + "\n")
    h = ["/* Generated by a64_prices.py; do not edit. */"]
    for t in tests:
        fn = (t[4] if len(t) > 4 else t[0]) + {"throughput": "_thr", "latency": "_lat", "mix": "_mix", "front": "_front"}[t[1]]
        h.append(f"void t_{fn}(long n, void *buf);")
    h.append("static const struct test TESTS[] = {")
    for t in tests:
        fn = (t[4] if len(t) > 4 else t[0]) + {"throughput": "_thr", "latency": "_lat", "mix": "_mix", "front": "_front"}[t[1]]
        h.append(f'  {{"{t[0]}", "{t[1]}", "{t[2]}", {t[3]}, t_{fn}}},')
    h.append("};")
    open(os.path.join(out, "a64_tests.h"), "w").write("\n".join(h) + "\n")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else ".", sys.argv[2:])
