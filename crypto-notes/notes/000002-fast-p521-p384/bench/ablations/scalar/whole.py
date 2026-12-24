#!/usr/bin/env python3
"""Whole calls from searched kernels.
   whole.py cold KIND/FIELD OUT      the program of tables, start and end for anneal.c (step search of run.py orders it)
   whole.py build LIB OUT.so LIST    a shared object, with LIB = libfastp.a of the C implementation; a line of LIST is NAME KIND SPEC KERNEL.s COLD.s ENDS.s
                                     (the kind 'ends': starts and ends of the chains, the test of the point, the affine result), and gives p384_mul_NAME or p521_mul_NAME
KIND: table4 .. table6 (odd multiples on an isomorphic curve), affine4 .. (by one inversion), affine-y4 .., projective4 .., merged-level, merged-inverse, merged-prepared."""
import os, re, sys, hashlib, random, subprocess, tempfile
from gen import field
from formulas import *
import kernels, plans
from tape import Tape
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE + "/../../../writeup/programs")
symbol = lambda spec: "k" + hashlib.sha256(spec.encode()).hexdigest()[:6]
TANGENT = "f = F**2; L = 3*(X0 - f)*(X0 + f)"
SLOPE = "f = F**2; f = 9*f; h = 3*X0; t = 3*(f - h)*(h + f); n = half(t); m = n**2; q = 3*U0; q = half(q); k = q**2; t = k*h; u = "      # entries are (3x, 9y)
START = {6: dict(g=TANGENT + "; g = -U0**2", w="f = F**2; a = -3*f**2", V="V = F**2", L=TANGENT),
         9: dict(g=TANGENT + "; g = U0**2", w="f = F**2; a = -3*f**2", V="V = F**2", b=SLOPE + "2*m - 24*t", c=SLOPE + "m - 12*t")}
END521 = dict(n="Xo = X; h = U; Yo = half(h); h = Z; Zo = h*F", ahead="f = g; h = X; Xo = f*h; h = f**2; Yo = half(h); h = Z; Zo = h*F", y="Xo = X; Yo = U; h = Z; Zo = h*F", hom="Xo = X; Yo = U; Zo = Z",
              **{c: f"h = k; h = 24*h; f = h**2; t = m; s = u; Xo = h*(2*t - {t}s); f = f*h; t = q; Yo = 2*f*t; h = h*F; t = Z; Zo = h*t" for c, t in (("b", ""), ("c", "2*"))})
END521 = {c: t.replace(" = ", " ? ") for c, t in END521.items()}
CHECK = "f = x**2; h = f - three; t = h*x; s = y**2; h = s - t; den = h - b"      # zero on the curve
AFFINE = dict(jac="f = inv**2; x = Xo*f; h = f*inv; y = Yo*h", hom="x = Xo*inv; y = Yo*inv")
HEAD = "x y one three up cube den inv F X0 U0 Z0 X U Z L g a V Xo Yo Zo b n m u k q e0 e1 e2 e3 e4 e5".split()


class Curve:
    def __init__(s, F):
        import curves; c = curves.P384 if F.W == 6 else curves.P521
        s.p, s.n, s.b, s.G, s.bits, s.name, s.L = c.p, c.n, c.b, (c.gx, c.gy), c.p.bit_length(), f"p{c.p.bit_length()}", (c.p.bit_length() + 7) // 8
    def add(s, a, b):
        if a is None or b is None: return b if a is None else a
        if a[0] == b[0] and (a[1] + b[1]) % s.p == 0: return None
        m = (3 * a[0] * a[0] - 3) * pow(2 * a[1], -1, s.p) if a[0] == b[0] else (b[1] - a[1]) * pow(b[0] - a[0], -1, s.p)
        x = (m * m - a[0] - b[0]) % s.p; return x, (m * (a[0] - x) - a[1]) % s.p
    def times(s, k, a):
        r = None
        for bit in bin(k % s.n)[2:]: r = s.add(r, r); r = s.add(r, a) if bit == "1" else r
        return r


def layout(kind, C):
    """The windows from the top: (bit, width of each digit, digits, doublings before it)."""
    if kind[0] != "m": w = int(kind[-1]); return [(w * i, w, 1, w) for i in reversed(range(-(-C.bits // w)))]
    m, r = divmod(C.bits - 10, 10); tens = lambda m: [(10 * i, 5, 2, 10) for i in reversed(range(m))]
    if r == 1: return [(C.bits - 1, 0, 0, 0), (10 * m, 5, 2, int(kind[-1]))] + tens(m)      # the top digit is 1: the chain starts at 2^10 P, a few doublings earlier
    return [(C.bits - 10, 5, 2, 0), (10 * m, r, 1, r)] + tens(m)


def cold(kind, F, name):
    C = Curve(F); L = plans.Lines(); x, y = (L("x*up"), L("y*up")) if F.unit != 1 else "xy"; loose = F.L if F.W == 6 else type(F.L)((12, 12)); tripled = "-s" in kind
    names = lambda t, n: [f"{t}{c}{i}" for i in range(n) for c in "xu"]
    def triple(t, n):
        for i in range(n): L(f"3*{t}x{i}_", f"{t}x{i}"); L(f"half({L(f'9*{t}u{i}_', how='?')})" if kind[0] == "m" else f"9*{t}u{i}_", f"{t}u{i}")
    end = "Zo = Z*F; " + ("h = half(U); Yo = h*cube; Xo = X*up" if F.unit != 1 else "Yo = half(U)")
    if kind == "ends": return Tape(F, name, HEAD, list(START[F.W].values()) + ([end] if F.W == 6 else list(END521.values())) + [CHECK, *AFFINE.values()], dict.fromkeys("X U Z".split() + ("g m u k q" if F.W == 9 else "Xo Yo").split(), loose), HEAD[-6:])
    if kind[0] == "m":
        how = kind.split("-")[1].rstrip("124"); rows = layout(kind, C); both = [i for i, r in enumerate(rows) if r[2] == 2]; one = [i for i, r in enumerate(rows) if r[2] < 2][0]; row = lambda i: (f"rx{i}" + "_" * tripled, f"ru{i}" + "_" * tripled)
        plans.two_tables(L, x, y, lambda j: (f"ax{j // 2}", f"au{j // 2}") if j % 2 else (f"bx{j // 64}", f"bu{j // 64}") if j % 64 else ("sx", "su"), one == 0 and 1024 >> rows[1][3]); L.cut()
        single = ([((f"ax{i}", f"au{i}"), (f"cx{i}", f"cu{i}")) for i in range(16)] + [(("sx", "su"), row(0))] * (one == 0), [(f"bx{i}", f"dx{i}") for i in range(16)]) if how == "prepared" else (("sx", "su"), row(one))
        plans.sums(L, [((f"px{i}", f"pu{i}"), (f"qx{i}", f"qu{i}")) for i in range(len(both))], [row(i) for i in both], single, how, F.unit)
        if tripled: triple("r", len(rows))
        many = -(-len(rows) // 16) * 16; fixed = HEAD + ["F0", "sx", "su"] + names("a", 16) + names("b", 16) + names("r", len(rows)) + names("p", many) + names("q", many) + (names("c", 16) + [f"dx{i}" for i in range(16)]) * (how == "prepared")
    elif kind[0] == "p":
        n = 1 << int(kind[-1]) - 1; fixed = HEAD + [f"t{c}{i}" for i in range(max(n, 16)) for c in "xyz"]
        def run(text, sub, out={}):
            made = {}; lines = lines_of(text)
            for j, (d, _, e) in enumerate(lines): made[d] = L(re.sub(r"[A-Za-z]\w*", lambda m: made.get(m[0], sub.get(m[0], m[0])), e), out.get(d))
            return made
        L("x" if F.unit == 1 else "x*up", "tx0"); L("y" if F.unit == 1 else "y*up", "ty0"); L("one", "tz0"); L.text = L.text[-3:]; two = run(kernels.RCB_DBL, dict(X="tx0", Y="ty0", Z="tz0"))
        for i in range(1, n): run(kernels.RCB_ADD, dict(X=f"tx{i - 1}", Y=f"ty{i - 1}", Z=f"tz{i - 1}", x=two["X"], y=two["Y"], z=two["Z"]), {c: f"t{c.lower()}{i}" for c in "XYZ"})
    else:
        n = 1 << int(kind[-1]) - 1; fixed = HEAD + names("t", max(n, 16))
        plans.odd_multiples(L, x, y, n, lambda j: (f"tx{j // 2}" + "_" * tripled, f"tu{j // 2}" + "_" * tripled), kind[0] == "a" and F.unit, "-y" in kind or tripled)
        if tripled: triple("t", n)
    L.cut(); t = Tape(F, name, fixed, L.phases, {}); assert all(t.top[n] == F.T or t.top[n] < F.T for n in fixed); return t


def adapt(spec, F):
    """The kernel, the lines before and after it, where its state comes from and goes to, and turns of its loop for a number of doublings."""
    name = spec.split("/")[0]; K = kernels.KERNELS[name]; st = K["state"]; form = K.get("held") or ("hom" if "b" in st else "n"); slope = form in "bc"
    start = START[F.W].get(form if slope else next((c for c in "gwVL" if c in st), None)); src = dict(X="X0", U="U0", Y="U0", Z="three" if slope else "U0" if form == "ahead" else "Z0", w="a")
    end = END521[form] if F.W == 9 else None if form == "hom" else "Zo = Z*F; " + ("h = half(U); Yo = h*cube; Xo = X*up" if F.unit != 1 else "Yo = half(U)")
    return K, form, start, end, {x: src.get(x, x if x in HEAD and (slope or x not in "nmukq") else "one") for x in st}, lambda w: (w - K.get("extra", 0)) // K.get("per", 1)


def signs(spec, F, C, w):
    """(a, b) with: a window turns R and the entry T into a 2^w R + b T.  This is also the check of the kernel's formulas on the curve."""
    K, form, start, end, src, turns = adapt(spec, F); R, T = C.times(5, C.G), C.times(11, C.G); plain = type("Plain", (), dict(p=C.p, unit=1)); c = (3, 9) if form in "bc" else (1, 2) if "u" in K["rows"] else (1, 1)
    env = dict(X0=c[0] * R[0], U0=c[1] * R[1], Z0=1, F=1, one=1, three=3, up=1, cube=1, b=C.b, k=0); model(plain, start or "", env); env.update({x: env[v] for x, v in src.items()})
    parts = {p: t[0] if isinstance(t, list) else t for p, t in K["parts"].items()}
    for i in range(turns(w)):
        if i and "head" in parts: model(plain, parts["head"], env)
        model(plain, parts["body"], env)
    env.update(zip(K["rows"], (c[0] * T[0], c[1] * T[1], 1))); model(plain, parts["add"], env); env["U"] = env.get("Y" if "Y" in K["state"] else "U"); env["F"] = 1; model(plain, end or END521["hom"], env)
    i = pow(env["Zo"], -1, C.p); X = env.get("Xo", env.get("X")); got = (X * i % C.p, env["Yo"] * i % C.p) if form == "hom" else (X * i * i % C.p, env["Yo"] * i ** 3 % C.p)
    return next((a, b) for a in (1, -1) for b in (1, -1) if C.times(a * 5 * 2 ** w + b * 11, C.G) == got)


def array(name, words): return f"static const u64 {name}[] = {{" + ", ".join(f"0x{x:x}" for x in words) + "};\n"
def wide(x, n): return [x >> 64 * i & M64 for i in range(n)]
def constants(F, C): return array("consts", [w for c in (1, 3, F.unit, F.unit ** 2, pow(F.unit, -1, C.p)) for w in F.words(c * F.unit % C.p)]) + array("B", F.words(C.b * F.unit % C.p)) + array("N", wide(C.n, F.W)) + array("P1", wide(C.p + 1, 6) if F.W == 6 else [x + 1 for x in F.words(C.p)])


def core_mul(kind, spec, F, T):
    """C text of core(R, k, P), and the form of R."""
    C = Curve(F); K, form, start, end, src, turns = adapt(spec, F); W = F.W; rows = layout(kind, C); hom = form == "hom"; ew = 3 * W if kind[0] == "p" else 2 * W; merged = kind[0] == "m"; st = K["state"]; sigma, flip = 1, []
    for r in rows[:0:-1]: a, b = signs(spec, F, C, r[3]); flip.append(sigma * b); sigma *= a
    flip = [f * (-1 if "level" in kind else 1) for f in [sigma] + flip[::-1]]; w0 = rows[-1][1] * rows[-1][2]; bits = max(C.bits, rows[0][0] + rows[0][1] * rows[0][2])
    low = lambda k: k % (2 << w0) - (1 << w0); bad = [C.n + 2 * d for d in range(1 - (1 << w0), 0, 2) if low(C.n + 2 * d) == d and not hom and not os.environ.get("NO_FIX")]
    o = constants(F, C) + (array("bad", wide(bad[0], W)) + array("good", wide(2 * C.n - bad[0], W + 1)) if bad else "#define bad 0\n#define good 0\n")
    pad = lambda n: -(-n // 16) * 16; n = len(rows); E = cold("ends", F, symbol("ends/" + spec.split("/")[1])); phase = lambda k: f"{T.name}(mem + FIRST, 0, {k});\n" if isinstance(k, int) else f"{E.name}(mem + FIRST, 0, {E.phases.index(k)});\n"
    o += f"static void core(u64 *R, const u64 *k, const u64 *P) {{\n    u64 mem[{max(T.high // 8, 0 if merged else T.place['tx0'] // 8 + pad(n) * ew) + 16}], h[{W + 1}], st[{W * len(st) + 2}]; u8 ix[2][{pad(n + 1)}] = {{0}}, mi[2][{pad(n + 1)}] = {{0}};\n"
    o += f"    u8 turn = recode(h, k, N, bad, good, {W}, {bits}); memcpy(M(x), P, {16 * W}); memcpy(M(one), consts, {32 * W}); memcpy(M(b), B, {8 * W}); memcpy(M(F), consts, {8 * W});\n    " + phase(0)
    if kind[0] == "a": o += f"    invert(M(inv), M(den), {W}); " + phase(1)
    lay = lambda t, count, words=ew: f"    narrow(M({t}) + {W}, {ew}, {count});\n" * (W == 9 and words > W) + f"    planes(pl, M({t}), {max(1, count // 16)}, {words}, {words});\n"
    look = lambda out, groups, words, q, count: f"    for (int j = 0; j < {pad(count)}; j += 16) look({out} + j * {ew}, {ew}, pl, {groups}, {words}, ix[{q}] + j, mi[{q}] + j, {W}, {W});\n" + f"    mend({out} + {W}, {ew}, {count}, mi[{q}], P1, {W}, {int(W == 6)});\n" * (words > W)
    fl = lambda idx: "(const u8[]){" + ", ".join("255" if flip[i] < 0 else "0" for i in idx) + "}"
    if not merged:
        w = rows[0][1]; groups = max(1, (1 << w - 1) // 16)
        o += f"    u64 *rows = M(tx0); v pl[{ew * groups * 8}];\n    for (int j = 0; j < {n}; j++) digit(&ix[0][j], &mi[0][j], h, {w} * ({n - 1} - j), {w}), mi[0][j] ^= turn ^ {fl(range(n))}[j];\n" + lay("tx0", 1 << w - 1) + look("rows", groups, ew, 0, n)
    else:
        both = [i for i, r in enumerate(rows) if r[2] == 2]; one = [i for i, r in enumerate(rows) if r[2] < 2][0]; m = len(both); how = kind.split("-")[1].rstrip("124")
        o += f"    u64 *rows = M(rx0); v pl[{ew * 8}];\n    for (int j = 0; j < {m}; j++) {{ int at = (const short[]){{{', '.join(str(rows[i][0]) for i in both)}}}[j]; u8 f = turn ^ {fl(both)}[j];\n"
        o += f"        digit(&ix[0][j], &mi[0][j], h, at + 5, 5); digit(&ix[1][j], &mi[1][j], h, at, 5); mi[0][j] ^= f; mi[1][j] ^= f; }}\n"
        if one: o += f"    digit(&ix[1][{m}], &mi[1][{m}], h, {rows[one][0]}, {rows[one][1]}); mi[1][{m}] ^= turn ^ {fl([one])}[0];\n"
        else: o += f"    mi[1][{m}] = turn ^ {fl([0])}[0]; narrow(M(su), 0, 1); for (int i = 0; i < {W}; i++) M(su)[i] ^= -(u64)(mi[1][{m}] & 1);\n    mend(M(su), 0, 1, mi[1] + {m}, P1, {W}, 0);\n"
        single = lambda to: f"    memcpy(M({to}), M(qx{m}), {8 * ew});\n" * bool(one)
        o += lay("bx0", 16) + look("M(px0)", 1, ew, 0, m) + lay("ax0", 16) + look("M(qx0)", 1, ew, 1, m + bool(one)) + single("sx") * (how != "prepared") + "    " + phase(1)
        if how == "inverse": o += f"    invert(M(inv), M(den), {W}); " + phase(2) + f"    memcpy(M(F), M(F0), {8 * W});\n"
        if how == "prepared": o += lay("dx0", 16, W) + look("M(px0)", 1, W, 0, m) + lay("cx0", 16) + look("M(qx0)", 1, ew, 1, m + bool(one)) + single(f"rx{one}") + "    " + phase(2)
    o += f"    memcpy(M(X0), rows, {8 * ew});" + f" memcpy(M(Z0), M(one), {8 * W});" * (ew == 2 * W) + "\n" + ("    " + phase(start) if start else "")
    o += "".join(f"    memcpy(st + {W * i}, M({src[x]}), {8 * W});\n" for i, x in enumerate(st)) + f"    {symbol(spec)}(st, rows + {ew}, {n - 1}, {turns(rows[1][3])});\n"
    if not end: return o + f"    memcpy(R, st, {24 * W});\n}}\n", "hom"
    o += "".join(f"    memcpy(M({'U' if x == 'Y' else x}), st + {W * i}, {8 * W});\n" for i, x in enumerate(st) if x in "XUYZgmukq") + "    " + phase(end)
    return o + f"    memcpy(R, M({'Xo' if 'Xo' in end else 'X'}), {8 * W}); memcpy(R + {W}, M(Yo), {16 * W});\n}}\n", "hom" if hom else "jac"


def shell(F, name, form, ends, depth):
    """C text of the call: bytes in, tests, core, inversion, bytes out."""
    assert F.unit == 1; C, W, E = Curve(F), F.W, cold("ends", F, ends); wide = int(W == 9); phase = lambda text: f"{ends}(mem + FIRST, 0, {E.phases.index(text)});"
    return f"""EXPORT int {C.name}_mul_{name}(u8 *out, const u8 *k, const u8 *P) {{
    u64 mem[{E.high // 8 + 16}], s[9], w[9], rest = 0, ok = shell_scalar(s, k, {wide});
    ok &= shell_number(w, P, {wide}); element(M(x), w, {W}); ok &= shell_number(w, P + {C.L}, {wide}); element(M(y), w, {W});
    memcpy(M(one), consts, {32 * W}); memcpy(M(b), B, {8 * W}); {phase(CHECK)} number(w, M(den), {W});
    for (int i = 0; i < 9; i++) rest |= w[i];
    ok &= ((rest | -rest) >> 63) - 1;
    core(M(Xo), s, M(x)); invert(M(inv), M(Zo), {W}); {phase(AFFINE[form])}
    number(w, M(x), {W}); shell_store(out, w, ok, {wide}); number(w, M(y), {W}); shell_store(out + {C.L}, w, ok, {wide});
    memset(mem, 0, sizeof mem); memset(s, 0, 72); memset(w, 0, 72); __asm__("" : : "r"(mem), "r"(s), "r"(w) : "memory"); wipe({depth}); return ~ok & 1;
}}
"""


def padded(code, data):
    """Alignment written out as one-byte no-ops, as in the code that was timed; and the bytes."""
    parts = re.split(r"  \.p2align (\d+),0x90\n", code)
    with tempfile.TemporaryDirectory() as d:
        def assemble(t): open(d + "/a.s", "w").write(".text\n" + data + ".org 4096, 0\n" + t); subprocess.run(f"as -o {d}/a.o {d}/a.s && objcopy -O binary -j .text {d}/a.o {d}/a.bin", shell=True, check=True)
        assemble("".join(p if i % 2 == 0 else f"pad{i}a:\n  .p2align {p},0x90\npad{i}b:\n" for i, p in enumerate(parts)))
        at = {l.split()[2]: int(l.split()[0], 16) for l in subprocess.run(["nm", d + "/a.o"], capture_output=True, text=True).stdout.splitlines()}
        code = "".join(p if i % 2 == 0 else f"  .fill {at[f'pad{i}b'] - at[f'pad{i}a']}, 1, 0x90\n" for i, p in enumerate(parts)); assemble(code)
        return code, open(d + "/a.bin", "rb").read()[4096:]


def assembly(path, name, first_count=False, turns=None):
    """The text that anneal.c wrote, after a check that it assembles to the bytes that were timed."""
    code, data = open(path).read().split("#@ data\n")
    mine, timed = padded(code, data)[1], open(path + ".bin", "rb").read()[4096:]
    assert timed[:len(mine)] == mine and not timed[len(mine):].strip(b"\0"), f"{path}: the text is not the code that was timed"      # anneal.c may fill the end with zeros
    old = re.search(r"^(k[0-9a-f]{6}):$", code, re.M)[1]; code, data = code.replace(old, name), data.replace(old, name)
    if turns: code = re.sub(r"  movq \$\d+, (\d+)\(%rsp\)\n", lambda m: f"  movq $" f"{turns}, {m[1]}(%rsp)\n", code, count=1)      # one text serves all widths of window
    if first_count:                                     # the first window takes its number of doublings from the fourth argument
        m = re.search(r"  movq \$(\d+), (\d+)\(%rsp\)\n", code); at = int(m[2])
        code = code.replace(m[0], f"  xorl %eax, %eax\n  movq {at + 8}(%rsp,%rax), %rax\n  movq %rax, {at}(%rsp)\n  movq $" f"{m[1]}, {at + 8}(%rsp)\n").replace("  xorl %ebp, %ebp\n  movdqu 0(%rdi)", f"  movq %rcx, {at + 8}(%rsp)\n  xorl %ebp, %ebp\n  movdqu 0(%rdi)", 1)
    frame = max([int(x) for x in re.findall(r"subq \$(\d+), %rsp", code)] + [0])
    return f".text\n.p2align 12\n.globl {name}\n.hidden {name}\n" + padded(code, data)[0] + ".section .rodata\n.p2align 6\n" + data + '.section .note.GNU-stack,"",@progbits\n', frame


def build(lib, out, listing):
    d = out + ".d"; os.makedirs(d, exist_ok=True); files = []; done = set()
    for line in open(listing):
        name, kind, spec, *paths = line.split(); F = field(spec.split("/")[1]); head = '#include "whole.h"\n'
        cname = symbol(f"{kind}/{spec.split('/')[1]}"); T = cold(kind, F, cname)
        body, form = core_mul(kind, spec, F, T); frame = 0
        if F.W == 9:                                    # the end takes the state to be within 12 of p a limb
            kept = paths[0][:-1] + "txt.state"; state = eval(open(kept).read()) if os.path.exists(kept) else __import__("gen").make(spec.replace("window10-", "window-"))[2].state
            assert max(max(t) for t in state.values() if t[0] != "wide") <= 12, "the state may be larger than the end takes it to be"
        ename = symbol("ends/" + spec.split("/")[1])
        for sym, p in zip((symbol(spec), cname, ename), paths):
            a, f = assembly(p, sym, kind[0] == "m" and sym == symbol(spec), "window" in spec and sym == symbol(spec) and kernels.KERNELS[spec.split("/")[0]]["repeat"]); frame = max(frame, f)
            if sym not in done: done.add(sym); open(f"{d}/{sym}.s", "w").write(a); files.append(f"{d}/{sym}.s")
        head += f"void {symbol(spec)}(u64 *, const u64 *, u64, u64), {cname}(u64 *, u64, u64), {ename}(u64 *, u64, u64);\n#define FIRST {F.scratch // 8 + 8}\n#define M(n) (mem + 8 + at_##n)\nenum {{ " + ", ".join(f"at_{n} = {a // 8}" for n, a in T.place.items()) + " };\n"
        open(f"{d}/{name}.c", "w").write(head + body.replace("static void core", "void core")); subprocess.run(f"cc -O2 -mavx2 -mbmi2 -madx -fstack-usage -I{HERE} -c -o {d}/{name}.o {d}/{name}.c", shell=True, check=True)
        used = max(int(l.split("\t")[1]) for l in open(f"{d}/{name}.su")); text = head + body.replace("static void core", "static __attribute__((noinline)) void core") + shell(F, name, form, ename, (used + max(frame, 600) + 200) // 8 * 8)
        print(name, "products of the cold part", T.products, "stack", used + frame)
        open(f"{d}/{name}.c", "w").write(text); files.append(f"{d}/{name}.c")
    subprocess.run(f"cc -O2 -mavx2 -mbmi2 -madx -fPIC -fvisibility=hidden -shared -Wl,-Bsymbolic -I{HERE} -I{HERE}/../../../code/small/c -o {out} {' '.join(files)} {HERE}/shell.c {lib}", shell=True, check=True)


if __name__ == "__main__":
    if sys.argv[1] == "cold": kind, fs = sys.argv[2].split("/")[:2]; t = cold(kind, field(fs), symbol(f"{kind}/{fs}")); t.write(sys.argv[3]); print(kind, "products, squares:", t.products, "routines", len(t.leaves), "bytes of memory", t.high)
    else: build(os.path.abspath(sys.argv[2]), sys.argv[3], sys.argv[4])
