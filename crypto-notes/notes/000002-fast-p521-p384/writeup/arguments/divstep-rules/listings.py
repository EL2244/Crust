#!/usr/bin/env python3
"""x86-64 listings of the divstep rules of chapter 7. Each listing is run on 64-bit words, flags included, against its rule on
integers. Printed: instructions, and cycles of the longest dependency loop when every instruction has latency one.
Words: A = 64 f and B = 128 g. K1, K63, ONES and INC are registers that hold constants."""
import random, re
from fractions import Fraction
M = 2**64; sg = lambda x, w=64: x % 2**w - (2**w if x % 2**w >> (w - 1) else 0)
CONST = dict(K1=1, K63=63, ONES=M - 1, INC=(1 - 2**32) % M)

def step(line, r, ready):
    "one instruction on registers r (flags CF, SF, ZF among them); ready[x] is the cycle at which x is available"
    op, *a = re.split(r"[ ,]+", line.strip()); w = 32 if op.endswith("32") else 64; op = op.removesuffix("32"); m = 2**w
    v = lambda x: (int(x) if re.fullmatch(r"-?\d+", x) else r[x]) % m
    regs = lambda xs: [x for x in xs if not re.fullmatch(r"-?\d+", x) and x not in CONST]
    res = lambda x, cf: {a[0]: x % m, "CF": cf, "SF": x % m >> (w - 1), "ZF": x % m == 0}
    if op == "sarx": rd, out = a[1:], {a[0]: (sg(v(a[1])) >> v(a[2]) % 64) % m}
    elif op == "shrx": rd, out = a[1:], {a[0]: v(a[1]) >> v(a[2]) % 64}
    elif op == "rorx": rd, out = a[1:], {a[0]: (v(a[1]) >> v(a[2]) | v(a[1]) << 64 - v(a[2])) % m}
    elif op == "lea": rd = a[1].strip("[]").split("+"); out = {a[0]: sum(map(v, rd)) % m}
    elif op == "mov": rd, out = a[1:], {a[0]: v(a[1])}
    elif op == "not": rd, out = a, {a[0]: ~v(a[0]) % m}
    elif op == "bzhi": rd = a[1:]; i = r[a[2]] % 256; out = res(v(a[1]) if i >= w else v(a[1]) % 2**i, i >= w)
    elif op == "andn": rd, out = a[1:], res(~v(a[1]) & v(a[2]), 0)
    elif op == "neg": rd, out = a, res(-v(a[0]), v(a[0]) != 0)
    elif op == "xor": rd, out = a, res(v(a[0]) ^ v(a[1]), 0)
    elif op == "or": rd, out = a, res(v(a[0]) | v(a[1]), 0)
    elif op == "add": rd, out = a, res(v(a[0]) + v(a[1]), v(a[0]) + v(a[1]) >= m)
    elif op == "adc": rd, out = a + ["CF"], res(v(a[0]) + v(a[1]) + r["CF"], v(a[0]) + v(a[1]) + r["CF"] >= m)
    elif op == "sub": rd, out = a, res(v(a[0]) - v(a[1]), v(a[0]) < v(a[1]))
    elif op == "cmp": rd = a; out = res(v(a[0]) - v(a[1]), v(a[0]) < v(a[1])); del out[a[0]]
    elif op.startswith("cmov"):
        f = {"c": "CF", "s": "SF", "z": "ZF"}[op[-1]]; rd = a + [f]; out = {a[0]: v(a[1]) if bool(r[f]) != (op[4] == "n") else v(a[0])}
    else: raise ValueError(line)
    t = 1 + max([ready.get(x, 0) for x in regs(rd)], default=0)
    r.update(out); ready.update(dict.fromkeys(out, t))

def run(prog, state, ready=None):
    "prog: lines, then a renaming of the state's registers for the next step"
    r = dict(CONST, **state); ready = {} if ready is None else ready
    for line in prog[0]: step(line, r, ready)
    ready.update({k: ready.get(x, 0) for k, x in prog[1].items()})
    return {k: r[x] for k, x in prog[1].items()}

def lines(text, **rename): return [l for l in text.strip().splitlines()], rename
def join(*ps):
    "listings in sequence, registers renamed so that no copy is needed"
    out, name = [], {k: k for k in ps[0][1]}
    for n, (ls, ren) in enumerate(ps):
        local = dict(name)
        def sub(m):
            x = m.group(0)
            return x if x in CONST else local.setdefault(x, x + "'" * n)
        for l in ls: op, rest = l.split(" ", 1); out.append(op + " " + re.sub(r"[A-Za-z]\w*", sub, rest))
        name = {k: local[x] for k, x in ren.items()}
    return out, name

HALF = lines("""
sarx H, B, K1
bzhi T, A, B
sarx z, c, K63
lea i, [c+1]
neg c
cmp z, T
cmovc A, H
cmovc i, c
xor T, z
sub H, T""", A="A", B="H", c="i")
ONE = ([l.replace("neg", "not") for l in HALF[0]], HALF[1])
def public(sign, inc, negate=True):
    "the counter as W = (2^31 + c) + 2^32 (2^31 - c); m is its negation, kept from the step before if negate is false"
    new = "i" if inc else "W"
    return (["sarx H, B, K1", "bzhi T, A, B"] + ["rorx m, W, 32"] * negate + ["lea i, [W+INC]"] * inc +
            ["bzhi32 s, W, B", "cmovs A, H", f"cmovs {new}, m", ("add" if sign > 0 else "sub") + " H, T"], dict(A="A", B="H", W=new, m="m"))
THREE = join(public(-1, 0), public(-1, 1, False), public(1, 1))
NONE = lines("""
sarx H, B, K1
bzhi T, A, B
cmovc A, H
sub H, T""", A="A", B="H")
SECOND = (lines("""
sarx z, c, K63
shrx p, B, 7
or p, z
andn e, p, K1
sarx B, B, e
lea c, [c+e]""")[0] + [l for l in HALF[0] if not l.startswith("sarx z")], HALF[1])
RADIX4 = lines("""
andn m, K, ONES
lea i, [K+2]
sarx n, K, K63
sarx H, B, K1
bzhi T, A, B
lea G, [H+T]
sarx Q, G, K1
mov F, H
cmovnc F, Q
cmovc n, ONES
adc m, 1
bzhi U, A, G
xor U, n
lea V, [Q+U+1]
bzhi S, K, H
cmovs A, F
cmovs i, m""", A="A", B="V", K="i")
SIZES = lines("""
sarx H, B, K1
cmovs N, H
cmovns P, H
bzhi T, A, B
add H, T
mov A, N
cmovs A, P""", A="A", B="H", P="P", N="N", SF="SF")

def plain(s_add, s_swap, a, k):
    def rule(c, f, g):
        if g % 2 == 0: return c + a, f, g // 2
        return (k - c, g, (g + s_swap * f) // 2) if c >= 0 else (c + a, f, (g + s_add * f) // 2)
    return rule
half = plain(1, -1, 1, 0)
def chain(*rules):
    def rule(c, f, g):
        for x in rules: c, f, g = x(c, f, g)
        return c, f, g
    return rule
def second(c, f, g): return half(c + 1, f, g // 2) if c >= 0 and g % 2 == 0 else half(c, f, g)
def radix4(c, f, g):
    if g % 4 == 0: return c + 2, f, g // 4
    if g % 2 == 0: return (-c, g // 2, (g // 2 - f) // 2) if c >= 0 else (c + 2, f, (g + 2 * f) // 4)
    h = (g + f if (g + f) % 4 == 0 else g - f) // 4
    return (1 - c, g, h) if c >= 0 else (c + 2, f, h)
def sizes(c, f, g):
    "f and g of opposite signs (0 counts as positive): add, halve, and keep the pair opposite"
    h = (g + g % 2 * f) // 2
    return c, (f if (h < 0) == (g < 0) else g), h
both = lambda c: (2**31 + c + 2**32 * (2**31 - c)) % M
counter = (lambda c, f, g, e: dict(A=64 * f % M, B=(128 * g + e) % M, c=c % M), lambda s: (sg(s["c"]), sg(s["A"]), sg(s["B"]) >> 1))
biased = (lambda c, f, g, e: dict(A=64 * f % M, B=(128 * g + e) % M, K=2**63 + c), lambda s: (s["K"] - 2**63, sg(s["A"]), sg(s["B"]) >> 1))
rotated = (lambda c, f, g, e: dict(A=64 * f % M, B=128 * g % M, W=both(c), m=0), lambda s: (s["W"] % 2**32 - 2**31, sg(s["A"]), sg(s["B"]) >> 1))
bare = (lambda c, f, g, e: dict(A=64 * f % M, B=128 * g % M), lambda s: (0, sg(s["A"]), sg(s["B"]) >> 1))
signed = (lambda c, f, g, e: dict(A=64 * f % M, B=128 * g % M, P=64 * f % M, N=64 * f % M, SF=g < 0), bare[1])
#        name, listing, divsteps of the rule in it, rule, words
RULES = [("half-delta", HALF, 1, half, counter),
         ("delta = 1", ONE, 1, plain(1, -1, 1, -1), counter),
         ("always subtract", public(-1, 1), 1, plain(-1, -1, 1, 0), rotated),
         ("period three", THREE, 3, chain(plain(-1, -1, 0, 0), plain(-1, -1, 1, 0), plain(1, 1, 1, 0)), rotated),
         ("no counter", NONE, 1, lambda c, f, g: (0,) + plain(-1, -1, 0, 0)(0, f, g)[1:], bare),
         ("two steps merged", join(HALF, HALF), 1, chain(half, half), counter),
         ("second halving", SECOND, 1, second, counter),
         ("radix 4", RADIX4, 1, radix4, biased),
         ("size comparison", SIZES, 1, sizes, signed)]

def check(prog, rule, words, R):
    for _ in range(4000):
        c, f, g = R.randrange(-9, 9), R.randrange(-2**50, 2**50) | 1, R.randrange(-2**50, 2**50)
        if words is signed: c, g = 0, abs(g) * (1 if f < 0 else -1) - (f > 0)
        if words is bare: c = 0
        s = words[0](c, f, g, R.randrange(2))
        for _ in range(8):                          # several steps in a row: what a step leaves in the words serves the next
            s = run(prog, s); c, f, g = rule(c, f, g)
            assert words[1](s) == (c, 64 * f, 64 * g)
def loop(prog, words):
    s, ready, t = words[0](0, 1, -2, 0), {}, []
    for _ in range(240): s = run(prog, s, ready); t.append(max(ready.values()))
    return Fraction(t[239] - t[119], 120)

if __name__ == "__main__":
    R = random.Random(1); print("rule; instructions a step; cycles a step")
    for name, prog, n, rule, words in RULES:
        check(prog, rule, words, R)
        print("%s; %s; %s" % (name, Fraction(len(prog[0]), n), loop(prog, words) / n))
    for name, prog, *_ in RULES: print("\n" + name + "\n  " + "\n  ".join(prog[0]) + "\n  next: " + ", ".join(f"{k} = {x}" for k, x in prog[1].items()))
