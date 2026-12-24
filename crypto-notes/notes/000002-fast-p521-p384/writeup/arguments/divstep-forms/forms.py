#!/usr/bin/env python3
"""Word programs for divsteps in chapter 7: each listing is run against its rule, and its instructions and its longest dependency loop are counted
(one cycle an instruction, copies not counted).  Then the precision of short 2-adic inverses.
usage: python3 forms.py > out/forms.txt   (a few seconds)"""
import random
R = random.Random(7)
W = 64
sg = lambda x: (x + 2**(W - 1)) % 2**W - 2**(W - 1)
bzhi = lambda a, i: a if i % 256 >= 64 else a % 2**W % 2**(i % 256)
half = lambda c, f, g: (c + 1, f, g // 2) if g % 2 == 0 else (-c, g, (g - f) // 2) if c >= 0 else (c + 1, f, (g + f) // 2)
bare = lambda c, f, g: (c, f, g // 2) if g % 2 == 0 else (c, g, (g - f) // 2)

def parse(text):
    "one instruction between semicolons; a primed name is the next value of a register; a flag is a second result"
    return [(a.strip().replace("'", "_"), compile(b.strip().replace("'", "_"), "", "eval")) for a, b in (x.split("=", 1) for x in text.split(";"))]
def run(prog, regs):
    env = dict(regs, bzhi=bzhi, W=W)
    for out, code in prog:
        v = eval(code, {}, env)
        for o, x in zip(out.split(","), v if "," in out else [v]): env[o] = sg(x)
    return {r: env[r + "_"] for r in regs}
def loop(prog, regs, n=60):
    t = dict.fromkeys(regs, 0)
    for _ in range(n):
        for out, code in prog:
            d = 1 + max(t[x] for x in code.co_names if x in t)
            for o in out.split(","): t[o] = d
        t = {r: t[r + "_"] for r in regs}
    return round(max(t.values()) / n)

# name, rule, listing, registers for (c, f, g, stray bit e), (c, f, g) from the registers
scaled = lambda r: (r["A"] // 64, r["G"] // 128)
STEPS = [
 ("masked, packed", half, "m=z>>63; b=g&1; o=-b; s=m&o; h=g>>1; t=x^m; t=t&o; g'=h-t; a=g'&s; x'=x-a; t=z^s; z'=t-1",
  lambda c, f, g, e: dict(z=-1 - c, x=(-f - 1) // 2, g=g), lambda r: (-1 - r["z"], -2 * r["x"] - 1, r["g"])),
 ("masks by bzhi, counter times 63", half, "i=y<<7; h=y>>1; c=z>>63; s=bzhi(c,i); t=x^c; t=bzhi(t,i); y'=h-t; t=z^s; z'=t-63; a=s&y'; x'=x-a",
  lambda c, f, g, e: dict(z=63 * (-1 - c) + 31, x=(-f - 1) // 2, y=g), lambda r: (-1 - (r["z"] - 31) // 63, -2 * r["x"] - 1, r["y"])),
 ("selection by bzhi", half, "T=bzhi(A,G); n=y>>63; H=G>>1; i=y+1; m=-y; s=n%2**W<T%2**W; X=T^n; G'=H-X; A'=H if s else A; y'=m if s else i",
  lambda c, f, g, e: dict(y=c, A=64 * f, G=128 * g + e), lambda r: (r["y"],) + scaled(r)),
 ("counter by exclusive or", half, "n=Z>>63; T=bzhi(A,G); s=bzhi(n,G); H=G>>1; X=T^n; G'=H+X+1; A'=H if s<0 else A; t=Z^s; Z'=t+2",
  lambda c, f, g, e: dict(Z=sg(2**63 + 2 * c + e), A=64 * f, G=128 * g + e), lambda r: (sg(r["Z"] - 2**63) // 2,) + scaled(r)),
 ("counter times 4097", half, "n=Z>>63; T=bzhi(A,G); s=bzhi(n,G); H=G>>1; X=T^n; G'=H+X+1; A'=H if s<0 else A; t=Z^s; Z'=t+4097",
  lambda c, f, g, e: dict(Z=sg(2**63 + 4097 * c + 2048 + R.randrange(-2000, 2000)), A=64 * f, G=128 * g + e), lambda r: (sg(r["Z"] - 2**63) // 4097,) + scaled(r)),
 ("swap by bzhi on the counter", half, "n=Z>>63; T=bzhi(A,G); H=G>>1; X=T^n; i=Z+2; m=1-Z; s=bzhi(Z,G); G'=H+X+1; A'=H if s<0 else A; Z'=m if s<0 else i",
  lambda c, f, g, e: dict(Z=sg(2**63 + 2 * c + R.randrange(2)), A=64 * f, G=128 * g + e), lambda r: (sg(r["Z"] - 2**63) // 2,) + scaled(r)),
 ("no counter", bare, "H=G>>1; T,s=bzhi(A,G),G%256>=64; A'=H if s else A; G'=H-T",
  lambda c, f, g, e: dict(A=64 * f, G=128 * g), lambda r: (None,) + scaled(r)),
]
for name, rule, text, enc, dec in STEPS:
    prog, bad = parse(text), 0
    for _ in range(20000):
        c, f, g, e = R.randrange(-9, 9), R.randrange(-2**50, 2**50) | 1, R.randrange(-2**50, 2**50), R.randrange(2)
        got, want = dec(run(prog, enc(c, f, g, e))), rule(c, f, g)
        bad += got[1:] != want[1:] or got[0] not in (None, want[0])
    print("step, %s: %d instructions, loop of %d cycles, wrong in %d of 20000 states" % (name, len(prog), loop(prog, enc(0, 1, 0, 0)), bad))

a, b = (parse(text) for name in ("swap by bzhi on the counter", "counter by exclusive or") for n, _, text, _, _ in STEPS if n == name)
t = dict.fromkeys("ZAG", 0)
for i in range(120):
    for out, code in (a, b)[i % 2]: t[out] = 1 + max(t[x] for x in code.co_names if x in t)
    t = {r: t[r + "_"] for r in "ZAG"}
print("alternating the two steps on the counter 2^63 + 2 c: %.1f instructions and %.1f cycles a step" % ((len(a) + len(b)) / 2, max(t.values()) / 120))

def bits(start):
    "the number of low bits in which start(f) is -1/f, for every odd f below 2^16"
    return min(((e := 1 + f * start(f)) & -e or 2**99).bit_length() - 1 for f in range(1, 2**16, 2))
five = lambda f: 3 * f ^ -4
cubic = lambda f, y: y * (f * y * (f * y + 3) + 3)
newton = lambda f, y: y * (2 + f * y)
table = lambda f: -pow(f % 128, -1, 128)
series = lambda f, P: P * (1 + ((z := 1 + P * f) + z * z) * (1 + z * z))
for name, s in (("-f", lambda f: -f), ("3f xor -4", five), ("f (9 f^2 + 118)", lambda f: f * (9 * f * f + 118)), ("table of 64 bytes", table),
                ("3f xor -4, error squared three times", lambda f: newton(f, newton(f, newton(f, five(f))))),
                ("3f xor -4, cubic", lambda f: cubic(f, five(f))), ("3f xor -4, cubic, Newton", lambda f: newton(f, cubic(f, five(f)))),
                ("table, series of five terms", lambda f: series(f, table(f)))):
    print("-1/f from %s: %d bits" % (name, bits(s)))
