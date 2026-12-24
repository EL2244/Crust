#!/usr/bin/env python3
"""Small facts of chapter 4: the recoding for either sign, operation counts added up from the catalogue and from two routines, rows of the cost model,
a windowed chain from the x-coordinate alone, the ladder in three rounds, what X, N, L say about Z, and the discriminants of Frobenius."""
import json, os, random, re, sys
from math import log2, prod
from sympy import isprime
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(here, "../shapes"))
import chain_shapes as cs
CAT = {f["id"]: f for f in json.load(open(os.path.join(here, "../../../formulas/catalogue.json")))["formulas"]}
CURVES = {
    "P-384": (2**384 - 2**128 - 2**96 + 2**32 - 1, 2**384 - 0x389cb27e0bc8d220a7e5f24db74f58851313e695333ad68d,
              0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef),
    "P-521": (2**521 - 1, 2**521 - 0x5ae79787c40d069948033feb708f65a2fc44a36477663b851449048e16ec79bf7,
              0x51953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00)}
random.seed(4)
cost = lambda *ids: sum(sum(v for k, v in CAT[i]["cost"].items() if k in "MS") for i in ids)

def program(name):
    """The lines of a catalogue formula as a function on residues."""
    f = CAT[name]; code = []
    for l in f["lines"]:
        if l["kind"] != "line": continue
        t = re.findall(r"[A-Za-z]\w*'*|\d+|\S", l["text"].replace("[", "(").replace("]", ")")); s = ""
        for i, w in enumerate(t):
            if i and re.match(r"[\w)]", t[i - 1][-1].replace("'", "_")) and re.match(r"[\w(]", w): s += "*"
            s += "**" if w == "^" else w.replace("'", "_p")
        assert "/" not in s
        code.append((l["var"].replace("'", "_p"), compile(s, name, "eval")))
    def run(p, *args):
        v = dict(zip(f["inputs"], args))
        for x, c in code: v[x] = eval(c, {}, v) % p
        return [v[o.replace("'", "_p")] for o in f["outputs"]]
    return run

def add(P, Q, a, p):
    if P is None or Q is None: return Q or P
    if P[0] == Q[0] and (P[1] + Q[1]) % p == 0: return None
    m = ((3*P[0]**2 + a)*pow(2*P[1], -1, p) if P == Q else (P[1] - Q[1])*pow(P[0] - Q[0], -1, p)) % p
    x = (m*m - P[0] - Q[0]) % p; return x, (m*(P[0] - x) - P[1]) % p
def mul(k, P, a, p):
    R = None
    for bit in bin(k)[2:]: R = add(R, R, a, p); R = add(R, P, a, p) if bit == "1" else R
    return R
def point(p, b):
    while True:
        x = random.randrange(p); f = (x**3 - 3*x + b) % p; y = pow(f, (p + 1)//4, p)
        if y*y % p == f: return x, y
signs = lambda u, L: sum((2*(u >> i & 1) - 1) << i for i in range(L))

# 1. recoding
ok = all(0 <= (u := (K - 1)//2 + 2**(L - 1)) < 2**L and signs(u, L) == K for L in range(1, 13) for K in range(1 - 2**L, 2**L, 2))
for (p, n, b), L in zip(CURVES.values(), (384, 528)):
    for k in [1, 2, n - 1] + [random.randrange(1, n) for _ in range(200)]:
        h = k*(n + 1)//2 % n; u = h + (2**L - 1 - n)//2; ok &= u < 2**L and signs(u, L) == 2*h - n and (2*h - n - k) % n == 0
assert ok
print("recoding of every odd K with |K| < 2^L, L <= 12, and of 2k' - n:", ok)

# 2. counts of multiplications and squarings
ends = 3 + 4            # test of the curve equation, conversion to affine coordinates
# the routines with six-bit windows and mulx: windows and ends from the formulas in the generator's files, tables from the calls in the assembly
small = os.path.join(here, "../../../code/small")
def products(file, *names):
    text = open(os.path.join(small, "gen", file)).read()
    lines = " ".join(re.search(r"const (?:\w+, )?%s(?:, \w+)? = (.*?)\n(?=const|\n)" % n, text, re.S)[1] for n in names)
    return len(re.findall(r"[A-Za-z]\w*\*(?=[A-Za-z])", lines))
def calls(start, end, pattern):
    text = re.search(r"^L%s:$(.*?)^L%s:" % (start, end), open(os.path.join(small, "asm/machine_x86_64.S")).read(), re.M | re.S)[1]
    return sum(len(re.findall(pattern, l)) for l in re.findall(r"call (\w+)", text))
r = "fastp384_times_adx_"
w = 6*products("times384x.go", "double384x") - 3 + products("times384x.go", "add384x")      # the first doubling finds its tangent made
t = calls(r + "table", r + "planes", "full384(?:mul|sqr)"); c = 63*w + t + products("times384x.go", "start384x", "end384x")
assert t == cost("odd-63-jacobian") and w == 5*cost("dbl-tangent-4m4s") + cost("dbl-tangent-last-3m3s", "madd-neg-tangent-half-10m3s")
print("P-384, gen/times384x.go: window %d, table %d, in all %d = %.3f a bit, with validation and affine result %.3f" % (w, t, c, c/384, (c + ends)/384))
r = "fastp521_times_adx_"
w = 5*products("times521x.go", "double521x") + products("times521x.go", "add521x", "slope521x")
t = calls(r + "table", r + "pair", "product1|square1") + 14*products("times521x.go", "conjugates521x")      # the last level is a loop over 14 pairs
c = 86*w + t + products("times521x.go", "start521x", "slope521x") + 1
print("P-521, gen/times521x.go: window %d, table %d, in all %d = %.3f a bit, with validation and affine result %.3f" % (w, t, c, c/521, (c + ends)/521))
print("table to 15: from states %d, with kept values %d; exit %d, table %d, product of the denominators 1: %d" % (
    cost("plane-odd-multiples-15"), cost("plane-read-four-15m3s", "six-sums-ratio-31m7s"),
    cost("plane-exit-point-7m4s"), cost("table-8-chain"), cost("plane-exit-point-7m4s", "table-8-chain") + 1))
t = -(-cost("table-32-chain-211")//4)
print("six-bit windows in four lanes: 63 * %d + %d rounds = %.2f a bit" % (r := len(CAT["win64-sub-17r4-twice"]["rounds"]), t, (63*r + t)/384))
print("tripling: %.2f multiplications a bit, %.2f rounds a bit" % (cost("tpl-frame-4r4")/log2(3), len(CAT["tpl-frame-4r4"]["rounds"])/log2(3)))

# 3. the cost model, relative to the merged digits of the timed call
for name, bits, call, q, ln, scan, used in cs.rows():
    over = lambda s: 100*(cs.cost(s, bits, *q, ln, scan) - cs.cost(used, bits, *q, ln, scan))/call
    print(name, ", ".join("%s %+.1f%%" % ("+".join(map(str, s)), over(s)) for s in [(5,), (6,), (7,), (5, 5), (6, 6), (4, 4, 4), (4, 4, 4, 4)]))

# 4. six-bit windows from x alone; the coefficient enters the first tangent of the table and the first tangent of the chain
lift, table, dbl, last, madd = map(program, ["lift-from-x", "table-32-chain-215", "dbl-tangent-4m4s", "dbl-tangent-last-3m3s", "madd-tangent-10m3s"])
def xonly(k, x, p, n, b):
    m = -(-n.bit_length()//6); K = k if k & 1 else n - k
    K = 2*n - K if K == n ^ 126 else K
    u = (K - 1)//2 + 2**(6*m - 1); d = [2*(u >> 6*i & 63) - 63 for i in range(m)]
    f, X, N, _ = lift(p, x, b); *T, F = table(p, X, N*(p + 1)//2 % p, -3*f*f % p)
    entry = lambda e: (T[abs(e) - 1], T[abs(e)] if e > 0 else -T[abs(e)] % p)
    X, N = entry(d[-1]); Z, c = 1, f*F*F % p; L = 3*(X - c)*(X + c) % p
    for e in d[-2::-1]:
        for _ in range(5): X, N, Z, L = dbl(p, X, N, Z, L)
        X, N, Z, L = madd(p, *last(p, X, N, Z, L), *entry(e))
    D = f*(Z*F)**2 % p
    return X*pow(D, -1, p) % p if pow(D, (p - 1)//2, p) == 1 else None
for name, (p, n, b) in CURVES.items():
    good = bad = 0
    for k in [1, 2, 102, n - 102, n - 1] + [random.randrange(1, n) for _ in range(10)]:
        P = point(p, b); good += xonly(k, P[0], p, n, b) == mul(k, P, -3, p)[0]
        x = next(x for x in iter(lambda: random.randrange(p), None) if pow(x**3 - 3*x + b, (p - 1)//2, p) != 1)
        bad += xonly(k, x, p, n, b) is None
    assert good == bad == 15
    print(name, "from x alone: right on %d of 15 points, refused on %d of 15 points of the twist" % (good, bad))

# 5. ladder-coz-8m3s with d = (q - r)^2 carried in the state: rounds of 4, 4 and 3
def step(p, q, r, u, v, d):
    uv, uu, qd, rd = u*v % p, u*u % p, q*d % p, r*d % p                      # round 1
    e = uv - qd; f = uu + e
    a, c, ee, r1 = uv*f % p, uu*rd % p, e*e % p, uu*uv % p                   # round 2
    g = a - c; k = ee - g
    v1, h, d1 = uu*g % p, (f - qd)*k % p, k*k % p                            # round 3
    return (k + r1) % p, r1, (v1 + h) % p, v1, d1
ok = True
for p, n, b in CURVES.values():
    P = point(p, b); R = add(P, P, -3, p); k = random.randrange(n//2, n - 1); z = 1
    q, r, u, v = 0, R[0] - P[0], 2*P[1], -2*R[1]; d = (q - r)**2 % p
    for bit in bin(k)[3:]:
        if bit == "1": q, r, u, v, z = r, q, v, u, -z
        z = z*u*(q - r) % p; q, r, u, v, d = step(p, q, r, u, v, d)
        if bit == "1": q, r, u, v, z = r, q, v, u, -z
    ok &= ((q*pow(z, -2, p) + P[0]) % p, u*pow(2*z**3, -1, p) % p) == mul(k, P, -3, p)
assert ok
print("ladder, 8M + 3S in rounds of 4, 4, 3:", ok)

# 6. X, N, L give Z^4 (a != 0) and Z^6 (b != 0); (P, Z) and (-P, -Z) have the same X, N, L
ok = True
for p, n, b in CURVES.values():
    x, y = point(p, b); Z = random.randrange(1, p); st = lambda y, Z: (x*Z**2 % p, 2*y*Z**3 % p, (3*x*x - 3)*Z**4 % p)
    X, N, L = st(y, Z); z4 = (3*X*X - L)*pow(3, -1, p) % p; z6 = (N*N - 4*X**3 + 12*X*z4)*pow(4*b, -1, p) % p
    ok &= z4 == Z**4 % p and z6 == Z**6 % p and st(-y, -Z) == (X, N, L) and X*z4*pow(z6, -1, p) % p == x
assert ok
print("Z^4 and Z^6 from X, N, L:", ok)

# 7. 4p - t^2, factored (primality by sympy's test). If it is D f^2 with -D a discriminant, an endomorphism that is not an integer has degree at least D/4.
KNOWN = {"P-384": [17299349, 295429921339288635355502201959], "P-521": [5, 8000067766243453, 1173758523082355533, 41556388089068586871, 100158966103874728681]}
for name, (p, n, b) in CURVES.items():
    D = 4*p - (p + 1 - n)**2; s = KNOWN[name]; m, rem = divmod(D, prod(s)); assert rem == 0 and all(map(isprime, s)) and all(m % q for q in s)
    assert isprime(m)
    print(name, "4p - t^2 is squarefree, %d bits: %s and a prime of %d bits" % (D.bit_length(), " ".join(map(str, s)), m.bit_length()))
