#!/usr/bin/env python3
# fp_vectors.py params/primes.json > code/core/tests/fp_vectors.in: reference values for tests/fp.rs.
import json, random, sys
from fractions import Fraction as Fr
C = json.load(open(sys.argv[1])); random.seed(1)
def w(x, n=None):
    n = n or max(1, (x.bit_length() + 63) // 64)
    return "&[" + ",".join(str((x >> 64 * i) % 2**64) for i in range(n)) + "]"
def ls(v): return "&[" + ",".join(map(str, v)) + "]"
def neg(t, a):
    d = len(t); r = [0] * d
    for i, x in enumerate(t):
        if x:
            for j, y in enumerate(a): r[(i + j) % d] += x * y * (-1 if i + j >= d else 1)
    return r
print("&[")
for cat, d in (("cat3", 64), ("cat3", 256), ("cat1", 256)):
    c = C[cat]; p = int(c["p"]); g = int(c["g"]); R = c["rings"][str(d)]; t = R["t"]; y0 = int(R["y0"]); tp = list(map(int, R["t_prime"]))
    for it in range(3):
        a, b = random.getrandbits(832), random.getrandbits(832)
        if it == 1: a, b = p - 1, 2**832 - 1
        if it == 2: a = 0
        e = random.getrandbits(64); z = [random.choice([-1, 1]) * (2**47 - 1) if it == 1 else random.randrange(-2**47 + 1, 2**47) for _ in range(2 * d)]
        k = [random.randrange(-2**16, 2**16 + 1) for _ in range(d)]; mu = b % p
        u = [mu * x % p for x in tp]; cen = [(x << 128) // p for x in u]
        x = [Fr(v, p) - (2 * v >= p) + kk for v, kk in zip(u, k, strict=True)]; lift = neg(t, x); assert all(v.denominator == 1 for v in lift)
        out = [a % p, (a + b) % p, (a - b) % p, a * b % p, pow(a, g, p), pow(a, p - 2, p), pow(a, e % 2**25, p), a * pow(b, 2, p) * pow(a, 4, p) % p,
               sum(v * pow(y0, j, p) for j, v in enumerate(z[1::2])) % p]
        print("V{p:%s,nb:%d,g:%s,t:%s,y0:%s,tp0:%s,a:%s,b:%s,e:%d,z:%s,k:%s,out:&[%s],cen:%s,lift:%s}," % (w(p), c["p_bytes"], w(g), ls(t), w(y0), w(tp[0] % p),
              w(a, 13), w(b, 13), e, ls(z), ls(k), ",".join(ls(list(v.to_bytes(c["p_bytes"], "little"))) for v in out), ls(cen), ls([int(v) for v in lift])))
print("]")
