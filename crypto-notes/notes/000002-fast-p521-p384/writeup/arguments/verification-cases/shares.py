#!/usr/bin/env python3
"""How often fastp_check_claim and fastp_check_claims take their complete paths, counted in the portable backend of the C implementation."""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../verification-counts")
from counted import *

for c in CURVES.values():
    x, rnd, n, t = Code(c), random.Random(8), c.n, 1 << (c.bits + 5) // 6
    scalar = lambda: rnd.randrange(1, n)

    def slow(claim, status):
        result = x.call("check_claim", claim)
        assert result[0] == status
        return result[3]
    honest = [x.claim(scalar(), scalar(), scalar()) for _ in range(20000)]
    print(f"{c.name} single claims on the complete path: {sum(slow(y, 0) for y in honest)} of {len(honest)} true ones with random key, R and h")
    print(f"  of 2000 false ones with R = [i/j]A, for which no private key is needed; t = 2^{t.bit_length() - 1} is the distance of the teeth")
    for name, i, j in (("1", 1, 1), ("-1", -1, 1), ("2", 2, 1), ("3", 3, 1), ("1/3", 1, 3), ("5/3", 5, 3), ("16", 16, 1), ("t", t, 1), ("-t", -t, 1),
                       ("t^2", t * t, 1), ("1/t", 1, t), ("1/t^2", 1, t * t), ("t^3", t**3, 1),
                       ("t - 1", t - 1, 1), ("(t^2 + t + 1)/(t^2 - t + 1)", t * t + t + 1, t * t - t + 1), ("(t^2 + t - 1)/(t^2 - t - 1)", t * t + t - 1, t * t - t - 1)):
        print(f"    i/j = {name}: {sum(slow(x.claim(a, a * i * pow(j, -1, n), scalar(), scalar()), 1) for a in [scalar() for _ in range(2000)])}")

    A, R, e, s, h = c.multiple(scalar()), c.multiple(scalar()), scalar(), scalar(), 3 * (t.bit_length() - 1)
    k1, k2 = e * pow(s, -1, n) % n, R[0] * pow(s, -1, n) % n
    bits = signs(k2, n, 2 * h, 2 * t)
    low, high = 2 * t + sum(b << i for i, b in enumerate(bits[:h])), sum(b << i for i, b in enumerate(bits[h:]))
    wrong = c.multiple(pow(high, -1, n), c.add(R, c.neg(c.muladd(k1, low % n, A))))
    false = c.i2b(e << 8 * c.size - c.bits), c.size, c.i2b(R[0] % n) + c.i2b(s)
    assert x.call("verify", c.xy(A), *false)[0] == 1 and x.call("verify_multiples", c.xy(A) + c.xy(wrong), 2, *false)[0] == 0
    print("  fastp_verify_multiples accepts a false signature with a second point that is made without the private key")

    def singly(claims):
        result = x.batch(claims, rnd)
        assert result[0] == 0
        return result[5] > 0
    print(f"  batches checked one by one: {sum(singly(honest[i:i + 64]) for i in range(0, 19200, 64))} of 300 with 64 such true claims")
    pairs = [(i, j) for j in range(14) for i in range(j)]
    print("  of 14 true claims, places counted from 0:")
    print("    one claim at two places:", *(p for p in pairs if singly(honest[:p[1]] + [honest[p[0]]] + honest[p[1] + 1:14])))
    a = [scalar() for _ in range(14)]
    keys = lambda i, j, k: honest[:i] + [x.claim(a[i], scalar(), scalar())] + honest[i + 1:j] + [x.claim(k, scalar(), scalar())] + honest[j + 1:14]
    print("    one key at two places:", *([p for p in pairs if singly(keys(*p, a[p[0]]))] or ["none"]))
    print("    opposite keys at two places:", *(p for p in pairs if singly(keys(*p, -a[p[0]]))))
    spare, made = lambda v: 1 << 41 * v, lambda key, r: x.claim(key, r, scalar())
    alone = {"the last R is [2^123 - 2^82]G": honest[:63] + [made(scalar(), spare(3) - spare(2))], "the last key is [2^123]G": honest[:63] + [made(spare(3), scalar())],
             "the first keys are A and A + G": [made(a[0], scalar()), made(a[0] + 1, scalar())] + honest[2:64]}
    three = lambda i, j, k: [x.claim(scalar(), {i: a[0], j: a[1], k: a[0] + a[1]}[m], scalar()) if m in (i, j, k) else honest[m] for m in range(7)]
    print("    of seven, the last of three R is the sum of the others:", *(p for p in [(i, j, k) for k in range(7) for j in range(k) for i in range(j)] if singly(three(*p))))
    print("  of 64 true claims, with G and the spare points [2^(41 v)]G that fill the tables:")
    for what, claims in alone.items(): print(f"    {what}:", "one by one" if singly(claims) else "in one sum")
