"""The form with ring nodes of proofs/generic-short-answers.md, section 5, as a toy that signs for a stock ML-DSA-65 verifier.

Run:  python3 dispersed_ring.py

Nodes are the powers y^i in Z[y]/(y^16 + 1), and all sharings vanish at the seven unused nodes. The circuit and the
vectors are the stand-ins of dispersed_toy.py. Each control must fail.
"""
import random
import sys
from math import ceil, comb

from sympy import nextprime

from _dispersed import Key, verify

D, REAL, failed = 16, list(range(25)), []
ONE, ZERO = [1] + [0] * (D - 1), [0] * D


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def rot(a, k):
    out = [0] * D
    for t, x in enumerate(a):
        e = t + k % 32
        out[e % D] = -x if e // D % 2 else x
    return out


def mul(a, b):
    out = [0] * D
    for t, x in enumerate(a):
        for u, z in enumerate(b):
            out[(t + u) % D] += x * z if t + u < D else -x * z
    return out


def add(*v):
    return [sum(c) for c in zip(*v)]


def sub(a, b):
    return [x - z for x, z in zip(a, b)]


def gaps(i, nodes):
    """The product of y^i - y^j over the nodes j."""
    a = ONE
    for j in nodes:
        a = sub(rot(a, i), rot(a, j))
    return a


def run(f, T, g, form, silent, less=0, noise=2 ** 20, dim=3):
    """Gives bytes, bits of P/B', whether random sets sign, whether the given set decodes at the bounds, and whether shifts keep their bound."""
    rng, base, n = random.Random(5), Key(25, f, T, 1, form, 2), f + g
    W = n * 2 ** (25 - n)
    polys = ceil(base.bits / (g * D * 256))
    k = ceil(base.bits / (g * D * polys))
    p0, b = nextprime(2 ** k), k + (W * 17 // 16).bit_length() - less
    gamma = 2 ** (f + 7) * sum(comb(f + j, j) for j in range(g))
    flood = 2 ** 192 * polys * D * gamma * k * D * noise  # under a module key each bit's error covers all coefficients
    P = nextprime(36 * p0 * W * flood)
    uniform = lambda: [rng.randrange(P) for _ in range(D)]
    inner = lambda u, v: add(*(mul(x, z) for x, z in zip(u, v)))
    key, share = [uniform() for _ in range(dim - 1)] + [ONE], {i: [] for i in REAL}
    for j in range(g):
        low = [[uniform() for _ in key] for _ in range(f)]
        for i in REAL:
            share[i].append([mul(gaps(i, range(25, 32)), add(rot(key[c], i * (f + j)), *(rot(low[e][c], i * e) for e in range(f)))) for c in range(dim)])
    msg, S = b"ring nodes", sorted(rng.sample(range(1, 26), T)) if form == "named" else None
    true = base.circuit(msg, S)
    out, scale, ct = int.from_bytes(true, "little"), [(2 ** (t + 1) * P + p0) // (2 * p0) for t in range(k)], {}
    for m in range(polys):
        for j in range(g):
            x = [sum(c for t, c in enumerate(scale) if out >> ((m * g + j) * D + q) * k + t & 1) + rng.choice((-1, 1)) * k * D * noise for q in range(D)]
            v = [uniform() for _ in range(dim - 1)]
            ct[m, j] = v + [sub(x, inner(v, key[:-1]))]
    V = {i: [[x % P for x in add(*(inner(ct[m, j], share[i][j]) for j in range(g)))] for m in range(polys)] for i in REAL}

    def combine(values):
        Z = [ONE]  # the monic polynomial that vanishes at unused and silent nodes, lowest coefficient first
        for j in set(range(32)) - set(values):
            Z = [sub(a, rot(c, j)) for a, c in zip([ZERO] + Z, Z + [ZERO])]
        w, result = {i: gaps(i, set(REAL) - set(values)) for i in values}, 0
        for m in range(polys):
            words = {}
            for s in range(1, g + 1):  # row s gives the coefficient of X^(32 - s), which reads the words from g - s on
                r = [(2 * p0 * (x % P) + P) // (2 * P) * pow(32, -1, p0) for x in add(*(mul(rot(w[i], i * s), values[i][m]) for i in values))]
                for j in range(g - s + 1, min(g, 33 - s - f)):
                    r = sub(r, mul(Z[32 - s - f - j], words[j]))
                words[g - s] = [x % p0 for x in r]
            result |= sum(words[j][q] << ((m * g + j) * D + q) * k for j in range(g) for q in range(D))
        return None if result >> base.bits else result.to_bytes(base.bits // 8, "little")

    def answer(i):
        sent = [[(2 ** (b + 1) * ((x + rng.randint(-flood, flood)) % P) + P) // (2 * P) % 2 ** b for x in v] for v in V[i]]
        return [[(2 * P * y + 2 ** b) >> b + 1 for y in v] for v in sent]
    signs = all(verify(base.pk, msg, base.unwrap(msg, combine({i: answer(i) for i in rng.sample(REAL, n)}),
                                                 {i: base.token(i, msg, S) for i in S or rng.sample(range(1, 26), T)})) for _ in range(4))
    most, edge = flood + (P >> b + 1) + 1, True
    for s in range(1, g + 1):  # all errors at their bounds, signed toward the first coefficient of row s
        values = {}
        for i in set(REAL) - set(silent):
            u = rot(gaps(i, silent), i * s)
            sign = [1 if u[0] >= 0 else -1] + [-1 if u[D - q] >= 0 else 1 for q in range(1, D)]
            values[i] = [[x + z * most for x, z in zip(v, sign)] for v in V[i]]
        edge &= combine(values) == true
    within = True
    for _ in range(50):
        *C, i = rng.sample(REAL, f + 1)
        h = [ONE] + [ZERO] * g
        for x in C + [i]:
            for t in range(1, g):
                h[t] = add(h[t], rot(h[t - 1], x))
        within &= sum(sum(map(abs, mul(mul(gaps(i, range(25, 32)), gaps(i, C)), h[j]))) for j in range(g)) <= gamma
    return ceil(polys * D * b / 8) + (0 if form == "open" else 32), (P // noise).bit_length(), signs, edge, within


WIDE = list(range(8))
print(f"eight silent neighbours give the weight {sum(sum(map(abs, gaps(i, WIDE))) for i in set(REAL) - set(WIDE))}, under the bound {17 * 256}")
for name, args, printed in (("f = 8, any 17", (8, 17, 9, "any", WIDE), 456), ("f = 8, named", (8, 17, 9, "named", WIDE), 430),
                            ("f = 16, no wrap", (16, 17, 1, "open", WIDE), 3500), ("f = 12, all 25", (12, 13, 13, "any", []), 328)):
    sent, ratio, *good = run(*args)
    check(f"{name}: {sent} B, P/B' of {ratio} bits; signs, decodes at the bounds, shifts within Gamma", sent == printed and all(good))
check("control: three bits less fail at the bounds", not run(8, 17, 9, "any", WIDE, less=3)[3])
check("control: eight bits less do not sign", not run(8, 17, 9, "any", WIDE, less=8)[2])
word = ceil(8 * (3309 + 32 * 33) / (34 * 64))
check("67 of 100 at f = 33, ring degree 64: 488 B by the same count", 64 * (word + (67 * 2 ** 33 * 17 // 16).bit_length()) // 8 + 32 == 488)
print(f"{len(failed)} checks failed")
sys.exit(1 if failed else 0)
