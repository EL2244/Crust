"""Least row counts for FORS, chained FORS, tree-cut and hypercube one-time signatures and the walk; a toy adaptive cover game."""

from math import *
import hashlib


def lb(r, q, M):
    return lgamma(q + 1) - lgamma(r + 1) - lgamma(q - r + 1) - r * log(M) + (q - r) * log1p(-1 / M)


def mix(f, q, M):
    s = 0
    for r in range(1, min(q, int(q / M * 6 + 80)) + 1):
        s += exp(lb(r, q, M)) * f(r)
    return -log2(s)


q = 4096
# FORS plain and chained, 5 slots
for lgN in (22.3, 26.3):
    for g in (0, 12):
        bp = bc = None
        for D in range(1, 7):
            for top in (2, 3, 4, 5):
                t = top * 5 ** (D - 1)
                internal = sum(top * 5**i for i in range(D - 1))
                for k in range(5, 140):
                    for ch in (0, 1):
                        if ch and top == 5:
                            continue
                        n = k * (t + internal + (0 if ch else 1))
                        if n + k * t / 4 > 2**15:
                            continue
                        Mx = 2**lgN / n
                        for hh in (floor(log(Mx, 5)), ceil(log(Mx, 5))):
                            M = min(Mx, 5**hh)
                            rows = hh + (k * D + 1 if ch else k * (D + 1) + ceil((k - 1) / 4))
                            b = bc if ch else bp
                            if b and rows >= b[0]:
                                continue
                            if g + mix(lambda r: (1 - (1 - 1 / t) ** r) ** k, q, M) >= 128:
                                if ch:
                                    bc = (rows, D, t, k, round(M), n)
                                else:
                                    bp = (rows, D, t, k, round(M), n)
        print('lgN', lgN, 'g', g, 'plain', bp, 'chained', bc, flush=True)


# One-time signatures are sized for 128 bits, and for 116, which is 128 less 12 bits of grinding.
# tree OTS: subtrees with s nodes, arity a, D levels
def cnt(a, D, S=70):
    T = [1, 1] + [0] * (S - 1)
    for _ in range(D - 1):
        P = [1] + [0] * S
        for _ in range(a):
            P = [sum(P[i] * T[n - i] for i in range(n + 1)) for n in range(S + 1)]
        T = [1] + P[:S]
    return T


for a in (4, 5):
    for D in (4, 5, 6, 7, 8, 60):
        T = cnt(a, D)
        print(
            'OTS a',
            a,
            'levels',
            D,
            'nodes',
            (a**D - 1) // (a - 1) if D < 20 else 'inf',
            [next((s for s in range(71) if T[s] >= 2**b), None) for b in (128, 116)],
        )
# hypercube top layer: v chains, D steps
for b in (128, 116):
    print(
        'cube',
        b,
        min(
            (D + ceil((v - 1) / 4), v, D) for v in range(20, 300) for D in range(10, 130) if comb(v + D - 1, D) >= 2**b
        ),
    )


def P(r, a, w, l):
    return min(1, r * a**-w * (1 / a + (1 - 1 / a) * (r - 1) * a**-w) ** (l - w))


for a, h, w in ((4, 3, 5), (4, 4, 4), (4, 5, 3), (4, 2, 6), (4, 0, 8), (2, 8, 8), (2, 8, 7)):
    if h < 1:
        L = next(L for L in range(20, 400) if 12 - log2(P(q, a, w, L - 1)) >= 128)
        print('walk a,h,w,bits,L', a, 0, w, 128, L)
        continue
    for tgt in (128, 159):
        print(
            'walk a,h,w,bits,L',
            a,
            h,
            w,
            tgt,
            next(L for L in range(20, 600) if 12 + mix(lambda r: P(r, a, w, L - 1 - h), q, a**h) >= tgt),
        )
# Toy cover game with SHA-256. 'non' signs fixed messages and 'adapt' chosen ones; both should stay below the bound.
# 'pub' is a control with a constant public randomizer, which lets the adversary steer paths; it should exceed the
# bound.
h, w, L, qq = 1, 2, 12, 12


def dig(*x):
    d = int.from_bytes(hashlib.sha256(repr(x).encode()).digest(), 'big')
    return [(d >> 2 * i) & 3 for i in range(L - 1)]


def path(d):
    return [(j, tuple(d[: min(j, h)]), tuple(d[max(0, j - w) : j])) for j in range(h, L)]


def meter(op):
    tot = 0
    for i in range(4):
        m = {(i,): 1.0} if (1, (i,), (i,)) in op else {}
        for j in range(2, L):
            n = {}
            for k, v in m.items():
                for e in range(4):
                    kk = (k + (e,))[-w:]
                    if (j, (i,), kk) in op:
                        n[kk] = n.get(kk, 0) + v / 4
            m = n
        tot += sum(m.values()) / 4
    return tot


def game(seed, mode, T=16):
    op = set()
    lastR = 0
    R = lambda m: hashlib.sha256(repr((seed, m)).encode()).hexdigest() if mode != 'pub' else 0
    for i in range(qq):
        c = [(i, t) for t in range(T)]
        m = c[0] if mode == 'non' else max(c, key=lambda m: meter(op | set(path(dig(lastR, seed + 7, m)))))
        lastR = R(m)
        op |= set(path(dig(lastR, seed + 7, m)))
    return meter(op)


bd = sum(comb(qq, r) * 0.25**r * 0.75 ** (qq - r) * P(r, 4, w, L - 1 - h) for r in range(1, qq + 1))
print(
    'toy bound',
    bd,
    {m: sum(game(s, m) for s in range(n)) / n for m, n in (('non', 4000), ('adapt', 800), ('pub', 400))},
)
