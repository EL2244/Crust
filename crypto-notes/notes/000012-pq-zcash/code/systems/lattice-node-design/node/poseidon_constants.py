#!/usr/bin/env python3
"""Prints poseidon_constants.h: Poseidon of width 5 (x^5, 8 full and 56 partial rounds) over the 255-bit prime p of shared/wide-field,
the smaller prime of the Pasta cycle; p = 1 mod 128, so X^64+1 splits into the 64 slots of the node.
The round numbers equal those that Table 6 of ePrint 2019/458 (the version titled STARKAD and Poseidon) lists for x^5 and 128 bits at widths 4 and 6.
Round constants and the Cauchy matrix come from the Grain generator of 2019/458; PV, PW, PH give the partial rounds in a moving basis; TV are self-test values."""
p = 2**254 + 0x224698fc094cf91b992d30ed00000001


def grain():
    s = [int(c) for v, l in ((1, 2), (0, 4), (255, 12), (5, 12), (8, 10), (56, 10)) for c in bin(v)[2:].zfill(l)] + [1] * 30

    def step():
        s.append(s[62] ^ s[51] ^ s[38] ^ s[23] ^ s[13] ^ s[0])
        s.pop(0)
        return s[-1]
    for _ in range(160):
        step()
    while True:
        x = n = 0
        while n < 255:
            a, b = step(), step()
            if a:
                x, n = 2 * x + b, n + 1
        yield x


def mul(a, b):
    return [[sum(x * y for x, y in zip(r, c)) % p for c in zip(*b)] for r in a]


def inv(a):
    n = len(a)
    a = [r + [int(i == j) for j in range(n)] for i, r in enumerate(a)]
    for i in range(n):
        a[i] = [x * pow(a[i][i], -1, p) % p for x in a[i]]
        for j in range(n):
            if j != i:
                a[j] = [(x - a[j][i] * y) % p for x, y in zip(a[j], a[i])]
    return [r[n:] for r in a]


g, RC = grain(), []
while len(RC) < 320:
    RC += [x for x in [next(g)] if x < p]
v = [next(g) % p for _ in range(10)]
M = [[pow(v[i] + v[5 + j], -1, p) for j in range(5)] for i in range(5)]
H = [r[1:] for r in M[1:]]
row, col, PH, Hi, PV, PW = [M[0][1:]], [r[:1] for r in M[1:]], [[int(i == j) for j in range(4)] for i in range(4)], inv(H), [], []
for r in range(56):  # PV = m0 H^r, PW = H^-(r+1) m1, PH = H^56
    col = mul(Hi, col)
    PV, PW, row, PH = PV + row[0], PW + [c[0] for c in col], mul(row, H), mul(PH, H)


def perm(s):
    for r in range(64):
        s = [(x + c) % p for x, c in zip(s, RC[5 * r:])]
        s = [pow(x, 5, p) if i == 0 or r < 4 or r > 59 else x for i, x in enumerate(s)]
        s = [sum(x * y for x, y in zip(m, s)) % p for m in M]
    return s


def absorb(s, x):
    for b in range(0, len(x), 4):
        s = perm([a + c for a, c in zip(s, (x[b:b + 4] + [0] * 4)[:4] + [0])])
    return s


tag = lambda t: int.from_bytes(t, 'little')
s, a, n = perm([48] + [tag(bytes(range(16 * i + 1, 16 * i + 17))) for i in range(3)] + [0]), 0, 0
for k, q in [(64, 35), (32, 3)] + [(7, 1)] * 4 + [(6, 1)] * 11 + [(21, 3)] + [(3, 1)] * 11 + [(33, 22)]:
    s, n = absorb(s, list(range(n + 1, n + k + 1))), n + k
    for i in range(q):
        if i and i % 4 == 0:
            s = perm(s)
        a = (3 * a + s[i % 4]) % p
TV = perm([0, 1, 2, 3, 4]) + [a, absorb([0, 0, 0, 0, tag(b'pq-self-test/4')], [1, 2, 3, 4])[0]]
print('// written by poseidon_constants.py; plain integers')
for name, t in ('RC', RC), ('MX', sum(M, [])), ('PV', PV), ('PW', PW), ('PH', sum(PH, [])), ('TV', TV):
    print('static const u64 %s_[][4]={%s};' % (name, ','.join('{%s}' % ','.join('0x%xULL' % (x >> 64 * i & 2**64 - 1) for i in range(4)) for x in t)))
