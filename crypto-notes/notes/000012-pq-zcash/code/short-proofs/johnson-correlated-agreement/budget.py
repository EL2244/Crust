#!/usr/bin/env python3
# Exact round-by-round error budget of the proof shapes in shapes.txt over a field of 2^192 elements.
# Shapes aim at 128 bits; two aim at 128 + 20, room for the sum of errors over the proofs of a tree.
from fractions import Fraction as Fr
from math import isqrt, log2

q = 2**192


def lg(x):  # -log2 of a Fraction
    x = Fr(x)
    s = x.numerator.bit_length() - x.denominator.bit_length()
    return -(s + log2(float(x / Fr(2) ** s)))


def cert(n, D, A):
    "least E over a coarse scan of integer certificates (m,B,H) with c=mA; returns (E,m,B,H) or None"
    best = None
    # need sum_j (c-Dj) > n m(m+1)/2 for some B; m from the least feasible upward
    f = lambda m: (lambda c, B: (B + 1) * c - D * B * (B + 1) // 2 - n * m * (m + 1) // 2)(m * A, (m * A - 1) // D)
    hi = 1
    while f(hi) <= 0:
        hi *= 2
        if hi > 1 << 26:
            return None
    lo = hi // 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    for fr in range(100, 260, 4):
        m = max(hi, hi * fr // 100)
        c = m * A
        B0 = (c - 1) // D
        for B in {B0, max(1, B0 - isqrt(B0) // 4)}:
            s0 = (B + 1) * c - D * B * (B + 1) // 2
            s1 = c * B * (B + 1) // 2 - D * B * (B + 1) * (2 * B + 1) // 6
            e0 = n * m * (m + 1) // 2
            e1 = n * (m - 1) * m * (m + 1) // 6
            if s0 <= e0:
                continue
            H = max(B, m - 1, (s1 - e1) // (s0 - e0))
            assert (H + 1) * s0 - s1 > (H + 1) * e0 - e1
            E = (2 * B - 1) * H + (n - D) * (B + H * (1 + 4 * D * B)) // (A - D) + (n - D - 1) * B
            if not best or E < best[0]:
                best = (E, m, B, H)
    return best


def closed(n, D, M):
    "closed-form parameter choice after 2026/2056, evaluated exactly"
    ce = lambda a, b: -(-a // b)
    csq = lambda a, b: (lambda r: r if r * r * b >= a else r + 1)(isqrt(a // b))  # ceil sqrt(a/b)
    A = csq(n * D * (2 * M + 1) ** 2, 4 * M * M)
    c = csq(n * D * (2 * M + 1) ** 2, 4)
    B = csq(n * (2 * M + 1) ** 2, 4 * D) - 1
    H = ce((2 * M + 1) ** 2 * n, 12 * D) - 1
    nv = sum((c - D * j) * (H + 1 - j) for j in range(B + 1))
    ne = n * sum((M - b) * (H + 1 - b) for b in range(M))
    E = (2 * B - 1) * H + Fr(n - D, A - D) * (B + H * (1 + 4 * D * B)) + (n - D - 1) * B
    return A, nv > ne and c <= M * A and H >= B, E, Fr(n * n * (2 * M + 1) ** 3, 3 * D)


def parse(s):
    a = list(map(int, s.split(',')))
    return a[:7], [a[i : i + 4] for i in range(7, len(a), 4)]


def table(s, Ms, own):
    (nb, R, ln, zk, ns, bn, nfin), lv = parse(s)
    m = []
    c = nb + 8
    for k, d, t, g in lv:
        c -= k
        m.append(c)
    P = []
    for l, (k, d, t, g) in enumerate(lv):
        n = t << d
        D = (nfin << (m[l] - m[-1])) - 1
        A, ok, E, cf = closed(n, D, Ms[l])
        assert ok and E < cf and A <= n
        ce = cert(n, D, A) if own else None
        P.append((n, D, A, n * (A - D) // (A * A - n * D), ce[0] if own else cf, ce))
    L0 = P[0][3]
    r = [
        ('rho', L0 * ((ln + 2) * 2 ** (nb + 2) - 1)),
        ('z', 126 * L0),
        ('sc', 2 * L0),
        ('alpha', (3 * ln + 5) * L0),
        ('sigma', L0 * 2**31),
    ]
    r = [(a, Fr(b, q)) for a, b in r]
    for l, (k, d, t, g) in enumerate(lv):
        n, D, A, L, E, _ = P[l]
        r.append((f'fold{l}', Fr(E, q - 1) + Fr(2 * L, q)))
        if l:
            r.append((f'zeta{l}', Fr(L * (L - 1) // 2 * P[l - 1][1], q)))
        r.append((f'query{l}', (Fr(A - 1, n) ** t + Fr((t + 1) * (P[l + 1][3] if l + 1 < len(lv) else 1), q)) / 2**g))
    return r, P


if __name__ == '__main__':
    shapes = sorted(set(open('shapes.txt').read().split()))
    for s in shapes:
        lv = parse(s)[1]
        for own in (0, 1):
            Ms = [64] * len(lv)
            for l in range(len(lv)):

                def sc(M):
                    r, _ = table(s, Ms[:l] + [M] + Ms[l + 1 :], own)
                    return min(lg(e) for a, e in r if a[-1] == str(l) or (l == 0 and a == 'sigma'))

                Ms[l] = max((8, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048, 4096), key=sc)
            r, P = table(s, Ms, own)
            tot = min(lg(e) for a, e in r)
            print(
                s,
                'certificate' if own else 'closed-form',
                'M',
                Ms,
                'min %.2f' % tot,
                ' '.join('%s %.1f' % (a, lg(e)) for a, e in r),
                [(p[0], p[1], p[2], p[5]) for p in P] if own else '',
                flush=True,
            )
