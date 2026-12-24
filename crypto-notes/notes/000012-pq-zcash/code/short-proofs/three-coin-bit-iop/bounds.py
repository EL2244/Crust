# Rebuilds each three-challenge parameter set with integer domains and agreements, checks the hypotheses and evaluates
# the bounds.
# usage: python3 bounds.py search.out variants.out
import re, sys
from ast import literal_eval
from math import ceil, floor, gcd, isqrt, log2 as lg, sqrt, e as EE, lgamma, log


def Cor(n, D, A):
    if 2 * A > n + D:
        return 1
    return floor(n * (A - D) / (A * A - n * D))


def MCA(n, Dg, A, l):  # degree <Dg
    D = Dg - 1
    x = A / sqrt(n * D) - 1
    assert x > 0
    m = max(3, ceil(1 / (2 * x)))
    return 8 / 3 * l * n * n * (m + 0.5) ** 3 / D


def dep(x):
    h = floor(lg(x))
    return h + 2 * (x - 2**h) / x


def b3(n):
    return ceil(n / 64) + ceil(n / 1024) - 1  # compressions in BLAKE3 of n bytes


def row(Nc, lam, B, s, f, k2, a, m, eta, g, e, P, ln1, t1, t2, node=32, salt=64, b=20):
    c = f // s
    m2 = s * a
    tail = ceil(t1 / a)
    k0 = k2 - tail
    cc = 8192 // k0
    cpl = (m2 - 1) // cc
    m1 = cpl * cc + 1
    assert m * cpl >= Nc and gcd(e, 2**s - 1) == 1
    ext = 1024 + (tail if k0 == 512 else 0)
    n0 = max(ceil(k0 / s), min(k0, 1024) // 256 * ceil(256 / s))
    sc = ceil(ceil(k0 / 2 / s) / g)
    ps = ceil(n0 / g)
    st = m * (ps + sc) + sc * (3 * c - 2) + (ps - sc) * (2 * c - 1)
    nQ = ceil(st / (e - 1))
    ks = max(eta * a * k2, e * g * m1, e * (t1 + 1))
    assert P == (cpl * max(1, 1024 // k0) + 1) * g * e
    D = ks + P
    m2p = m2 + 2 * ceil(D / k2)
    n1 = eta * t1 * (int(min(2**ln1 * eta, 2**s - eta) // eta) // t1)
    enc1 = (n1 / eta * (m + f) + n1 * (nQ + 3 * c)) * s / 8
    n2 = t2 * (int(min((B - enc1) / (m2p * f / 8), 2**21)) // t2)
    k2p = k2 + ext
    nc = (s + 2) * t1
    F = 2.0**f
    N0 = m + f + nQ + 1
    A2 = floor(n2 * 2 ** (-(lam - b) / t2)) + 1
    assert A2 * A2 > n2 * k2 and A2 >= k2p + nc
    br = A2 * A2 > n2 * k2p
    L2 = Cor(n2, k2, A2)
    E2 = MCA(n2, k2, A2, m2p - 1)
    L2p = Cor(n2, k2p, A2) if br else 0
    E2p = MCA(n2, k2p, A2, m2p) if br else F
    x = L2 * (4 * m2p + nc) / F + E2 / F * E2p / F + L2p * m2p / F
    r = 2.0 ** (b - lam) - x
    assert r > 0
    A1 = floor(n1 * (r / L2) ** (1 / t1)) + 1
    assert A1 * A1 > n1 * (D + 2 * e) and A1 >= D + P + e
    L1 = Cor(n1, D + 2 * e, A1)
    E1 = MCA(n1, D + e, A1, N0 + 1)
    e1 = (
        L1
        * (
            3 * (m + c) / (F * (1 - 2 ** (1 - f / 2)))
            + (D / e + e + 2) / (F - 2**s)
            + (ps + 1) / (F - 1)
            + 60 * Nc / F / F
        )
        + E1 / F / F
    )
    e2 = L2 * ((A1 - 1) / n1) ** t1 + x
    e3 = ((A2 - 1) / n2) ** t2
    b1 = max(0, ceil(lam + lg(e1)))
    ns = min(eta, 2)
    cB, cS, c2, v2, v3 = (
        ceil(x / 8) for x in (s * (m + f), s * (nQ + 3 * c), m2p * f, (4 * (m2p - 1) + 1 + e) * f, (k2 + k2p) * f)
    )
    flat = t1 * (cB + cS + ns * salt) + t2 * c2 + v2 + v3 + 32 + 9
    pn = t1 * dep(n1 / t1) + t2 * dep(n2 / t2)
    by = flat + pn * node
    calls = (
        t1 * (b3(salt + cB) + b3(salt + cS) + b3(2 * node) if eta > 1 else b3(salt + cB + cS))
        + t2 * b3(c2)
        + pn * b3(2 * node)
        + b3(node * t1)
        + b3(node * t2)
        + b3(32 + node)
        + b3(2 * node + v2)
        + b3(node + v3)
        + 3
    )
    return dict(
        KB=by / 1e3,
        calls=calls,
        n1=n1,
        n2=n2,
        A1=A1,
        A2=A2,
        L=(L1, L2, L2p),
        E=(round(lg(E1), 1), round(lg(E2), 1), round(lg(E2p), 1)),
        eps=(e1, e2, e3),
        b=(b1, b, b),
        l=(n1 + (n1 // eta if eta > 1 else 0) + 1, n2 + 1, 1),
        ks=ks,
        D=D,
        nQ=nQ,
        m1=m1,
        ps=ps,
        m2p=m2p,
        MB=(enc1 + n2 * m2p * f / 8) / 1e6,
        iop=(flat - t1 * ns * salt - 41) / 1e3,
    )


def Wk(sg, k):
    return sg / 2 - 1 if k == 2 else lg(k / EE) + sg * (1 - 1 / k) - 1 - 1 / k


def solve(fn):
    lo, hi = 0, 300
    for _ in range(60):
        x = (lo + hi) / 2
        if fn(x) > 0.5:
            hi = x
        else:
            lo = x
    return lo


def leafbits(R, dg, sw=256, b1=None):
    b = list(R['b'])
    b[0] = max(b[0], b1 or 0)
    eps = sum(x * 2.0**-y for x, y in zip(R['eps'], b))
    o = []
    for K in (1, 2, 3, 4, 5, 6, 8, 12, 16, 32):
        iW = 2.0 ** -(sw / 2 - 1) + 2.0 ** -min(Wk(8 * dg, K + 1), sw / 2 - 1)
        c = (4 * K * R['l'][0] + 17) * 2.0 ** -b[0] + 8 * 16 * K * (R['l'][1] * 2.0 ** -b[1] + 2.0 ** -b[2])
        o.append((round(solve(lambda x: 4 * K * 2**x * eps + c * 4**x * iW), 1), K))
    return max(o)


def idealbits(R, dg, sw=256, b1=None):
    b = list(R['b'])
    b[0] = max(b[0], b1 or 0)
    eps = sum(x * 2.0**-y for x, y in zip(R['eps'], b))
    o = []
    for K in (1, 2, 3, 4, 6, 8):
        o.append(
            (
                round(
                    solve(
                        lambda x: K * 2**x * eps
                        + 4**x * (2.0 ** (-8 * dg - min(b)) + 2.0 ** (-sw - 1))
                        + 2 ** min(9, (K + 1) * x - 8 * dg * K - lgamma(K + 2) / log(2))
                    ),
                    1,
                ),
                K,
            )
        )
    return max(o)


def decoders(R, m, e, t1):
    """The faster decoder's lg eps2 and part (c) with it, at 32-byte digests; then a multiplicity that is enough at
    the stated A1, and lg of the operations of plain elimination over all lane rows."""
    n1, A1, D = R['n1'], R['A1'], R['D']
    As = isqrt(2 * n1 * (D + 2 * e)) + 1
    e2 = R['eps'][1] + R['L'][1] * (((As - 1) / n1) ** t1 - ((A1 - 1) / n1) ** t1)
    mu = 1
    while mu * A1 * A1 <= n1 * (D - 1) * (mu + 1):
        mu += 1
    raised = dict(R, eps=(R['eps'][0], e2, R['eps'][2]))
    return round(lg(e2), 1), idealbits(raised, 32), mu, round(lg(m * (n1 * mu * (mu + 1) // 2) ** 3), 1)


if __name__ == '__main__':
    for L in (x for fn in sys.argv[1:] for x in open(fn)):
        if L.startswith("('"):
            continue
        j = literal_eval(L[: L.index(' KB ')])
        G = lambda k: float(re.search(k + r' ?([\d.]+)', L).group(1))
        t = re.search(r' t (\d+),(\d+)', L)
        a = dict(
            s=int(G(' s')),
            f=int(G(' f')),
            k2=int(G('k2')),
            a=int(G(' a')),
            m=int(G(' m ')),
            eta=int(G('eQ')),
            g=int(G(' g')),
            e=int(G(r'\d e')),
            P=int(G(' P')),
            ln1=G(r'n 2\^'),
            t1=int(t[1]),
            t2=int(t[2]),
        )
        nd, sl = (j[4], j[5]) if len(j) > 4 else (32, 64)
        try:
            R = row(j[0], j[1], j[2], node=nd, salt=sl, **a)
        except AssertionError:
            print(j, 'check not passed')
            continue
        print(
            j[:2],
            int(j[2] / 1e6),
            nd,
            'KB %.2f iop %.1f calls %d MB %d' % (R['KB'], R['iop'], R['calls'], R['MB']),
            a,
            {k: R[k] for k in ('n1', 'n2', 'A1', 'A2', 'L', 'E', 'b', 'ks', 'D', 'nQ', 'm1', 'ps', 'm2p')},
            'lg eps',
            [round(lg(x), 2) for x in R['eps']],
        )
        if nd == 32:
            print(
                '   rewind 21/24/32:',
                [leafbits(R, d) for d in (21, 24, 32)],
                'b1=20',
                [leafbits(R, d, b1=20) for d in (21, 24, 32)],
                'ideal',
                [idealbits(R, d) for d in (21, 24, 32)],
                'b1=20',
                [idealbits(R, d, b1=20) for d in (21, 24, 32)],
                'sw384 dg24,32',
                [leafbits(R, d, 384, 20) for d in (24, 32)],
            )
        if nd == 32 and j[2] == 512e6 and j[1] in (100, 128):
            print(
                '   faster decoder: lg eps2 %.1f, ideal %s; stated A1: multiplicity %d, lg operations %.1f'
                % decoders(R, a['m'], a['e'], a['t1'])
            )
        if j[1] == 256:
            print('   sw384 dg48: rewind', leafbits(R, 48, 384), 'ideal', idealbits(R, 48, 384))
