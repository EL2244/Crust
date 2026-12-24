# Bits of the three lower modes (K the two wallet proofs, B batch, C history proof), classical sums, gate counts of the
# tables, classical slowdowns.
# 'ungraded': round errors of 132 bits, and 140 for the history proof. 'graded': 132, 136, 136, and 152 or 160 for the
# history proof.
# M (label 'modes') holds the constants of Proposition 1, with the densities rounded up. RK (label 'coarse') holds, for
# comparison, the larger constants that the short tower's sketch gives for the same modes.
from math import sqrt, log2, ceil, factorial

p = 2.0**-256
E = lambda x: 2.0**x


def root(f, lo, hi):
    for _ in range(100):
        m = (lo + hi) / 2
        if f(E(m)) < 1:
            lo = m
        else:
            hi = m
    return lo


d0 = lambda nu, q, c: sqrt(32 * nu) * min(q + c, q + sqrt((q + 1) * c))


def parts(q, c, n, e, k, m, nu, nc, d):
    Q = q + c
    eta = k * Q * p
    v = m * n * p
    r = sqrt((q + 1) * c)
    a = d0(nu, q, c)
    u = 2 * d0(nc, q, c)
    d1 = (4 * q + 4.3 * r) * sqrt(eta)
    d2 = (4 * q + 2.9 * r) * sqrt(v)
    return (
        a,
        u,
        d1,
        d2,
        a + d1 + (1 + 2 * (a + d1 + sqrt(eta)) + 4 * d2 + 4 * sqrt(v)) * (2 * q + sqrt(c)) * sqrt(e * (1 + d)),
    )


M = dict(K=(2, 1, E(-264), E(-1000), E(-20)), B=(2, E(21.5), E(-248), E(-254), E(-20)), C=(1, 1, E(-206), E(-213), 0))
# K has two shapes: twice eps
RK = dict(
    K=(2, 1, E(-264), E(-266), 1 + E(-17)), B=(3, E(27), E(-248), E(-250), E(-18)), C=(1, 1, E(-204), E(-206), E(-18))
)
KA = dict(K=1, B=0.75, C=0.5)
print(
    'mode eps: classical modes/coarse; deferred c=70 modes/coarse; c=80; online n=40 c=70; bound 2^-20 classical, quantum'
)
for o, es in (('K', (132, 136, 138, 140)), ('B', (132, 136, 140)), ('C', (140, 152, 156, 160))):
    for e in es:
        f = lambda T, c, n, b=1: root(
            lambda q: (lambda t: (t[0] + t[1] + 2 * t[3] + t[4]) ** 2 / b)(parts(q, E(c), n, E(-e), *T[o])), 1, 90
        )
        print(
            o,
            e,
            '%.3f %.3f; %.3f %.3f; %.3f; %.3f; %.3f %.3f'
            % (
                root(lambda c: c * (E(-e) * (1 + M[o][4]) + M[o][2] + p) + c * c * p / 2, 1, 140),
                root(lambda c: c * E(-e) * (1 + RK[o][4]) + KA[o] * c * c * p, 1, 140),
                f(M, 70, 0),
                f(RK, 70, 0),
                f(M, 80, 0),
                f(M, 70, E(40)),
                root(lambda c: (c * E(-e) + c * c * p / 2) * E(20), 1, 140),
                f(M, 70, 0, E(-20)),
            ),
        )
for q, c in ((66, 70), (70, 70), (76, 70), (79, 72)):
    print(
        'q,c',
        q,
        c,
        {o: ['%.1f' % log2(x) if x else '-' for x in parts(E(q), E(c), E(40), 0, *M[o])[:4]] for o in M},
        '(d0, du, d1, d2)',
    )
print(
    'gamma at q, c, n = 76, 70, 40',
    {
        o: '%.5f'
        % (
            lambda t: 1
            + 2 * (t[0] + t[2] + 2 * t[3] + sqrt(M[o][0] * (E(76) + E(70)) * p) + 2 * sqrt(M[o][1] * E(40) * p))
        )(parts(E(76), E(70), E(40), 0, *M[o]))
        for o in M
    },
)
S = lambda es, k, b=1: '%.3f' % root(lambda c: (c * sum(E(-e) for e in es) + k * c * c * p) / b, 1, 140)
print(
    'classical sums, ungraded (depth 1,2,3): modes',
    [S([132] * d + [140], 0.5 * d + 1.5) for d in (1, 2, 3)],
    'coarse',
    [S([132] * (d + 1) + [140], k) for d, k in ((1, 2.5), (2, 3), (3, 3.75))],
)
print('no history', [S([132] * d, 0.5 * d + 0.5) for d in (1, 2, 3)])
for h in (140, 152, 160):
    print(
        'graded, history',
        h,
        [S(x + [136, h], k) for x, k in (([], 2), ([132], 2.5), ([132, 136], 3))],
        'at 1/2, 2^-20',
        S([132, 136, 136, h], 3, 0.5),
        S([132, 136, 136, h], 3, E(-20)),
        'collision terms 11/3',
        S([132, 136, 136, h], 2 + 5 / 3),
        'second history shape k=2',
        S([132, 136, 136, h], 3.5),
    )


# tables
def sh(l, mu, l0, th, t1, A, K):
    w = A * (mu + t1) + K
    return 2 * (
        ceil((l - l0) / 64) * (128 + 3 * l0)
        + ceil(l0 / 64) * (128 + 3 * w)
        + A * (5 * mu + 2 * t1 + 3 * th)
        + 3 * l0
        + 2 * w
        + 2 * mu
        + 2 * th
    )


def mem(l, mu, l0, th, t1, A, K, B, W):
    return (
        (ceil((l - l0) / 64) * l0 + ceil(l0 / 64) * (A * (mu + t1) + K)) * E(64)
        + A * (mu + th) * E(mu + t1)
        + B * W * E(mu + th)
    )


def cost(l, lp, par, idx=()):
    mu, l0, th, t1, A, K, B = par
    W = l + lp + K + 2
    s = sh(l, *par[:6]) + B * (4 * W + 16 * K + 20) + 2 ** (th + 2) + 3 * W + 2 * (mu + th + l) + 16 * K + 17 * lp + 64
    m = mem(l, *par, W)
    for l1, l2 in idx:
        W1 = l2 + K + 1
        s += 2 * (sh(l1, *par[:6]) + B * (3 * W1 + 14 * K + 20) + 2 * (mu + th + W1 + l1 + lp) + 4 * K)
        m += mem(l1, *par, W1)
    return s, 2 * (E(mu - l0) + E(-t1 * A)) + E(-th * B) / factorial(B) + E(-th - K), m


def best(l, lp, idx, mu, r):
    b = None
    for th in range(6, 18):
        for B in range(6, 22):
            if E(-th * B) / factorial(B) > E(-r):
                continue
            for t1 in range(10, 24):
                for A in (ceil((r + 1) / t1), ceil((r + 1) / t1) + 1):
                    for x in range(2, 7):
                        for y in range(1, 5):
                            par = (mu, mu + r + x, th, t1, A, r + y - th, B)
                            s, rho, m = cost(l, lp, par, idx)
                            if rho <= E(-r) and m <= E(mu + 30) and (b is None or s < b[0]):
                                b = (s, par)
            break
    return b


TB = dict(
    Kh=(1336, 1344, ()),
    Kc=(1336, 1600, ((1600, 1336),)),
    Bh=(774, 512, ()),
    Bc=(774, 512, ((1024, 262),)),
    Ch=(816, 512, ()),
    Cc=(816, 512, ((1024, 304),)),
)
print(
    'history table at its own widths: %.3f (batch widths %.3f); mu 72 %.3f'
    % (
        log2(cost(816, 512, (69, 244, 12, 18, 10, 161, 12), ((1024, 304),))[0]),
        log2(cost(774, 512, (69, 244, 12, 18, 10, 161, 12), ((1024, 262),))[0]),
        log2(cost(816, 512, (72, 247, 12, 18, 10, 161, 12), ((1024, 304),))[0]),
    )
)
for mu, r in ((67, 146), (68, 152), (70, 156), (72, 160), (73, 170), (76, 170), (77, 180), (79, 180)):
    print(
        'mu',
        mu,
        'rho',
        r,
        '6Q sqrt rho %.1f' % (log2(6) + mu - r / 2),
        {k: ('%.3f' % log2(b[0]), b[1][1:]) for k, v in TB.items() for b in [best(*v, mu, r)]},
    )
print(
    'online (one more index)',
    {
        k: '%.3f' % log2(best(v[0], v[1], v[2] + ((384 if k[0] == 'B' else 320, v[0]),), 70, 156)[0])
        for k, v in TB.items()
    },
)
m, l = E(40), 11
for q, c in ((64, 80), (70, 70), (76, 70)):
    print(
        'delta_h leaf',
        q,
        c,
        '%.2f'
        % log2(
            2 * (l + 4) * m * sqrt(E(q) * p)
            + 4.1 * E(q) * sqrt(m * p)
            + sqrt((l + 13) * m * E(c) * p)
            + sqrt(32 * E(-264)) * (E(q) + E(c))
        ),
    )
# PL holds the constants of the pooled layouts for Theorem 2: k = 4 for K, m = 2^25 for B, k = 2 and 2^5 times the
# densities for C.
PL = dict(K=(4, 1, E(-264), E(-1000), E(-20)), B=(2, E(25), E(-248), E(-254), E(-20)), C=(2, 1, E(-201), E(-208), 0))
for o, es in (('K', (132, 136, 140)), ('B', (132, 136, 140)), ('C', (140, 152, 160))):
    print(
        'pooled layouts',
        o,
        'deferred, c = 2^80, modes/pooled:',
        {
            e: [
                '%.3f' % root(lambda q: (lambda t: t[0] + t[1] + t[4])(parts(q, E(80), 0, E(-e), *T[o])), 1, 90)
                for T in (M, PL)
            ]
            for e in es
        },
    )
print(
    'pooled gamma at q, c, n = 76, 70, 40',
    {
        o: '%.5f'
        % (
            lambda t: 1
            + 2 * (t[0] + t[2] + 2 * t[3] + sqrt(PL[o][0] * (E(76) + E(70)) * p) + 2 * sqrt(PL[o][1] * E(40) * p))
        )(parts(E(76), E(70), E(40), 0, *PL[o]))
        for o in PL
    },
    {o: ['%.1f' % log2(x) for x in parts(E(76), E(70), E(40), 0, *PL[o])[:4]] for o in PL},
    '(d0, du, d1, d2)',
)
print(
    'online batch, class = w0:',
    {k: '%.3f' % log2(best(v[0], v[1], v[2] + ((518, v[0]),), 70, 156)[0]) for k, v in TB.items() if k[0] == 'B'},
)
# classical slowdown by level
print(
    'kappa0 at g = e = g0',
    ['%.4f' % (1.001 + (2363 + 4 * (l - 148)) / E(g)) for g, l in ((17.65, 2048), (15.85, 1024), (17.22, 1600))],
    'lg s0',
    [
        '%.2f %.3f' % (log2(s), s / E(g))
        for l, lp, g in ((774, 512, 15.85), (816, 512, 15.85), (1336, 1600, 17.22), (1024, 1024, 17.65))
        for s in [ceil((l - 148) / 64) * 572 + 4 * l + 3 * lp + 5300]
    ],
    'bits',
    log2(3 * 129 * E(148) + E(128) * 3400),
    'tables',
    log2(24 * 148 * E(64) * 1.5),
)


def by_level(L, f2):
    def f(c):
        s = 0
        for g, x, l1, l, lp in L:
            y = c * E(15.85 - g)
            s += 0.5 * y * y * p + E(-x) * y + y * E(-141)
            c *= f2(
                0.001 + (2363 + 4 * (l1 - 148)) / E(g),
                0.001 + (ceil((l - 148) / 64) * 572 + 4 * l + 3 * lp + 5300) / E(g),
            )
        return s + sum(0.5 * (c * E(15.85 - g)) ** 2 * p for g in (15.85, 16.22))

    return '%.3f' % root(f, 1, 140)


for nm, e, h in (('ungraded', 132, 140), ('graded', 136, 152)):
    print(
        'depth 3',
        nm,
        {
            k: by_level(
                [
                    (17.65, 132, 2048, 1024, 1024),
                    (15.85, e, 1024, 774, 512),
                    (17.22, e, 1600, 1336, 1600),
                    (15.85, h, 1024, 816, 512),
                ],
                f,
            )
            for k, f in dict(
                g0=lambda a, b: 1 + a,
                half=lambda a, b: max(1 + 2 * a, 2 * b),
                quarter=lambda a, b: max(1 + 4 * a, 4 * b),
            ).items()
        },
    )


# prices by hash: g = gb g0 (both BLAKEs), gk g0 (Keccak); e likewise; unit = one BLAKE3 call at gb
# Each label lists depths 1, 2, 3. first, half, quarter: e = g at the first price, g0/2, g0/4.
# first_e84: first price, with e = 0.84 g0 (BLAKEs) and g0 (Keccak). first_e1: first price, with e = g0.
def by_hash(e, h, gb, gk, eb, ek, d=3):
    L = [(17.65, 132, 2048, gb, eb), (15.85, e, 1024, gb, eb), (17.22, e, 1600, gk, ek), (15.85, h, 1024, gb, eb)]
    L = L[2:] if d == 1 else L[:1] + L[2:] if d == 2 else L

    def f(c):
        s = 0
        for g, x, l1, a, b in L:
            y = c * E(15.85 - g) * gb / a
            s += 0.5 * y * y * p + E(-x) * y + y * E(-141)
            c *= (max(0.28, b + (2363 + 4 * (l1 - 148)) / E(g)) + 0.001) / a
        return s + 0.5 * c * c * p * (1 + (E(15.85 - 16.22) * gb / gk) ** 2)

    return '%.3f' % root(f, 1, 140)


for nm, e, h in (('ungraded', 132, 140), ('graded', 136, 160)):
    print(
        'by hash',
        nm,
        {
            k: [by_hash(e, h, *v, d) for d in (1, 2, 3)]
            for k, v in dict(
                first=(0.75, 0.9, 0.75, 0.9),
                half=(0.5,) * 4,
                quarter=(0.25,) * 4,
                first_e84=(0.75, 0.9, 0.84, 1),
                first_e1=(0.75, 0.9, 1, 1),
            ).items()
        },
    )
for nm, e, h in (('ungraded', 132, 140), ('graded', 136, 160)):
    print('e = in-place circuits (0.84, 1.37) g0, first price', nm, by_hash(e, h, 0.75, 0.9, 0.84, 1.37))
print(
    'kappa0 at the first price, e = g',
    [
        '%.4f' % (1 + (0.001 + (2363 + 4 * (l - 148)) / E(g)) / a)
        for g, l, a in ((17.65, 2048, 0.75), (15.85, 1024, 0.75), (17.22, 1600, 0.9))
    ],
)
# theft, classical sums: levels above the leaf, leaf, one BLAKE3 collision term, the signer's linear term; 'with
# history' adds the history level and TurboSHAKE term; + a SHA-256 term
for nm, e, h, sg in (
    ('ungraded, signer 126.99', 132, 140, 126.99),
    ('graded, signer 126.99', 136, 160, 126.99),
    ('graded, signer 151.99', 136, 160, 151.99),
):
    print(
        'theft',
        nm,
        'without history',
        [S(x + [e, sg], k) for x, k in (([], 1), ([132], 1.5), ([132, e], 2))],
        'with history',
        [S(x + [e, h, sg], k) for x, k in (([], 2), ([132], 2.5), ([132, e], 3))],
        '+ SHA-256',
        S([132, e, e, h, sg], 3.5),
    )
print(
    "theft, coarse constants: without history",
    [S([132] * (d + 1) + [126.99], k) for d, k in ((1, 1.5), (2, 2), (3, 2.75))],
    'with history',
    S([132] * 4 + [140, 126.99], 3.75),
    S([132] * 4 + [140, 126.99], 4.25),
    'supply + SHA-256',
    S([132] * 3 + [140], 3.5),
    S([132, 136, 136, 160], 3.5),
)
for nm, e, h in (('ungraded', 132, 140), ('graded', 136, 160)):
    print(
        'e = (0.84, 1.37) g0 at g0/2, g0/4',
        nm,
        by_hash(e, h, 0.5, 0.5, 0.84, 1.37),
        by_hash(e, h, 0.25, 0.25, 0.84, 1.37),
    )
