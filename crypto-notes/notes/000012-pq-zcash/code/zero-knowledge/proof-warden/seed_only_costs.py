# seed-only maker, one-compression statement: costs and multi-signature bounds
from math import comb

from costs import *

SC = 512  # commitment digest bits; salt bits LC=SC+ell-sg


# g: AND gates in use. Products follow the algorithms of warden.c: zerocheck, Theta, sums over the wires, two encodings,
# and 14 kappa for small tables
def cost(P, nu, ln, j, g):
    lam, kap, sg, ell, a, a1 = P
    LC = SC + ell - sg
    E = kap // 8
    dg = sg // 8
    blk = 64 if sg == 256 else 128
    k = ceil(2**nu / kap) + 2 * nu + 4 + a + a1
    n = 2**ln
    N = n >> j
    t = next(
        (
            t
            for t in range(10, 3000)
            if k + t * 2**j + 2 <= n / 2 and -t * log2(1.05 * ((k + t * 2**j + 2) / n) ** 0.5) >= lam
        ),
        None,
    )
    if not t:
        return None
    b = t * 2**j + 2
    K = k + b
    el = 2 * nu + 5 + a1
    hdr = (sg + ell - 64) // 8 + 2 * dg
    fix = hdr + el * E + 2 * dg + 4 + K * E + t * (2 * E + j * dg + ell // 8)
    hq = ceil((K + el) * E / blk)
    gB = (K + b + 2 * nu + 4 + a1) * E
    sB = N * ell // 8 + (2 * sg + ell - 64) // 8
    comB = (2 * SC + LC - 64) // 8 + 3 * SC // 8
    opB = LC // 8
    hg, hs, prg = ceil(gB / blk), ceil(sB / blk), ceil(gB / dg)
    hc = ceil((SC + LC) / 8 / blk)
    enc = n * ceil(log2(K))
    zc = 4 * g
    th = 3 * g
    dot = 2 * kap * ceil((g + 256) / kap)
    alg = zc + th + dot + 14 * kap
    return dict(
        nu=nu,
        ln=ln,
        j=j,
        t=t,
        K=K,
        KB=round((fix + auth(N, t) * dg) / 1e3, 1),
        KBfull=round((fix + t * (ln - j) * dg) / 1e3, 1),
        warden=round(3 * N + 2 * t * (2 ** (j + 1) - 1) + nodes(N, t) + hq + hg + hs + 1 + 3 * hc),
        devH=4 * n + 2 * N + prg + hg + hs + hq + 1 + 3 * hc,
        devH0=10 * n + 3 * N + 4 * prg + 3 * hg + 2 * hs + hq + 1 + 6 * hc,
        down=round((dg + 2 * E + N * dg + (el + K) * E + t * 2**j * 2 * E + auth(N, t) * dg) / 1e6, 3),
        up=round((gB + sB + 2 * dg + comB + 3 * opB) / 1e6, 3),
        up0=round((3 * gB + 2 * sB + 2 * dg + 4 * comB + 6 * opB) / 1e6, 3),
        zc=zc,
        theta=th,
        dot=dot,
        enc2=2 * enc,
        prod=alg + 2 * enc,
        prod0=2 * alg + 5 * enc,
        sq=2 * kap * kap,
        sq0=4 * kap * kap,
        ver=round(t * (3 + j) + nodes(N, t) + hq),
        verfull=t * (3 + ln) + hq,
        MB=dict(
            zerocheck=round(1.5 * g * E / 1e6, 2), table=round(2 * n * E / 1e6, 2), tree0=round(2 * N * dg / 1e6, 2)
        ),
        comB=comB + 3 * opB,
        saltB=N * ell // 8,
    )


# signer sets; at P2 the cap error is the largest term summed over all signatures, so the salt is longer than for seven
# messages
P1 = (128, 256, 256, 576, 8, 8)
P2 = (256, 384, 384, 832, 8, 9)


def level(f):
    lo, hi = 0, 300
    for _ in range(60):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if f(2.0**m) < 1 else (lo, m)
    return lo


# P1 with BLAKE3 and P2 with SHA-256 as the one-way function, and 256 gates for the output
for nm, P, nu, ln, j, g in (('P1', P1, 14, 11, 0, 10416 + 256), ('P2', P2, 15, 12, 0, 22696 + 256)):
    lam, kap, sg, ell, a, a1 = P
    LC = SC + ell - sg
    r = cost(P, nu, ln, j, g)
    t, K, n = r['t'], r['K'], 2**ln
    N = n >> j
    rho = K / n
    th = 1.05 * rho**0.5
    L = th / (th * th - rho)
    F = 2.0**kap
    tt = th**t
    mca = 10.5**7 * n * n / 3 / rho**1.5 / F
    ch = max(L * nu / F, mca + L / F)
    rbr = max(ch, tt)
    Q0 = t * (2 ** (j + 1) + ln + 2) + nu + a + 5
    cap = (N * 2.0 ** (sg - ell) / 2) ** 0.5
    com = (3 * 2.0 ** (SC - LC) / 2) ** 0.5
    print(nm, r)
    print(
        '  rho',
        rho,
        'L',
        L,
        'theta^t',
        log2(tt),
        'cap',
        log2(cap),
        'com',
        log2(com),
        'Q0',
        Q0,
        'mca+ood',
        log2(mca + L * L * K / F),
        'chal',
        log2(ch),
    )
    for lA in (20, 30, 64, 100):
        A = 2.0**lA
        hon = (
            lambda Q: (Q + Q0) * rbr
            + A * (nu + a + 3) * ch
            + (Q + Q0 + 2 * n * A) ** 2 / 2.0 ** (sg + 1)
            + (Q + Q0) / 2.0**256
            + (Q + Q0) ** 2 / 2.0 ** (SC + 1)
            + A * (Q + Q0 + 2 * n * A) / F
        )
        eA = (
            lambda Q: A * (cap + tt)
            + (Q + A * Q0) * (mca + L * L * K / F)
            + (Q + A * Q0) ** 2 / 2.0 ** (sg + 1)
            + 2 * A * (Q + A) / 2.0 ** (2 * sg)
        )
        sub = (
            lambda Q, D, ow, pats=lambda D: (A + 1) ** D: eA(Q + 4 * A * Q0)
            + A * (com + cap)
            + (Q + Q0) * rbr
            + (Q + Q0) ** 2 / 2.0 ** (sg + 1)
            + pats(D) * (Q / 2.0**ow + Q / 2.0**256 + Q / 2.0**sg + A * (Q + Q0 + N * A) / 2.0**ell)
        )
        print(
            '  A=2^%d honest: level %.2f (with Adv=Q/2^256 %.2f), at Q=0 2^%.1f; subverted, Adv=Q/2^256, drops 1..7:'
            % (lA, level(hon), level(lambda Q: hon(Q) + Q / 2.0**256), log2(hon(0))),
            [round(level(lambda Q: sub(Q, D, 256)), 1) for D in range(1, 8)],
            'at Q=0 2^%.1f; Adv=Q/2^128, one drop %.1f; marking 2^%.1f'
            % (log2(sub(0, 1, 256)), level(lambda Q: sub(Q, 1, 128)), log2(A * (cap + com + tt))),
        )
        # the exact number of patterns, the seed bits they can spell, and the Grover steps for the rest of the seed
        # (any seed that gives the 256-bit public key will do, so the search never exceeds 2^128)
        exact = lambda D: float(sum(comb(2**lA, i) for i in range(D + 1)))
        bits = [sum(comb(2**lA, i) for i in range(D + 1)).bit_length() - 1 for D in range(1, 8)]
        print(
            '    exact pattern count, drops 1..7: level',
            [round(level(lambda Q: sub(Q, D, 256, exact)), 1) for D in range(1, 8)],
            'bits spelled',
            bits,
            'log2 Grover steps, 256-bit seed',
            [max(256 - s, 0) / 2 for s in bits],
            '320-bit seed',
            [min(max(320 - s, 0), 256) / 2 for s in bits],
        )
        # Proposition 15(c) with one drop, taking the errors of the signer set
        ins = (
            lambda Q, ow: 2 * A * cap
            + (Q + Q0) * rbr
            + (Q + Q0) ** 2 / 2.0 ** (sg + 1)
            + (A + 1) * (Q / 2.0**ow + Q / 2.0**sg)
        )
        print(
            '    signature inside the host proof, one drop: level %.1f with Adv=Q/2^128, %.1f with Adv=Q/2^256'
            % (level(lambda Q: ins(Q, 128)), level(lambda Q: ins(Q, 256)))
        )
    # 2^16 further queries of the device in each session, which enter only eps_A
    for lA in (20, 30, 64):
        A = 2.0**lA
        x = lambda Q, D: sub(Q, D, 256) - eA(Q + 4 * A * Q0) + eA(Q + 4 * A * Q0 + A * 2**16)
        print(
            '  A=2^%d with 2^16 queries a session: drops 1..7' % lA,
            [round(level(lambda Q: x(Q, D)), 1) for D in range(1, 8)],
            'at Q=0 2^%.1f' % log2(x(0, 1)),
        )
H = lambda p: -p * log2(p) - (1 - p) * log2(1 - p)
print('bits a session at 1%% aborts: pattern %.4f, each abort unlikely %.4f' % (H(0.01), -log2(0.99)))
