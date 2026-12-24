# parameters and costs; one call = one compression (64 B data at P1, 128 B at P2), tag as chaining value
from math import log2, ceil


def auth(N, t):
    s = 0
    m = N
    while m > 1:
        p = 1 / m
        s += m * ((1 - p) ** t - (1 - 2 * p) ** t)
        m //= 2
    return s


def nodes(N, t):
    s = 0
    m = N // 2
    while m >= 1:
        s += m * (1 - (1 - 1 / m) ** t)
        m //= 2
    return s


def whir(m, E, dg, lam, g, lr, k=4):  # size model
    s = 0
    ln = m + lr
    while m > 8:
        t = ceil((lam - g) / ((ln - m) / 2 - log2(1.05)))
        s += t * (2**k * E + max(0, ln - k - log2(t)) * dg) + t * dg
        m -= k
        ln -= 1
    return s + 2**m * E


def row(lam, kap, sg, ell, a, a1, nu, j, gam):
    E = kap // 8
    dg = sg // 8
    blk = 64 if sg == 256 else 128
    X = ceil(2**nu / kap)
    k = X + 2 + 2 * nu + 2 + a + a1
    n = 2 ** ceil(log2(X) + 4)
    N = n >> j
    t = next(
        (
            t
            for t in range(10, 2000)
            if k + t * 2**j + 2 < n / 2 and t * -log2(1.05 * ((k + t * 2**j + 2) / n) ** 0.5) >= lam - gam
        ),
        None,
    )
    if not t:
        return None
    b = t * 2**j + 2
    K = k + b
    rho = K / n
    th = 1.05 * rho**0.5
    L = th / (th * th - rho)
    el = 2 * nu + 5 + a1
    mca = log2(10.5**7 * n * n / 3 / rho**1.5) - kap
    ood = log2(L * L * K) - kap
    eA = (log2(N) + sg - ell - 1) / 2
    hW = 3 * N + 2 * t * (2 ** (j + 1) - 1) + nodes(N, t)
    hq = ceil((K + el) * E / blk)
    tail = 1.5 * K * 8 / 16 * (E * 16 / blk + 1)
    down = dg + 2 * E + N * dg + (el + K) * E + t * 2**j * 2 * E + auth(N, t) * dg
    hdr = (sg + ell - 64) // 8 + 2 * dg
    up = (K + b + 2 + 2 * nu + 2 + a1) * E + hdr + t * 3
    first = hdr + el * E + 2 * dg + 4 + t * (2 * E + j * dg + ell // 8) + auth(N, t) * dg
    return dict(
        nu=nu,
        j=j,
        gam=gam,
        t=t,
        lgn=int(log2(n)),
        K=K,
        rho=round(rho, 4),
        L=round(L, 1),
        el=el,
        bits=round(-t * log2(th), 1),
        mca=round(mca, 1),
        ood=round(ood, 1),
        eA=eA,
        W_tree=round(hW),
        W_hash_q=hq,
        W_tail=round(tail),
        lone_tree=round(2 * n + 2 * N),
        M_trees=round(4 * n - N),
        downMB=round(down / 1e6, 2),
        upMB=round(up / 1e6, 2),
        rel_noq_KB=round(first / 1e3, 1),
        q_KB=round(K * E / 1e3, 1),
        tail_KB=round(whir(log2(K), E, dg, lam, 20, 3) / 1e3),
        tail0_KB=round(whir(log2(K), E, dg, lam, 0, 3) / 1e3),
        U_MB=round(n * 2 * E / 1e6, 2),
        random_MB=round((up - dg - t * 3 + 2 * dg + N * ell // 8) / 1e6, 2),
        salts_MB=round(N * ell / 8e6, 2),
    )


if __name__ == '__main__':
    # lam, kap, sg, ell, a, a1 for seven messages; salt bits ell = sg + 320 in both profiles
    for nm, P in (('P1', (128, 256, 256, 576, 8, 8)), ('P2', (256, 384, 384, 704, 8, 9))):
        for nu in ((17, 21, 24, 25) if nm == 'P1' else (18, 22)):
            rs = [r for j in range(9) if (r := row(*P, nu, j, 0))]
            best = min(rs, key=lambda r: r['W_tree'])
            for r in (best, row(*P, nu, 0, 0), row(*P, nu, 0, 20), row(*P, nu, 3, 20)):
                print(nm, r)
    # AND gates of one compression: 31 per 32-bit addition, 32 per choice or majority word
    print(
        'gates: BLAKE3', 7 * 8 * 6 * 31, 'BLAKE2s', 10 * 8 * 6 * 31, 'SHA-256', (48 * 3 + 64 * 7 + 8) * 31 + 64 * 2 * 32
    )
    print(
        'BLAKE3 compressions with 256 output checks:',
        {nu: (2**nu - 256) // (7 * 8 * 6 * 31) for nu in (14, 17, 21, 23, 24, 25)},
    )
