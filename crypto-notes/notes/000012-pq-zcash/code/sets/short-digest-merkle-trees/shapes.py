# Chooses the code and the tree shape of a whole proof, for 256-bit trees (base) and sorted short-digest trees (sorted).
# A row: log2 witness bits, budget, tree, proof bytes, shape, then level:log2 work,digest bits,bits sent from a
# real-valued optimiser.
import numpy as np, math
from math import log2, ceil
from functools import lru_cache
from itertools import product
from multiprocessing import Pool
from code_params import params, rough, chain, algebraic_grinding

params = lru_cache(None)(params)
rough = lru_cache(None)(rough)
GM = 4.6  # grinding that finishes in 99% of runs
# calls charged per digest sorted, per 64 bytes of a sorted tree's leaf (see build_tree.out), and per butterfly
SORT, LEAF, FLY = 6.5, 1.5, 1 / 32
SL = 0.2  # every round error <= 2^-(128+SL); first round 2 bits lower
BUDGET = {'S': 32, 'M': 38, 'L': 44}  # log2 prover calls
CG = np.arange(0, 40.01, 0.5)


def blocks(H, q):  # f, and the expected share of the 2^f blocks that q openings rebuild
    f = max(H - 24, 4) if H > 25 else 0
    return f, (1 - (1 - 2.0**-f) ** q if f else 0)


def counts(n0, H, q):
    i = log2(n0) + np.arange(H + 1)
    N = 2.0**i
    cnt = N * ((1 - 1 / N) ** q - (1 - 2 / N) ** q)
    cnt[0] = N[0] * (1 - 1 / N[0]) ** q
    return i, cnt


@lru_cache(None)
def tree(n0, H, q, g1, Bn, Y0, A, lcol, detail=False):  # sorted tree with gap codes
    i, cnt = counts(n0, H, q)
    v = 22 - log2(q * max(2, Bn - 4 - 15 - log2(n0) + 2))
    D = i[-1]
    ev = 2**i * (1 - (1 - 2**-i) ** q)
    I = i[:, None]
    c = CG[None, :]
    s = (A + math.log(32) + 0.01) / Y0
    # Approximate digest widths: s1 for collisions, then lower limits for hits. They serve only to rank shapes;
    # params.py chooses the final widths and evaluates Theorem 1 on them.
    s1 = 2 * (128 - c) - 1 + np.log2(np.expm1(s * 2.0**-I)) - log2(A)
    lst = I + log2(1 + Y0)
    lU = np.minimum(D + log2(1 + Y0), log2(6) * (D - I)) + lcol - 3
    sg = np.maximum(s1, 128 - c + lst + np.maximum(lU + 6, (128 - g1 + 5) / 2))
    sg = np.maximum(sg, (4 * (128 - c) + 4) / 3)
    sg = np.ceil(sg)
    f, again = blocks(H, q)
    low = I > D - f + 0.5
    tx = np.minimum(sg, sg - I + f * low + 2.44)
    tx[0] = sg[0]
    bb = (cnt[:, None] + 1e-3) * tx + ev[:, None] * np.where(c > v, c - v + 0.44, 0)
    cost = (2.0 ** (I + c - Bn) + SORT * 2.0 ** (I - Bn)) * (1 + again * low)
    r = np.arange(H + 1)
    if cost[:, 0].sum() > 1:
        return 1e9
    lo, hi = -10, 25
    for _ in range(16):
        m = (lo + hi) / 2
        jj = (bb + 2**m * cost).argmin(1)
        if cost[r, jj].sum() > 1:
            lo = m
        else:
            hi = m
    jj = (bb + 2**hi * cost).argmin(1)
    if detail:
        return (
            ' '.join('%d:%g,%d,%d' % (round(i[x]), CG[jj[x]], sg[x, jj[x]], round(tx[x, jj[x]])) for x in r)
            + ' nodes %.1f' % cnt.sum()
        )
    return bb[r, jj].sum() + 5 * q


def leaf_work(r, L, k, short):  # calls per position: encoding its column and hashing its leaf
    return (ceil((r + 1) * L / 512) * LEAF if short else ceil(r * L / 512)) + r * (log2(k) / 2 + 1) * FLY


def nonce(g):
    return g + 1.57 if g > 0 else 0  # bits of a challenge nonce (Lemma 1)


def size(B, short, c, Y0, g1, find, shapes, step):
    "proof bits of candidate c, or None if it exceeds the budget; find gives the first-round parameters"
    q, n0, H, L, D, k, r, eta, pi, work, ga = c
    n = n0 * 2.0**H
    Lam = L * eta
    lam = 128 + SL
    pr = find(n * (1 + Y0), k, Lam, round(lam + 2 - g1, 1))
    if not pr:
        return None
    e, s0 = pr
    g = max(0, lam - q * log2(n / (2 * k - 2 + s0)))
    left = 1 - (GM * (2**g + 2**g1) + ga) / 2**B - work
    if left * 2**B < (1 + 2 * SORT if short else 1) * n:
        return None
    rest = pi + q * r * L + (k + e - 1 - q) * Lam + (2 * k - 1 - q - D) * L + nonce(g) + nonce(g1) + q * log2(n)
    Bn = math.floor(step * (B + log2(left))) / step
    lc = ceil(log2(r * L + L))
    pth, A = (
        min((tree(n0, H, q, g1, Bn, Y0, A, lc), A) for A in shapes) if short else (256 * counts(n0, H, q)[1].sum(), 0)
    )
    return (
        rest + pth,
        dict(
            n0=n0,
            H=H,
            gx=round(g, 3),
            q=q,
            lgn=round(log2(n), 2),
            L=L,
            eta=eta,
            D=D,
            k=k,
            e=e,
            s0=s0,
            r=r,
            g1=g1,
            Y0=Y0,
            A=A,
            path=round(pth / 8),
            col=q * r * L // 8,
            row=round(((k + e - 1 - q) * Lam + (2 * k - 1 - q - D) * L) / 8),
            piop=round(pi / 8),
        ),
        (n0, H, q, g1, Bn, Y0, A, lc),
    )


def run(w, B, short):
    W = 2**w
    lam = 128 + SL
    cand = []
    for q, n0, H in product(range(3, 11), (4, 5, 6, 7), range(B - 15, B - 3)):
        n = n0 * 2.0**H
        for L, D in product(range(ceil(log2(n)), ceil(log2(n)) + 12), range(2, 7)):
            kap = D * L
            gs, ga = algebraic_grinding(ceil(w), kap, lam)
            if kap > lam + L or ga > 2 ** (B - 2):
                continue
            pi = (2 * ceil(w) + 3 + chain(kap)) * kap + sum(map(nonce, gs))
            for k in sorted({int(24 * 1.015**x) // D * D for x in range(330)}):
                r = ceil(W / (k * L))
                work = n * leaf_work(r, L, k, short) * (1 + (blocks(H, q)[1] if short else 0)) / 2**B
                if not 0.5 < q * r / (5 * k) < 3.5 or work > 0.95 or work < 0.01:
                    continue
                # grinding out of reach, or left unused
                if lam - q * log2(n / (2.5 * k)) > B - 2.2 or lam - q * log2(n / (4 * k)) < B - 9:
                    continue
                for eta in (1, 2, 3, 4):
                    if not 1.9 <= L * eta / log2(n * 2.7 / k) <= 4.5:
                        continue
                    c = (q, n0, H, L, D, k, r, eta, pi, work, ga)
                    t = [
                        size(B, short, c, Y0, g1, rough, (10,), 2)
                        for Y0 in ((0.25, 1) if short else (0,))
                        for g1 in (10, B - 8)
                    ]
                    if any(t):
                        cand.append((min(x[0] for x in t if x), c))
    cand.sort()
    found = (
        size(B, short, c, Y0, g1, params, (10, 30), 4)
        for _, c in cand[:120]
        for Y0 in ((0.25, 0.5, 1, 2) if short else (0,))
        for g1 in (0, 10, 18, B - 8, B - 6)
    )
    bits, d, t = min((x for x in found if x), key=lambda x: x[0])
    return bits, d, tree(*t, True) if short else ''


if __name__ == '__main__':
    jobs = [(w, b, md) for w in (18.0, 20.0, 24.6) for b in 'SML' for md in ('base', 'sorted')]
    with Pool(6) as pool:
        for (w, b, md), t in zip(jobs, pool.starmap(run, [(w, BUDGET[b], md == 'sorted') for w, b, md in jobs], 1)):
            print(w, b, md, round(t[0] / 8), t[1], t[2])
