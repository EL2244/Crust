# Multi-round interleaved fold (Ligerito/WHIR shape) over F=GF(2^32) < K, Johnson regime, prices of cost_model.py.
# Folding error (8/3) n^2 (m+1/2)^3/(k-1)/|K| (after 2026/2056), no interleaving loss (after 2026/891), one bit for the
# list terms.
# A size model, not a specified protocol.
from math import log2, ceil
from functools import lru_cache
from cost_model import nodes


def par(x):
    x.sort()
    o = []
    b = 1e99
    for t in x:
        if t[1] < b:
            o.append(t)
            b = t[1]
    return o


def run(nu, B, lam, dig, kap, R, share=0.5, L=32):
    # share is the part of the grinding budget that goes to the query rounds; the fold rounds get the rest
    tgt = lam + 0.5
    nodec = 1 if dig == 256 else 2
    lv = nu - 5
    G = log2(2 ** (B - 1) / 4.61 * share / R)
    Gf = log2(2 ** (B - 1) / 4.61 * (1 - share) / lv)

    @lru_cache(None)
    def opts(first, a, lk):
        o = []
        for h in range(lk + 2, 33):
            rb = 2**a * (L if first else kap)
            n = 2**h
            cost = n * (ceil((rb + 72) / 512) + nodec + (rb / L) * (lk / 2 + 1) / 32)
            if cost > 2 ** (B - 1):
                break
            for m in (3, 4, 6, 10, 20, 40):
                err = log2(8 / 3 * (m + 0.5) ** 3 / (2**lk - 1)) + 1 + 2 * h - kap
                if err - Gf > -tgt:
                    continue
                b = (h - lk) / 2 - log2(1 + 1 / (2 * m))
                q = ceil((tgt - G) / b)
                o.append((cost, q * rb + nodes(h, q) * dig + dig + 2 * kap + 2 * a * kap + 40 + a * 40, (a, h, q)))
        return par(o)

    st = {lv: [(0, 0, ())]}
    for i in range(R):
        nx = {}
        for c, fr in st.items():
            for a in range(1, 11):
                if c - a < 2:
                    continue
                nx.setdefault(c - a, []).extend(
                    (x + o[0], y + o[1], z + (o[2],))
                    for x, y, z in fr
                    for o in opts(i == 0, a, c - a)
                    if x + o[0] <= 2 ** (B - 1)
                )
        st = {c: par(v) for c, v in nx.items() if v}
    r = [
        (fr[-1][1] + 2**c * kap + kap * (2 * nu + 2 + 5), kap, c, fr[-1][2], round(log2(fr[-1][0]), 1))
        for c, fr in st.items()
    ]
    return min(r) if r else (1e99,)


def best(nu, B, lam, dig, share=0.5):
    return min(run(nu, B, lam, dig, kap, R, share) for kap in range(lam, lam + 129, 32) for R in (1, 2, 3, 4))
