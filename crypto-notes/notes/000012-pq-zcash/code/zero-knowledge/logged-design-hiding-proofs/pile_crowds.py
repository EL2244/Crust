# what a reader gains under piles: crowds by load, pilers K, adoption a, spy share s (of stem traffic), fill phi.
# Poisson arrivals and blocks (75 s); assumed law of n: 2: .8, 3: .06, 4: .06, 6: .05, 8: .03; an assumed 470 bytes kept
# a batch
import numpy as np

rng = np.random.default_rng(5)
rnd_ = round
round = lambda x, k=None: rnd_(float(x), k)


def sim(lam, K, a, tick, mn, maxw, phi, join, N=200000):
    t = np.cumsum(rng.exponential(1 / lam, N))
    n = rng.choice([2, 3, 4, 6, 8], N, p=[0.8, 0.06, 0.06, 0.05, 0.03])
    stem = rng.random(N) < a
    own = rng.random(N) < phi
    k = rng.integers(0, K, N)
    bt = np.cumsum(rng.exponential(75, int(t[-1] / 75 * 1.2) + 50))
    batch = -np.ones(N, int)
    pub = t.copy()
    b = 0
    for j in range(K):
        I = np.where(stem & (k == j))[0]
        i = 0
        tt = t[I]
        while i < len(I):
            c = np.ceil(tt[i] / tick) * tick
            e = np.searchsorted(tt, c)
            while e - i < mn and c - tt[i] < maxw and e < len(I):
                c += tick
                e = np.searchsorted(tt, c)
            e = max(e, i + 1)
            batch[I[i:e]] = b
            pub[I[i:e]] = c + 2
            b += 1
            i = e
    blk = np.searchsorted(bt, pub + 15)
    v = stem & ~own
    key = blk if join else batch
    R = np.bincount(key[v])
    Nm = np.bincount(key[v], n[v])
    m = v & (n == 2)
    cr = R[key[m]]
    nm = Nm[key[m]]
    B = np.bincount(batch[v])[batch[m]]
    return (
        np.median(cr),
        np.percentile(cr, 5),
        np.mean(1 / cr),
        np.mean(1 / np.maximum(nm - 1, 1)),
        np.mean(pub[m] - t[m]),
        470 * b / N,
        np.mean(1 / B),
    )


print('closer piles all: chain-only reader, crowd median, 5%, P(pair | name); listener who misses u')
for lam in (12, 1, 0.2):
    for u in (1, 0.5, 0.1, 0.04):
        r = sim(lam, 1, u, 1e-3, 1, 0, 0, 1, 60000)
        print(lam, u, int(r[0]), int(r[1]), round(r[2], 3), 'over all payments', round(1 - u + u * r[2], 3))
print(
    'stem: load K adoption tick min maxwait fill | crowd median, 5% | P(pair|name), P(co-input) for a listener | +wait s | B a payment | P with spy share .1, .33'
)
for lam, K, a, tick, mn, mw, phi in (
    (12, 1, 1, 10, 1, 0, 0), (12, 3, 1, 10, 1, 0, 0), (12, 3, 0.3, 10, 1, 0, 0), (12, 3, 0.3, 30, 1, 0, 0),
    (12, 10, 1, 10, 1, 0, 0), (12, 3, 1, 10, 1, 0, 0.5), (1, 1, 1, 30, 1, 0, 0), (1, 3, 1, 30, 1, 0, 0),
    (1, 3, 1, 10, 16, 120, 0), (1, 3, 0.3, 10, 16, 120, 0), (1, 3, 0.3, 10, 16, 300, 0), (0.2, 1, 1, 10, 16, 120, 0),
    (0.2, 3, 0.3, 10, 16, 300, 0),
):
    r = sim(lam, K, a, tick, mn, mw, phi, 0)
    print(
        lam,
        K,
        a,
        tick,
        mn,
        mw,
        phi,
        '|',
        int(r[0]),
        int(r[1]),
        '|',
        round(r[2], 3),
        round(r[3], 3),
        '|',
        round(r[4]),
        '|',
        round(r[5], 1),
        '|',
        [round(s + (1 - s) * r[2], 2) for s in (0.1, 0.33)],
    )
print(
    'repeats: a server names its users, a payee groups r payments of one payer; U users, Zipf 1 activity; expected other users present in all r crowds, and among users no busier than 10x the mean'
)
for U, m in ((1e6, 910), (1e6, 390), (1e6, 40), (1e5, 75), (1e5, 16)):
    w = 1 / np.arange(1, int(U) + 1)
    w /= w.sum()
    p = 1 - np.exp(-m * w)
    q = p[w < 10 / U]
    print(int(U), m, [(round((p**r).sum(), 2), round((q**r).sum(), 3)) for r in (1, 2, 3)])
print(
    'blocks to 16 groups stand open, a pile holds 512 groups: P(pair | name) for a chain reader and a random nullifier, geometric block sizes'
)
ns, pn = np.array([2, 3, 4, 6, 8]), np.array([0.8, 0.06, 0.06, 0.05, 0.03])
mix = np.bincount((ns + 1) // 2, pn)  # groups in a payment
own = np.bincount((ns + 1) // 2, pn * ns) / (pn @ ns)  # groups in the payment of a random nullifier
G = np.arange(1 << 16)
for lam in (12, 1, 0.2):
    q = 75 * lam / (75 * lam + 1)
    # The block also holds a geometric number of earlier payments, and another of later ones.
    side = (1 - q) / (1 - q * np.fft.rfft(mix, len(G)))
    w = np.fft.irfft(np.fft.rfft(own, len(G)) * side**2)  # groups in the nullifier's block
    share = w[:17].sum()
    print(lam, 'share open', round(share, 3), 'P', round(share + w[17:] @ (np.ceil(G[17:] / 512) / G[17:]), 4))
