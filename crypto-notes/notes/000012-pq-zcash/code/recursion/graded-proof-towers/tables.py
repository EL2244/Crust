# gate counts of the recording tables (tab: sorted buckets; tab2: binary search and a chain of swaps), widths and prices
from math import sqrt, log2 as lg, ceil, floor, lgamma, log
from functools import lru_cache

E = lambda x: 2.0**x
p = E(-256)


def sh(l, mu, l0, th, t1, A, K):
    lk = lambda a, w: 2 * a + 3 * w
    w2 = A * (mu + t1) + K
    n1 = ceil(max(l - l0, 0) / 64)
    n2 = ceil(min(l, l0) / 64)
    return 2 * (n1 * lk(64, l0) + n2 * lk(64, w2) + A * lk(mu + t1, mu + th) + min(l, l0) + 2 * (l0 + w2 + mu + th)), (
        n1 * l0 + n2 * w2
    ) * E(64) + A * (mu + th) * E(mu + t1)


@lru_cache(None)
def tab(mu, l, l2, r, idx=(), cap=30):
    best = None
    for th in range(0, 20):
        B = 2
        while -th * B - lgamma(B + 1) / log(2) > -r - 1:
            B += 1
        K = r + 3 - th
        l0 = mu + r + 5
        for t1 in range(3, 27):
            A = ceil((r + 4) / t1)
            if 2 * (E(mu - l0) + E(-t1 * A)) + E(-th * B - lgamma(B + 1) / log(2)) + E(-th - K) > E(-r):
                continue
            h, m = sh(l, mu, l0, th, t1, A, K)
            W = l + l2 + K + 2
            s = h + B * (4 * W + 16 * K + 20) + E(th + 2) + 3 * W + 2 * (mu + th + l) + 16 * K + 17 * l2 + 64
            m += B * W * E(mu + th)
            for a, w in idx:  # further index
                h2, m2 = sh(a, mu, l0, th, t1, A, K)
                W2 = w + K + 1
                s += 2 * (h2 + 2 * (mu + th) + 4 * K + 2 * W2 + 2 * a + 2 * l2 + B * (3 * W2 + 14 * K + 20))
                m += m2 + B * W2 * E(mu + th)
            if lg(m) <= max(mu, 50) + cap and (best is None or s < best[0]):
                best = (s, th, lg(m), B, K, t1, A)
    return best


def sh2(l, mu, l0, th, t1, A, K, j):  # chunks of at most j bits (first layer), j - 3 (second)
    lk = lambda a, w: 2 * a + 3 * w
    w2 = A * (mu + t1) + K
    n1 = ceil((l - l0) / j)
    j1 = ceil((l - l0) / n1)
    n2 = ceil(l0 / (j - 3))
    j2 = ceil(l0 / n2)
    return 2 * (
        n1 * lk(j1, l0) + n2 * lk(j2, w2) + A * lk(mu + t1, mu + th) + l0 + 2 * (l0 + w2 + mu + th)
    ), n1 * l0 * E(j1) + n2 * w2 * E(j2) + A * (mu + th) * E(mu + t1)


@lru_cache(None)
def tab2(mu, l, l2, r, idx=(), cap=30):  # B <= 15, free chunk width
    best = tab(mu, l, l2, r, idx, cap)
    for th in range(4, 20):
        B = 2
        while -th * B - lgamma(B + 1) / log(2) > -r - 1:
            B += 1
        if B > 15:
            continue
        K = r + 3 - th
        l0 = mu + r + 5
        a = mu + th
        for t1 in range(8, 27):
            A = ceil((r + 4) / t1)
            if (
                t1 > 8
                and A == ceil((r + 4) / (t1 - 1))
                or 2 * (E(mu - l0) + E(-t1 * A)) + E(-th * B - lgamma(B + 1) / log(2)) + E(-th - K) > E(-r)
            ):
                continue
            for j in range(max(mu, 50) + cap - 18, max(mu, 50) + cap - 11, 2):
                H = lambda x: sh2(x, mu, l0, th, t1, A, K, j)
                h, m = H(l)
                W = l + l2 + K + 2
                s = h + 2 * B * (W + 2 * a + 64) + 104 * K + 20 * a + 700 + E(th + 2) + 3 * W + 2 * l + 17 * l2 + 64
                m += (16 * (K + 1) + (B + 1) * (W - K - 1)) * E(a)
                for x, w in idx:
                    h2, m2 = H(x)
                    W2 = w + K + 1
                    s += 2 * (h2 + B * (W2 + 2 * a + 64) + 92 * K + 18 * a + 702 + 2 * W2 + 2 * x + 2 * l2)
                    m += m2 + (16 * (K + 1) + (B + 1) * w) * E(a)
                if lg(m) <= max(mu, 50) + cap and s < best[0]:
                    best = (s, th, lg(m), B, K, t1, A, j)
    return best


SH = dict(
    G=((1024, 512, ()), (1024, 1024, ())),
    B=((774, 512, ()), (774, 512, ((1024, 262),))),
    K=((1336, 1344, ()), (1336, 1600, ((1600, 1336),))),
    H=((820, 512, ()), (820, 512, ((1024, 308),))),
)
g0 = dict(G=17.65, B=15.85, K=17.22, H=15.85)
NU = dict(G=0, B=E(-248), K=E(-264), H=E(-204))
fm = lambda x: 'void' if x is None else '%.1f' % (floor(x * 10) / 10)
if __name__ == '__main__':
    for nm, f in (('sorted buckets', tab), ('binary search', tab2)):
        print(
            nm,
            'lg s at mu 66, rho 2^-146: hash, cipher',
            {h: ['%.3f' % lg(f(66, l, l2, 146, ix)[0]) for l, l2, ix in SH[h]] for h in 'GBK'},
        )
