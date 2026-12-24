# two_uses.py 128|192 : the cost of the grafting attack of Castelnovi, Martinelli and Prest (ePrint 2018/102) on our two
# signers.
# Once a one-time key has signed two digests, anyone can sign a digest with the right digit sum that lies below their
# digitwise maximum.
# We compute the exact distribution of the share of such digests, for a pair uniform on the fixed-sum set D. Costs are
# log2 of classical work.
import numpy as np, math, sys

# chains, digit sum, digest bits, layer heights, log2 of the hash calls per attempt to land a message under a given key
v, d, nb, hs, z = {
    "128": (64, 71, 128, [4, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5], 1),
    "192": (77, 84, 152, [5, 5, 6] * 4, 11),
}[sys.argv[1]]


def mul(P, m):
    R = np.zeros_like(P)
    for a in range(m + 1):
        for b in range(m + 1):
            if max(a, b) == m:
                R[a:, b:] += P[: d + 1 - a, : d + 1 - b]
    return R


one = np.zeros((d + 1, d + 1))
one[0, 0] = 1
G3 = [one]
for i in range(v):
    G3.append(mul(G3[-1], 3))
G3f = np.array([g[::-1, ::-1].ravel() for g in G3])


def m1(p, m):
    r = p.copy()
    for a in range(1, m + 1):
        r[a:] += p[: d + 1 - a]
    return r


e = np.zeros(d + 1)
e[0] = 1
U3 = [e]
for i in range(v):
    U3.append(m1(U3[-1], 3))
U3f = np.array([u[::-1] for u in U3])
lg = lambda n: math.lgamma(n + 1)
W = []
B = []
P1 = one
u1 = e
for n1 in range(v + 1):
    P = P1
    u = u1
    for n2 in range(v + 1 - n1):
        m = v - n1 - n2
        c = G3f[: m + 1] @ P.ravel()
        cnt = U3f[: m + 1] @ u
        for n3 in range(m + 1):
            if c[n3] > 0:
                W.append(math.log(c[n3]) + lg(v) - lg(n1) - lg(n2) - lg(n3) - lg(m - n3))
                B.append(nb - math.log2(cnt[n3]))
        P = mul(P, 2)
        u = m1(u, 2)
        if not P.any():
            break
    P1 = mul(P1, 1)
    u1 = m1(u1, 1)
W = np.array(W)
B = np.array(B)
o = np.argsort(B)
B = B[o]
W = W[o]
w = np.exp(W - W.max())
w /= w.sum()
F = np.cumsum(w)
print('log2 density of D', (W.max() + math.log(np.exp(W - W.max()).sum())) / math.log(2) / 2 - nb)
q = lambda x: B[np.searchsorted(F, x)]
print('median', q(0.5), 'mean probability', -math.log2((w * 2.0**-B).sum()), '1%', q(0.01), 'min', B[0])
for n in (0, 5, 10, 16, 21, 26, 32, 37):
    print('best of 2^', n, q(1 - 0.5 ** (2.0**-n)))
H = np.cumsum(hs)
Fx = lambda b: F[np.searchsorted(B, b, side='right') - 1] if b >= B[0] else 0.0


def occ(S, h, common):
    x = -math.expm1(S * math.log1p(-(2.0**-h))) if h < 50 else -math.expm1(-S * 2.0**-h)
    return 2.0**h * (x if common else x * x)


def single(S, common):  # median cost of the cheapest key in any layer, landing included
    lo, hi = 20, 70
    for _ in range(40):
        c = (lo + hi) / 2
        s = 0
        for h in H:
            r = 2.0**c - 2.0 ** (z + h)
            if r > 1:
                s += occ(S, h, common) * math.log1p(-min(Fx(math.log2(r)), 1 - 1e-15))
        if s < math.log(0.5):
            hi = c
        else:
            lo = c
    return '%.2f' % hi if hi < 70 else 'none'


cw = np.cumsum(w * 2.0**B)


# mean cost of landing under any key that costs at most 2^b, and grafting there, at the best b; only layers that expect
# minc such keys count
def shared(S, common, minc=8):
    land = sum(np.where(occ(S, h, common) * F >= minc, occ(S, h, common) * F / 2.0**h, 0) for h in H)
    k = land > 0
    return '%.2f' % np.log2(2**z / land[k] + cw[k] / F[k]).min() if k.any() else 'none'


for s in (0, 7, 16, 26, 32, 40, 48, 64):
    print(
        'S=2^%d' % s,
        'common: one key %s, landing on any weak key %s' % (single(2.0**s, 1), shared(2.0**s, 1)),
        '| different: %s %s' % (single(2.0**s, 0), shared(2.0**s, 0)),
    )
if nb != 152:
    sys.exit()
# Monte Carlo on the windowed set W for one common message
rng = np.random.default_rng(1)
bb = np.array([min(max(77 * (2 * j + 1) // 168 - 7, 0), 62) for j in range(84)])


def sampW(n):
    out = []
    while sum(len(x) for x in out) < n:
        a = rng.integers(0, 4, (400000, 76))
        s = 84 - a.sum(1)
        k = (s >= 0) & (s <= 3)
        a = np.c_[a[k], s[k]]
        j = np.cumsum(a, 1) - 1
        i = np.arange(77)[None, :]
        t = i - bb[np.clip(j, 0, 83)]
        ok = ((a == 0) | ((t >= 0) & (t < 15))).all(1)
        out.append(a[ok])
    return np.concatenate(out)[:n]


n = 12 * 1500
a = sampW(2 * n)
mx = np.maximum(a[:n], a[n:])


def cntW(m, win):
    dp = np.zeros(85)
    dp[0] = 1
    for i in range(77):
        nd = dp.copy()
        for x in range(1, m[i] + 1):
            t = np.zeros(85)
            t[x:] = dp[: 85 - x]
            if win:
                s = np.arange(85)
                tt = i - bb[np.clip(s - 1, 0, 83)]
                t = t * ((tt >= 0) & (tt < 15))
            nd += t
        dp = nd
    return dp[84]


for win in (0, 1):
    bits = np.array([152 - math.log2(cntW(m, win)) for m in mx[: 12 * (1500 if win == 0 else 500)]])
    c = np.log2((2.0 ** bits.reshape(-1, 12) + 2.0 ** (11 + H)[None, :]).min(1))
    print(
        'W pairs, forged digest in',
        'W' if win else 'D',
        'median one key %.2f' % np.median(bits),
        'one common message median %.2f, 10%% %.2f' % (np.median(c), np.quantile(c, 0.1)),
    )
