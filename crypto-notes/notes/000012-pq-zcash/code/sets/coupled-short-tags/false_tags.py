# (A) one false tag gives another digest of the same set that links; (B) Monte Carlo test of the retry inequality; (C)
#     the constant 1.51 of the tail integral; (D) the birthday attack on the short digests
import hashlib, numpy as np

H = lambda *a: int.from_bytes(hashlib.sha256(repr(a).encode()).digest(), 'big')
sh = [(96, 4), (40, 4), (20, 6), (10, 8)]


def tr(S, lie=()):
    u = [S]
    for j, (N, t) in enumerate(sh):
        pre = H('E', tuple(map(str, u)))
        y = [H('H', j, i, H(pre, i)) % 2**t for i in range(N)]
        for a, i in lie:
            if a == j:
                y[i] ^= 1
        u.append(tuple(y))
    return u


def dig(u):
    v = H('D', tuple(map(str, u)))
    c = H('c', v)
    return H('d', c, H('Pn', c, u[0]))


def pas(u):
    p = 1
    for j, (N, t) in enumerate(sh):
        pre = H('E', tuple(map(str, u[: j + 1])))
        p *= sum(H('H', j, i, H(pre, i)) % 2**t == u[j + 1][i] for i in range(N)) / N
    return p


u = tr(7)
ds = {dig(tr(7, [(0, i)])) for i in range(96)}
print(
    'A honest pass',
    pas(u),
    'one false tag pass',
    pas(tr(7, [(0, 3)])),
    'distinct linked digests of one S',
    len(ds | {dig(u)}),
    'holder of S alone can link the false-tag digest:',
    dig(u) in ds,
)
rng = np.random.default_rng(1)
worst = 9
for _ in range(300):
    q = rng.integers(1, 5)
    Ns = rng.integers(1, 7, q)
    ws = [rng.random(n) ** rng.integers(1, 6) for n in Ns]
    r = int(2 ** rng.integers(0, 9))
    p = np.ones(40000)
    for w in ws:
        p *= (rng.random((40000, len(w))) < w).mean(axis=1)
    pb = np.prod([w.mean() for w in ws])
    G = np.prod([1 + w.mean() * (1 - w.mean()) / (len(w) * w.mean() ** 2) for w in ws])
    adv = 0.5 * (1 - (1 - p) ** r).mean()
    lb = r / 4 * min(pb, 1 / (r * G))
    if lb > 2e-3:
        worst = min(worst, adv / lb)
print('B retry inequality min ratio adv/bound (>=1 ok)', round(worst, 3))
# t = ln s; lh = ln h(s), the supremum over nu in Lemma 3
t = np.linspace(0, 60, 60001)
lh = np.full_like(t, -np.inf)
for nu in np.linspace(1e-4, 0.75, 3000):
    lh = np.maximum(lh, (np.log(1 - nu) - t) / nu)
print('C integral %.5f exact 1+ln4/e %.5f' % (1 + np.trapezoid(np.exp(lh + t), t), 1 + np.log(4) / np.e))
from math import comb, log2, sqrt

for line in open('shapes.txt'):
    h, s = line.split(':')
    nm, _, l, _ = h.split()
    if nm not in ('C59', 'C66'):
        continue
    s = [tuple(map(int, x.split('x'))) for x in s.split()]
    N = sum(a for a, _ in s) + 3
    i = next(i for i, (a, _) in enumerate(s) if a > 1)
    n, tau = s[i]
    c = i + 3
    need = lambda B: next(f for f in range(1, n) if comb(n, f) * (2**tau - 1) ** f >= B)
    B = 2**64 * sqrt(N / c)
    print(
        'D',
        nm,
        'stratum',
        s[i],
        'calls per new digest',
        c,
        '| against honest digests: log2 queries %.1f, false tags %d' % (log2(2**65 * sqrt(N * c)), need(B)),
        '| between made digests: %d x 2^64, false tags %d' % (2 * c, need(2**64)),
    )
