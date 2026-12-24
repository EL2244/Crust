# Bits of information that batch boundaries and batch sizes leak about the arrival time of a mined payment,
# for mergers with their own tick phase, shards with their own phase, and size classes of tick batches.
import numpy as np, math
from scipy.stats import poisson

# Section 1. K mergers, each with its own tick phase, tick length D; each payment goes to one merger;
# a block takes the ticks finished base s before it.
# Window of merger m: (-a0, T-a1), a0=base+u, a1=base+((u+T) mod D). bits = E lg p(s|view)/p(s|T).
rng = np.random.default_rng(2)


def run_merger(D, r, K, N=6000, G=40, base=7.0):
    u = (np.arange(G) + 0.5) * D / G
    out = {'n': [], 'nk': [], 'exact': [], 'tree': []}
    W = []
    for _ in range(N):
        T = rng.exponential(75)
        a0 = base + u
        a1 = base + np.mod(u + T, D)
        k = np.rint((T - a1 + a0) / D).astype(int)
        L = k * 1.0 * D
        if L.sum() < 1e-9:
            continue
        # two values of k; size-biased pick of the payment's merger phase
        i = rng.choice(G, p=L / L.sum())
        oth = rng.integers(0, G, K - 1)
        s = rng.uniform(-a0[i], T - a1[i])
        ktot = k[i] + k[oth].sum()
        n = rng.poisson(r / K * D * ktot)
        ins = ((s > -a0) & (s < T - a1)) * 1.0
        k0 = k.min()
        p1 = (k > k0).mean()
        # law of the other mergers' total tick count
        po = np.array([math.comb(K - 1, j) * p1**j * (1 - p1) ** (K - 1 - j) for j in range(K)])

        def lik(f):
            return np.array([sum(po[j] * f(k[g] + (K - 1) * k0 + j) for j in range(K)) for g in range(G)])

        lam = lambda kt: r / K * D * kt
        ln = lik(
            lambda kt: (
                math.exp(
                    n * math.log(max(lam(kt), 1e-300)) - lam(kt) - (n * math.log(max(lam(ktot), 1e-300)) - lam(ktot))
                )
                if kt > 0
                else 0.0
            )
        )
        lk = lik(lambda kt: 1.0 if kt == ktot else 0.0)
        p0 = ins.sum() / L.sum()
        out['n'].append(math.log2((ins * ln).sum() / (L * ln).sum() / p0))
        out['nk'].append(math.log2((ins * lk).sum() / (L * lk).sum() / p0))
        idx = np.append(oth, i)
        out['exact'].append(math.log2(ins[idx].sum() / L[idx].sum() / p0))
        out['tree'].append(math.log2(1 / D / p0))
        W.append(L.mean())
    return {a: round(float(np.average(b, weights=W)), 3) for a, b in out.items()}


for r in (12, 1):
    for D in (10, 30):
        for K in (1, 3):
            print(r, D, K, run_merger(D, r, K), flush=True)

# Section 2. Arrival s of a mined payment, relative to the parent block; window (-a0, T-a1);
# a = base + U(0,D), an own phase per shard.
# bits = E lg p(s|view)/p(s|T): view = exact cuts (upper bound), or shard size n ~ Poisson(r*len).
rng = np.random.default_rng(1)


def run_shard(D, r, anch, N=4000, G=24, base=7.0):
    g = base + (np.arange(G) + 0.5) * D / G
    A0, A1 = np.meshgrid(g, g, indexing='ij')
    ex = []
    sz = []
    W = []
    for _ in range(N):
        T = rng.exponential(75)
        Ln = np.maximum(T - A1 + A0, 0)
        if Ln.sum() == 0:
            continue
        i = rng.choice(G * G, p=(Ln / Ln.sum()).ravel())
        a0, a1, L = A0.ravel()[i], A1.ravel()[i], Ln.ravel()[i]
        s = rng.uniform(-a0, T - a1)
        n = rng.poisson(r * L)
        ins = ((s > -A0) & (s < T - A1)) * 1.0
        part = (np.maximum(np.minimum(0, T - A1) + A0, 0) if s < 0 else np.maximum(T - A1, 0)) if anch else Ln
        lk = np.where(
            Ln > 0, np.exp(n * np.log(np.maximum(r * Ln, 1e-300)) - r * Ln - (n * np.log(max(r * L, 1e-9)) - r * L)), 0
        )
        p0 = ins.sum() / part.sum()
        p1 = 1 / part.ravel()[i]
        p2 = (ins * lk).sum() / (part * lk).sum()
        ex.append(np.log2(p1 / p0))
        sz.append(np.log2(p2 / p0))
        W.append(Ln.mean())
    return float(round(np.average(ex, weights=W), 3)), float(round(np.average(sz, weights=W), 3))


for D in (10, 20, 30):
    print(
        D,
        'hidden anchor',
        run_shard(D, 0.76, False),
        'shown',
        run_shard(D, 0.76, True),
        '4 shards',
        run_shard(D, 3.0, False),
    )

# Section 3. Bits on a payment's tick from batch sizes of k ticks, order of ticks known (upper bound):
# exact size, or size class (lanes rounded up to a power of two).
rng = np.random.default_rng(1)
for mu, k in ((120, 8), (360, 3), (30, 3), (10, 8), (6, 3)):
    x = rng.poisson(mu, (200000, k))
    x = x[x.sum(1) > 0]
    n = np.arange(0, 2000)
    pm = poisson.pmf(n, mu)
    cl = np.where(n < 4, 0, np.ceil(np.log2(np.maximum(np.ceil(n / 4), 1))) + 1).astype(int)
    m = np.array([(pm * n)[cl == c].sum() / max(pm[cl == c].sum(), 1e-300) for c in range(cl.max() + 1)])

    def bits(e):
        p = e / e.sum(1, keepdims=True)
        return float((x * np.log2(np.maximum(p * k, 1e-300))).sum() / x.sum())

    print(mu, k, 'exact', round(bits(x.astype(float)), 4), 'class', round(bits(m[cl[x]]), 4))

# Section 4. The size-class leak of section 3 under a mixed law: tick rates gamma with coefficient
# of variation cv; size classes growing by factors 2 and 4. Then the shard model of section 2 with
# one phase for all shards, at rate 12.13.
rng = np.random.default_rng(2)
for cv in (0.0, 0.3, 0.5, 1.0):
    for mu, k in ((120, 8), (360, 3), (30, 3)):
        lam = mu * (rng.gamma(1 / cv**2, cv**2, (100000, k)) if cv else np.ones((100000, k)))
        x = rng.poisson(lam)
        x = x[x.sum(1) > 0]
        x = np.minimum(x, 7999)
        out = []
        for base in (2, 4):
            n = np.arange(8000)
            cl = np.where(n < 4, 0, np.ceil(np.log(np.maximum(np.ceil(n / 4), 1)) / np.log(base) - 1e-9) + 1).astype(
                int
            )
            c = cl[x]
            m = np.array([x[c == j].mean() if (c == j).any() else 1 for j in range(cl.max() + 1)])
            e = np.maximum(m[c], 1e-9)
            p = e / e.sum(1, keepdims=True)
            out.append(round(float((x * np.log2(np.maximum(p * k, 1e-300))).sum() / x.sum()), 3))
        print('cv', cv, mu, k, 'class x2, x4', out)
rng = np.random.default_rng(1)
for D in (10, 20, 30):
    print(
        D,
        'one phase for all shards, rate 12.13: hidden anchor (exact, size)',
        run_shard(D, 12.13, False),
        'shown anchor (exact, size)',
        run_shard(D, 12.13, True),
    )
