# Posterior-free variant: runs on the oracle-free best proof of a false statement replace the learning loop.  Argument: trials.
from learning_loop import *

BB = 12


def steps(S, r, hostile):
    O = r.randrange(1 << N)
    w = np.full(1 << N, 1 / (1 << N))
    tab = {}
    st = dict(gain=0, out=0, gap=[], kap=[])

    def msg(i):
        nonlocal w
        x = r.randrange(3)
        f = [Fvec(S, i, x, c) for c in (0, 1)]
        pi = int(f[r.randrange(2)][O])
        pp = [(w * ((f[0] == v) * 0.5 + (f[1] == v) * 0.5)).sum() for v in range(4)]
        st['gain'] += -sum(q * math.log2(q) for q in pp if q > 0) - w[f[0] != f[1]].sum()
        w = w * ((f[0] == pi) * 0.5 + (f[1] == pi) * 0.5)
        w /= w.sum()
        return (x, pi)

    def ask(u):
        nonlocal w
        if u not in tab:
            tab[u] = int(B[O, u])
            w = w * (B[:, u] == tab[u])
            w /= w.sum()
        return tab[u]

    def law(fn):
        q = [(pr(w, d), 2.0 ** -len(d), v) for d, v in paths(fn, tab)]
        return q, sum(a * math.log2(a / b) for a, b, _ in q if a > 0)

    def honest(ms, g):
        rho = r.randrange(K)
        st['out'] += law(lambda o: run(S, ms, g, rho, o, o))[1]
        run(S, ms, g, rho, ask, ask)

    j = r.randrange(K)
    mu = [msg(i) for i in range(j)]
    nu = [[msg(i) for i in range(K)] for a in range(M)]
    g = [r.randrange(K) for a in range(M)]
    for i in range(j):
        for a in range(M):
            honest(mu[: i + 1] + nu[a][i + 1 :], g[a])
    for b in range(BB):
        a = r.randrange(M)
        bst = None
        tr = lambda ms, tv, rho: (
            lambda o: run(S, ms, g[a], rho, (lambda u: tv if (tv is not None and u not in t0) else o(u)), o)
        )
        t0 = set(tab)
        for pi, tv in itertools.product(range(4), (None, 0, 1)):  # oracle-free argmax: uses G only
            ms = mu + [(3, pi)] + nu[a][j + 1 :]
            acc = sum(2.0 ** -len(d) * v[0] for rho in range(K) for d, v in paths(tr(ms, tv, rho), tab)) / K
            if bst is None or acc > bst[0]:
                bst = (acc, ms, tv)
        ls = [law(tr(bst[1], bst[2], rho)) for rho in range(K)]
        st['gap'].append(bst[0] - sum(x * v[0] for q, _ in ls for x, y, v in q) / K)
        st['kap'].append(sum(k for _, k in ls) / K)
        if r.random() < 0.25:
            m = msg(j)
            for a2 in range(M):
                honest(mu + [m] + nu[a2][j + 1 :], g[a2])
        elif hostile:
            rho = r.randrange(K)
            st['out'] += ls[rho][1]
            tr(bst[1], bst[2], rho)(ask)
    st['out'] += Phi(w, tab)
    return st


for h in (0, 1):
    R = [steps(mk(s % 12), random.Random(5000 + s), h) for s in range(int(sys.argv[1]))]
    d = [x['gain'] - x['out'] for x in R]
    gap = np.mean([x['gap'] for x in R], 0)
    kap = np.mean([x['kap'] for x in R], 0)
    print(
        'hostile steps',
        h,
        'gain-out %.3f se %.3f' % (np.mean(d), np.std(d) / math.sqrt(len(d))),
        'mean gap %.4f pinsker %.4f mean kap %.4f' % (gap.mean(), math.sqrt(kap.mean() * math.log(2) / 2), kap.mean()),
        'gap by cut',
        np.round(gap, 3),
        flush=True,
    )
