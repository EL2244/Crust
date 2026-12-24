# Exact posteriors over a 15-point oracle: information balance of the frame process, and the worst gap for false
# statements with and without the learning loop.  Argument: trials.
import numpy as np, random, math, sys, itertools

N = 15
K = 3
M = 2
MP = 4
P = 2
idx = np.arange(1 << N)
B = ((idx[:, None] >> np.arange(N)) & 1).astype(np.uint8)
Bf = B.astype(np.float64)


class Need(Exception):
    def __init__(s, u):
        s.u = u


def mk(seed):
    r = random.Random(seed)
    return dict(
        o1=[[r.randrange(N) for x in range(4)] for i in range(K)],
        o2=[[r.randrange(N) for x in range(4)] for i in range(K)],
        cr=[r.sample(range(N), 3) for i in range(K)],
    )


def Fvec(S, i, x, coin):
    a = B[:, S['o1'][i][x]] ^ (B[:, S['o2'][i][x]] if S['o1'][i][x] != S['o2'][i][x] else 0)
    c = S['cr'][i]
    m = ((B[:, c[0]] + B[:, c[1]] + B[:, c[2]]) >= 2).astype(np.uint8) if coin else B[:, c[0]]
    return a + 2 * m


def run(S, ms, g, rho, og, ov):  # glue asks 1 point, V asks 1 point; returns accept, V point
    s = g
    a = og(S['o1'][s][ms[s][0]])
    if ms[(rho + 1) % K][0] == 3:
        u = S['cr'][rho][0]
        return ov(u) != (ms[rho][1] >> 1), u
    u = S['o2'][rho][ms[rho][0]]
    b = ov(u)
    if rho == s and S['o1'][s][ms[s][0]] != u:
        return (a ^ b) == (ms[s][1] & 1), u
    return True, u


def paths(fn, tab):  # enumerate answers off tab
    out = []
    st = [{}]
    while st:
        d = st.pop()

        def o(u):
            if u in tab:
                return tab[u]
            if u in d:
                return d[u]
            raise Need(u)

        try:
            out.append((d, fn(o)))
        except Need as n:
            for b in (0, 1):
                st.append({**d, n.u: b})
    return out


def pr(w, d):
    m = np.ones(len(w), bool)
    for u, b in d.items():
        m &= B[:, u] == b
    return w[m].sum()


def kl2(p):
    return 1 + sum(q * math.log2(q) for q in (p, 1 - p) if q > 1e-15)


# the tree of depth at most 2 with the largest divergence; rounding breaks ties alike on every machine
def best(w, tab):
    p1 = w @ Bf
    p11 = Bf.T @ (Bf * w[:, None])
    off = [u for u in range(N) if u not in tab]
    bst = (0, None)
    for u in off:
        k = kl2(p1[u])
        ch = {}
        for b in (0, 1):
            pb = p1[u] if b else 1 - p1[u]
            if pb < 1e-12:
                continue
            c = [
                (round(kl2(min(1, max(0, (p11[u, v] if b else p1[v] - p11[u, v]) / pb))), 9), v) for v in off if v != u
            ]
            if c:
                kk, v = max(c)
                k += pb * kk
                ch[b] = v
        k = round(k, 7)
        if k > bst[0]:
            bst = (k, (u, ch))
    return bst


def Phi(w, tab):
    z = w[w > 0]
    return (N - len(tab)) + (z * np.log2(z)).sum()


def trial(S, r, eta, learn):
    O = r.randrange(1 << N)
    w = np.full(1 << N, 1 / (1 << N))
    tab = {}
    st = dict(gain=0, out=0, col=0, tv=0, hit=0, a_gap=0, bmax=0, msgs=0, rounds=0, new=0)

    def msg(i):
        nonlocal w
        x = r.randrange(3)
        f = [Fvec(S, i, x, c) for c in (0, 1)]
        pi = int(f[r.randrange(2)][O])
        pp = [(w * ((f[0] == v) * 0.5 + (f[1] == v) * 0.5)).sum() for v in range(4)]
        st['gain'] += -sum(q * math.log2(q) for q in pp if q > 0) - w[f[0] != f[1]].sum()
        st['msgs'] += 1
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

    def dorun(ms, g):
        rho = r.randrange(K)
        ps = paths(lambda o: run(S, ms, g, rho, o, o), tab)
        q = [(pr(w, d), 2.0 ** -len(d), v) for d, v in ps]
        k = sum(a * math.log2(a / b) for a, b, _ in q if a > 0)
        st['out'] += k
        return rho, q, k

    j = r.randrange(K)
    mu = [msg(i) for i in range(j)]
    nu = [[msg(i) for i in range(K)] for a in range(M)]
    g = [r.randrange(K) for a in range(M)]
    for i in range(j):
        for a in range(M):
            ms = mu[: i + 1] + nu[a][i + 1 :]
            rho, _, _ = dorun(ms, g[a])
            run(S, ms, g[a], rho, ask, ask)
    for b in range(MP):
        while learn:
            k, t = best(w, tab)
            if k <= eta:
                break
            st['out'] += k
            st['rounds'] += 1
            a_ = ask(t[0])
            if a_ in t[1]:
                ask(t[1][a_])
        for a in range(M):  # soundness side: hostile x, pi, tau
            for x, pi, tv in itertools.product(range(4), range(4), (None, 0, 1)):
                ms = mu + [(x, pi)] + nu[a][j + 1 :]
                d_ = 0
                for rho in range(K):
                    ps = paths(
                        lambda o: run(
                            S, ms, g[a], rho, (lambda u: tv if (tv is not None and u not in tab) else o(u)), o
                        ),
                        tab,
                    )
                    d_ += sum((2.0 ** -len(d) - pr(w, d)) * v[0] for d, v in ps) / K
                st['bmax'] = max(st['bmax'], d_)
        tab0 = dict(tab)
        m = msg(j)
        for a in range(M):
            ms = mu + [m] + nu[a][j + 1 :]
            tau = {u: v for u, v in tab.items() if u not in tab0}
            rho, q, k = dorun(ms, g[a])
            st['col'] += k
            st['tv'] += sum(abs(x - y) for x, y, _ in q) / 2
            accO = sum(x for x, y, v in q if v[0])
            hit = sum(x for x, y, v in q if v[1] in tau)
            st['hit'] += hit
            ps = paths(lambda o: run(S, ms, g[a], rho, (lambda u: tau[u] if u in tau else o(u)), o), tab0)
            accS = sum(2.0 ** -len(d) * v[0] for d, v in ps)
            assert accS >= accO - hit - math.sqrt(max(k, 0) * math.log(2) / 2) - 1e-9
            st['a_gap'] += accO - accS
            n0 = len(tab)
            run(S, ms, g[a], rho, ask, ask)
            st['new'] += len(tab) - n0
    st['out'] += Phi(w, tab)
    return st


if __name__ == '__main__':
    print('oracle of', N, 'points,', sys.argv[1], 'trials per line')
    for learn, eta in ((0, 0.02), (1, 0.02), (1, 0.3)):
        R = [trial(mk(s % 12), random.Random(1000 + s), eta, learn) for s in range(int(sys.argv[1]))]
        mean = lambda k: sum(x[k] for x in R) / len(R)
        d = [x['gain'] - x['out'] for x in R]
        se = np.std(d) / math.sqrt(len(d))
        n = M * MP
        # fmt: off
        print(
            'learn',
            learn,
            'eta',
            eta,
            'gain %.3f out+Phi %.3f (se %.3f) cap %.1f | KL/run %.3f TV/run %.3f hit/run %.3f (v/K .333) accO-accV* %.3f new/run %.2f | worst gap %.3f bound %.3f rounds %.2f'
            % (
                mean('gain'), mean('out'), se, mean('msgs') * P, mean('col') / n, mean('tv') / n, mean('hit') / n,
                mean('a_gap') / n, mean('new') / n, max(x['bmax'] for x in R), math.sqrt(eta * math.log(2) / 2),
                mean('rounds'),
            ),
            flush=True,
        )
        # fmt: on
