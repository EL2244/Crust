# exact test of the chain rule, product form, with readers that depend on Sigma; controls
import itertools, random, math
from collections import defaultdict

NC = 5
M = 3
N = 2


def trial(seed, mode):
    R = random.Random(seed)
    tab = {}

    def rf(key, n):
        if key not in tab:
            tab[key] = R.randrange(n)
        return tab[key]

    def setup(f):
        a = 0
        b = 1 + f[0]
        return [a, b]

    def run(f, m, i):
        D0 = setup(f)
        v0 = tuple(f[x] for x in D0)
        x = 1 + rf(('g', m, v0, i), NC - 1)
        cells = D0 + [x]
        vals = v0 + (f[x],)
        y = cells[rf(('h', m, vals, i), 3)]
        y2 = rf(('v', m, y, f[y]), NC)
        V = {y, y2}
        A = rf(('a', m, y, f[y], y2, f[y2]), 5) > 0
        return cells + [y, y2], V, A

    def hist(f, ms):
        D = list(setup(f))
        O = set()
        rank = {x: k for k, x in enumerate(D)}
        st = []
        Z = []
        for i, m in enumerate(ms):
            st.append((tuple(D), frozenset(O), dict(rank)))
            c, V, A = run(f, m, i)
            Z.append((A, frozenset(rank[x] for x in V if x in D and x not in O)))
            O |= V
            for x in c:
                if x not in D:
                    D.append(x)
                    if x not in O:
                        rank[x] = len(rank)
        return st, Z

    def beta(f, state, asks, S, i):
        D, O, rank = state
        fixed = set(D) | set(asks)
        free = [x for x in range(NC) if x not in fixed]
        t = 0
        n = 0
        for w in itertools.product((0, 1), repeat=len(free)):
            g = list(f)
            for x, b in zip(free, w):
                g[x] = b
            for m in range(M):
                c, V, A = run(g, m, i)
                n += 1
                if A and all(rank[x] in S for x in V if x in D and x not in O):
                    t += 1
        return t / n

    W = []
    law = defaultdict(float)
    for f in itertools.product((0, 1), repeat=NC):
        for ms in itertools.product(range(M), repeat=N):
            st, Z = hist(f, ms)
            S = frozenset().union(*[z for a, z in Z if a])
            W.append((f, ms, st, Z, S))
            law[S] += 1
    n = len(W)
    worst = 0
    for S in law:  # product form: E prod X_i(S) <= 1 for each fixed S
        tot = 0
        for f, ms, st, Z, _ in W:
            asks = []
            p = 1
            for i in range(N):
                D, O, rank = st[i]
                if mode == 'peek':  # illegal: looks at unread cells before it chooses its ask
                    x = min(range(NC), key=lambda x: beta(f, st[i], asks + [x], S, i))
                else:
                    x = rf(('r', i, tuple((c, f[c]) for c in D), ms[:i], S, tuple((c, f[c]) for c in asks)), NC)
                asks.append(x)
                b = beta(f, st[i], asks, S, i)
                p *= 0.5 + ((0.5 / b) if (Z[i][0] and Z[i][1] <= S) else 0)
            tot += p
        worst = max(worst, tot / n)
    return worst


for mode in ('legal', 'peek'):
    print(mode, 'max over 40 schemes and all S of E prod X =', round(max(trial(s, mode) for s in range(40)), 6))
