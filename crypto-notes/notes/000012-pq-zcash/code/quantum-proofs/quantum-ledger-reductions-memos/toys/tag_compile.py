# Lemma S18.1 on random runs and random states: the compiled circuit equals the run from time s, and likewise its
# inverse.
# Two controls drop a hypothesis: a later step changes a kind (turned kind), or gates stay live past their cap (no cap).
import numpy as np

# kinds (0 free,1 part a,2 part b), tag, data, answer, work
rng = np.random.default_rng(1)
G = 3
D = (3,) * G + (2, 2, 2, 2)
n = int(np.prod(D))
ix = np.array(list(np.ndindex(*D)))


def ru(d):
    q, r = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))
    return q


# arbitrary on kinds >= g and the rest, controlled by kinds < g (turn: also acts on kind g-1)
def step(g, turn):
    c = g - turn if g else 0
    m = n // 3**c
    U = np.zeros((n, n), complex)
    for j in range(3**c):
        U[j * m : (j + 1) * m, j * m : (j + 1) * m] = ru(m)
    return U


def trial(cap, turn, capped=True):
    h = rng.integers(2, size=(2, 2))
    live = [np.array([(x[: g + 1] == x[g]).sum() <= (cap[x[g]] if capped else 9) for x in ix]) for g in range(G)]
    tag = lambda g: np.where(ix[:, g] == 0, ix[:, G], ix[:, g] - 1)
    flip = np.arange(n) ^ 2

    def ask(v, m):
        return np.where(m, v[flip], v)

    gate = lambda g, part: live[g] & (tag(g) == part) & (h[part][ix[:, G + 1]] == 1)
    U = [step(g, turn and g == 2) for g in range(G)] + [step(G, 0)]
    T = 2 * G + 1
    due = (
        [np.zeros(n, bool)]
        + [(live[t // 2 - 1] & (ix[:, t // 2 - 1] < 2)) if t % 2 == 0 else np.zeros(n, bool) for t in range(1, T + 1)]
        + [np.ones(n, bool)]
    )
    app = lambda t, v, inv=0: (
        (U[t // 2].conj().T if inv else U[t // 2]) @ v
        if t % 2
        else ask(ask(v, gate(t // 2 - 1, 0)), gate(t // 2 - 1, 1))
    )
    tA = cap[0] + cap[1]
    err = 0
    for s in range(T + 1):
        v = rng.normal(size=n) + 1j * rng.normal(size=n)
        v /= np.linalg.norm(v)
        w = v
        for t in range(s + 1, T + 1):
            w = app(t, w)

        def Rof(x):
            r = [t for t in range(s + 1, T + 1) if due[t][x]]
            return tuple((r + [T + 1] * 9)[: tA + 1])

        R = [Rof(x) for x in range(n)]

        def op(st, k, t, inv):  # one unitary of stage k; never reads h on part a
            o = {}
            for r, u in st.items():
                pv = r[k - 1] if k else s
                if t <= T and not (t > pv and (pv > 0 or k == 0)):
                    o[r] = o.get(r, 0) + u
                    continue
                r2 = r[:k] + ({0: t, t: 0}.get(r[k], r[k]),) + r[k + 1 :]
                o[r2] = o.get(r2, 0) + u * due[t]
                y = u * ~due[t]
                if r[k] == 0 and t <= T:
                    y = app(t, y, inv) if t % 2 else ask(y, gate(t // 2 - 1, 1))
                o[r] = o.get(r, 0) + y
            return {r: u for r, u in o.items() if np.abs(u).max() > 1e-13}

        # ONE query to part a
        def query(st, k):
            return {
                r: (
                    ask(ask(u, gate(r[k] // 2 - 1, 0)), gate(r[k] // 2 - 1, 1))
                    if 0 < r[k] <= T and r[k] % 2 == 0
                    else u
                )
                for r, u in st.items()
            }

        st = {(0,) * (tA + 1): v}
        for k in range(tA + 1):
            for t in range(1, T + 2):
                st = op(st, k, t, 0)
            if k < tA:
                st = query(st, k)
        out = sum(u * np.array([R[x] == r for x in range(n)]) for r, u in st.items())
        err = max(err, np.linalg.norm(out - w))
        w = v
        for t in range(T, s, -1):
            w = app(t, w, 1)
        st = {r: v * np.array([R[x] == r for x in range(n)]) for r in set(R)}
        for k in range(tA, -1, -1):
            if k < tA:
                st = query(st, k)
            for t in range(T + 1, 0, -1):
                st = op(st, k, t, 1)
        err = max(err, np.linalg.norm(st.get((0,) * (tA + 1), 0) - w))
    return err


for nm, a in (
    ('compiled', [(c, 0) for c in ((1, 1, 1), (1, 0, 2), (0, 1, 3), (2, 1, 0), (1, 1, 3))]),
    ('turned kind', [((1, 1, 1), 1), ((0, 1, 3), 1)]),
    ('no cap', [((1, 1, 1), 0, False), ((0, 1, 3), 0, False)]),
):
    print(nm, ['%.1e' % max(trial(*u) for _ in range(4)) for u in a])
