# Lemma S18.2(c): compile twice, forward and backward, from every start time, each on 150 of the 2,048 basis states,
# drawn at random (any kinds).
# Steps are random permutations that keep earlier kinds.
import random, itertools as it

# kinds (0 free, 1 part a, 2 wired b, 3 idle), tag, data, answer
R = random.Random(5)
G = 4
ST = list(it.product(*[range(4)] * G, range(2), range(2), range(2)))


def perm(g):
    P = {}
    for pre in it.product(range(4), repeat=g):
        L = [x for x in ST if x[:g] == pre]
        M = L[:]
        R.shuffle(M)
        P.update(zip(L, M))
    return P, {v: k for k, v in P.items()}


def trial(cap):
    h = [[R.randrange(2) for _ in 'ab'] for _ in 'ab']
    U = [perm(g) for g in range(G + 1)]
    T = 2 * G + 1
    live = lambda x, g: x[g] < 3 and x[: g + 1].count(x[g]) <= cap[x[g]]
    ask = lambda x, k: x if k == 3 else x[:-1] + (x[-1] ^ h[x[G] if k == 0 else k - 1][x[G + 1]],)
    app = lambda t, x, i: U[t // 2][i][x] if t % 2 else ask(x, x[t // 2 - 1] if live(x, t // 2 - 1) else 3)
    n, n1 = sum(cap), cap[0] + cap[1]
    due = lambda t, x: t > T or t % 2 == 0 and live(x, t // 2 - 1)
    O = [(k, t) for k in range(n + 1) for t in list(range(1, T + 2)) + ['c', 'q']][:-2]
    E = len(O) + 1
    bad = 0

    def op1(o, z, s, i):  # z = (x, R, kinds copied); 'q' is the slot
        k, t = o
        x, r, c = z
        if t == 'q':
            return ask(x, c[k] ^ 3), r, c
        if t == 'c':
            return x, r, c[:k] + (c[k] ^ (x[r[k] // 2 - 1] ^ 3 if 0 < r[k] <= T and r[k] % 2 == 0 else 0),) + c[k + 1 :]
        p = r[k - 1] if k else s
        if t <= T and not (t > p and (p or not k)):
            return z
        if due(t, x):
            return x, r[:k] + ({0: t, t: 0}.get(r[k], r[k]),) + r[k + 1 :], c
        return (app(t, x, i) if r[k] == 0 else x), r, c

    d2 = (
        lambda j, z: j == E
        or O[j - 1][1] == 'q'
        and z[2][O[j - 1][0]] ^ 3 < 2
        and sum(v ^ 3 < 2 for v in z[2][: O[j - 1][0] + 1]) <= n1
    )

    def regs(x, s):
        r = ([t for t in range(s + 1, T + 1) if due(t, x)] + [T + 1] * 9)[: n + 1]
        c = tuple(x[t // 2 - 1] ^ 3 if t <= T else 0 for t in r)
        z = (x, tuple(r), c)
        return z, tuple(([j for j in range(1, E) if d2(j, z)] + [E] * 9)[: n1 + 1])

    def run(z, w, s, i):
        a = 0
        for k in (range(n1, -1, -1) if i else range(n1 + 1)):
            if i and k < n1 and 0 < w[k] < E:
                z = op1(O[w[k] - 1], z, s, i)
            for j in (range(E, 0, -1) if i else range(1, E + 1)):
                p = w[k - 1] if k else 0
                if j < E and not (j > p and (p or not k)):
                    continue
                if d2(j, z):
                    w = w[:k] + ({0: j, j: 0}.get(w[k], w[k]),) + w[k + 1 :]
                # a counts calls in walks that could ask part a
                elif w[k] == 0:
                    a += O[j - 1][1] == 'q' and z[2][O[j - 1][0]] ^ 3 < 2
                    z = op1(O[j - 1], z, s, i)
            if not i and k < n1 and 0 < w[k] < E:
                z = op1(O[w[k] - 1], z, s, i)
        return z, w, a

    for s in range(T + 1):
        for x in R.sample(ST, 150):
            y = x
            for t in range(s + 1, T + 1):
                y = app(t, y, 0)
            z, w, a = run((x, (0,) * (n + 1), (0,) * (n + 1)), (0,) * (n1 + 1), s, 0)
            bad += (z, w) != regs(y, s) or a
            z, w, a = run(*regs(y, s), s, 1)
            bad += (z, w) != ((x, (0,) * (n + 1), (0,) * (n + 1)), (0,) * (n1 + 1)) or a
    return bad


print('faults', [trial(c) for c in ((1, 1, 1), (1, 0, 2), (0, 1, 3), (1, 1, 2), (2, 0, 1))])
