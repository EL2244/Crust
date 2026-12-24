# cuts.py : hiding at stops. At a failing coin the words sent BEFORE the stop have one law; one step more leaks. Then
# two small checks: the cap's tail bound, redrawing a set
from toy import *


def cut(n):
    seed, name, c = n
    C, A, Z, pts, pub = setup(seed)
    W = [wit(pub), wit(pub)]
    nf = 60 - len(front(W[0], pub, C, A).c)
    inB = lambda: om(random.randrange(2, 16))
    pts = [9, 14, 1]
    Z[0][5] = Z[0][8] = Z[0][9] = 0
    Z[0][:3] = inB(), inB(), inB()
    if name == "mu'=0":
        C[nf] = 0
    if name == 'folds in B':
        C[nf + 6 : nf + 9] = inB(), inB(), inB()
    if name == 'y8=0':
        C[nf + 9] = 0
    if name == 'points in span':
        pts = [0, 2, 1]
        Z[1][8] = Z[1][9] = Z[2][8] = Z[2][9] = 0
    l = [law(front(w, pub, C, A), Z, pts) for w in W]
    n_ = len(l[0][0][0])
    e = n_ - 18 - K - 5
    I = [[*range(6), *range(12, e - 10)], range(e), range(e + 5), range(n_ - 18), range(n_)]
    r = [name]
    for k in c, c + 1, 4:
        m = sum(65535 << 16 * i for i in I[k])
        q = [(([pk(x[0][0]) & m],), ([y & m for y in x[1][0]],)) for x in l]
        r += [
            '| cut',
            k,
            'equal',
            same(*q),
            'shut bits',
            len(span([x | y << 16 * n_ for x, y in zip(q[0][1][0], l[0][1][2])])) - len(span(q[0][1][0])),
        ]
    return r


if __name__ == '__main__':
    from multiprocessing import Pool
    import numpy as np
    from math import exp, factorial, sqrt

    for r in Pool().imap(cut, [(7, "mu'=0", 0), (8, 'folds in B', 1), (9, 'y8=0', 2), (10, 'points in span', 3)]):
        print(*r, flush=True)
    g = np.random.default_rng(1)
    for d, cap in (([9, 6, 6] + [5] * 9 + [2] * 40, 4000), ([8, 8, 7] + [4] * 20, 2800)):
        s = sum(g.geometric(2.0**-x, 2000000) - 1 for x in d)
        m = max(d)
        x = (cap - 8 * len(d)) / 2**m
        print(
            'cap: seen %.5f bound %.5f'
            % (
                (s + 8 * len(d) >= cap).mean(),
                exp(-x)
                * sum(x**j / factorial(j) for j in range(d.count(m)))
                / np.prod([1 - 2.0 ** (y - m) for y in d if y < m]),
            )
        )
    # one phase query on all points, then one point of each tag is redrawn and the new table shown
    for tags, vals in (1, 64), (4, 16), (16, 16):
        n = tags * vals
        p = np.ones((n, n)) / n
        q = p.copy()
        q[:tags, :] = 0
        q[:, :tags] = 0
        q[range(tags), range(tags)] = 1 / n
        print(
            'set of',
            tags,
            'P 1/%d: distance %.3f, bound %.3f, with P/size %.3f'
            % (vals, abs(np.linalg.eigvalsh(p - q)).sum() / 2, sqrt(2 / vals), sqrt(2 / n)),
        )
