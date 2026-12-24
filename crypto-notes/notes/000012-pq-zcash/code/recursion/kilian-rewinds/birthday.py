import random
from math import exp, log


# Exact test of the birthday lemma: Poisson process on views; P(no clash) = sum over independent sets
def test(l, nv, A, rng, scale, bound):
    views = []
    for _ in range(nv):
        k = rng.randint(1, l)
        ps = rng.sample(range(l), k)
        views.append({p: rng.randrange(A) for p in ps})
    x = [scale * rng.random() ** rng.choice([1, 2, 4]) for _ in range(nv)]
    if rng.random() < 0.3:
        x = [scale * rng.random()] * nv
    adj = [0] * nv
    for i in range(nv):
        for j in range(nv):
            if i != j and any(p in views[j] and views[j][p] != c for p, c in views[i].items()):
                adj[i] |= 1 << j
    P = 0
    best = 0
    for S in range(1 << nv):
        ok = True
        pr = 1
        m = 0
        for i in range(nv):
            if S >> i & 1:
                if adj[i] & S:
                    ok = False
                    break
                pr *= 1 - exp(-x[i])
                m += x[i]
            else:
                pr *= exp(-x[i])
        if ok:
            P += pr
            best = max(best, m)
    y = sum(x) - best
    B = bound(l, y)
    return P, B


def run(name, laws, alphabet, bound):
    rng = random.Random(1)
    worst = 0
    worst2 = 0
    for it in range(laws):
        l = rng.randint(1, 4)
        nv = rng.randint(2, 9)
        A = alphabet(rng)
        sc = rng.choice([0.05, 0.3, 1, 3])
        P, B = test(l, nv, A, rng, sc, bound)
        worst = max(worst, P / B)
        if B < 1 - 1e-9:
            worst2 = max(worst2, (1 - B) / (1 - P))
    print(name, laws, 'laws: max P/B %.9f, max (1-B)/(1-P) %.9f' % (worst, worst2))


run('any alphabet', 6000, lambda r: r.choice([2, 3, 9]), lambda l, y: exp(l * (-y / l + log(1 + y / l))))
run('bits', 3000, lambda r: 2, lambda l, y: (2 * exp(-y / l) - exp(-2 * y / l)) ** l)
