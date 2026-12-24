#!/usr/bin/env python3
# Two simulations. (1) The simpler alternative to matched tags, in which the prover shows t symbols whose tags are rare
# values.
# (2) The references of Theorem 6, against a cheater that can open some cells in two ways: how often a false candidate
# is accepted although every opening equals its reference, and how many reruns the reduction makes (a sample mean).
import random
from math import comb

random.seed(3)
# (1) adaptive cheater: keys are free (b = 0); may stop early; wins if t lucky among < a queries under one key
a, t, th, Q = 40, 3, 1 / 64, 2000
for cut in (39, 20, 10, 5):  # give up a key if no luck in 'cut' queries
    w = 0
    T = 1500
    for _ in range(T):
        q = 0
        c = 0
        while q < Q:
            l = 0
            for i in range(a - 1):
                q += 1
                l += random.random() < th
                if l >= t or (i + 1 >= cut and l == 0) or q >= Q:
                    break
            c += l >= t
        w += c
    print('lucky: wins a run %.2f <= %.2f' % (w / T, Q * th * comb(a - 2, t - 1) * th ** (t - 1)), 'cut', cut)
# control: outputs not absorbed. find a key with t-2 lucky, fork on pairs of guesses, look afterwards
a, t, th, Q = 12, 4, 1 / 64, 3000
w = 0
T = 400
for _ in range(T):
    q = 0
    ok = 0
    while q < Q // 2 and not ok:
        ok = sum(random.random() < th for _ in range(a - 1)) >= t - 2
        q += a - 1
    # m^2/2 forks name all pairs
    m = int((Q // 2) ** 0.5)
    L = sum(random.random() < th for _ in range(m))
    w += ok and L >= 2
print(
    'control (guesses unbound): win %.3f against the bound %.4f' % (w / T, Q * th * comb(a - 2, t - 1) * th ** (t - 1))
)
# (2) race: RS word of n cells under a weak h; the cheater knows second openings on a share of cells, picks after the
#     coin
p = 251
n = 24
k = 3
tq = 2


def game(share, seed):
    R = random.Random(seed)
    f = [R.randrange(p) for _ in range(k)]
    g = [(f[0] + 1) % p] + f[1:]
    ev = lambda c, x: (c[0] + c[1] * x + c[2] * x * x) % p
    two = set(R.sample(range(n), share))

    # claim: the table is g if the coin bit is 1, f if 0 (no table serves both); positions; live = accepted
    def cont(r):
        b = r.random() < 0.5
        xs = [r.randrange(n) for _ in range(tq)]
        if b and not all(x in two for x in xs):
            return None
        return b, {x: ev(g if b else f, x) for x in xs}

    return cont, ev, f, g


for share in (0, 6, 12, 24):
    fail = bad = dev = draws = 0
    T = 4000
    for s in range(T):
        cont, ev, f, g = game(share, s % 7)
        r = random.Random(10**6 + s)
        ref = {}
        for x in range(n):
            while 1:
                o = cont(r)
                if o and x in o[1]:
                    ref[x] = o[1][x]
                    break
        near = [c for c in (f, g) if sum(ref[x] == ev(c, x) for x in range(n)) > (n + k) // 2]
        o = cont(r)
        if not o:
            continue
        want = g if o[0] else f
        d = any(ref[x] != v for x, v in o[1].items())
        false = want not in near
        fail += false
        dev += d
        bad += false and not d
        for x in o[1]:
            while 1:
                draws += 1
                u = cont(r)
                if u and x in u[1]:
                    break
    print(
        'race share',
        share,
        'accepted on a false candidate %.3f; accepted off a reference %.3f; accepted on a false candidate with all references matched %.3f, bound %.3f; mean draws %.1f, bound on the mean %d'
        % (fail / T, dev / T, bad / T, ((n + k) // 2 / n) ** tq, draws / T, n),
    )
