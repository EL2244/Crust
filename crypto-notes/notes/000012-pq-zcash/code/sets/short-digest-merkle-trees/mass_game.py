# Toy mass game: birthday attackers on one level against mass <= n(1+Y).
import random, math


# lambda=14 (t=2^14), d=5, sigma_l = 2*lam-1-l+log2(theta/X)
def game(lam, d, dx, lvl, seed):
    rnd = random.Random(seed)
    t = 2**lam
    sig = [2 * lam - 1 - l + dx for l in range(d + 1)]
    O = [{} for _ in range(d + 1)]
    pre = [{} for _ in range(d + 1)]
    used = [0]

    def Hq(l, z):
        if z not in O[l]:
            used[0] += 1
            O[l][z] = rnd.randrange(int(2 ** sig[l]))
            pre[l].setdefault(O[l][z], []).append(z)
        return O[l][z]

    ctr = [0]

    def fresh(l):
        if l == d:
            ctr[0] += 1
            return Hq(d, ctr[0])
        return Hq(l, (fresh(l + 1), fresh(l + 1)))

    # spend the budget at level lvl on pairs of valid subtrees, then use the colliding digests
    if lvl == d:
        for _ in range(t - 4 * 2**d):
            fresh(d)
    else:
        K = int(math.sqrt(t)) + 2
        pool = [fresh(lvl + 1) for _ in range(K)]
        for x in pool:
            for y in pool:
                if x != y and used[0] < t - 4 * 2**d:
                    Hq(lvl, (x, y))
    col = sorted(pre[lvl], key=lambda h: -len(pre[lvl][h]))[: 2**lvl]
    cur = col
    for l in range(lvl - 1, -1, -1):
        cur = [Hq(l, (cur[2 * j], cur[2 * j + 1])) for j in range(len(cur) // 2)]
    S = {cur[0]}
    for l in range(d):
        S = {c for h in S for z in pre[l].get(h, []) for c in z}
    mass = sum(len(pre[d][h]) for h in S)
    Y = sum((len(O[l]) - len(pre[l])) * 2.0**-l for l in range(d + 1))
    assert mass <= 2**d * (1 + Y) + 1e-9
    return mass / 2**d - 1, Y


for dx in (2, 1, 0, -2):
    for lvl in (2, 4, 5):
        r = [game(14, 5, dx, lvl, s) for s in range(30)]
        print(
            'x=2^%d' % -dx,
            'level',
            lvl,
            'excess mass',
            round(sum(x for x, _ in r) / 30, 3),
            'Y',
            round(sum(y for _, y in r) / 30, 3),
            'bound E[Y]',
            2.0**-dx,
        )
