# ranked tree (Theorem 5), toy run: r=1..3, modes N/g; adversary drops at random or keeps public buckets; mut names the
# rule left out
import random, collections

R = random.Random(5)


def trial(r, q, d, Q, kap, mut, mode):
    G = q * d ** (r - 1)
    lv = [G] + [G // d**i for i in range(1, r)]
    perm = [list(range(lv[i - 1])) for i in range(1, r)]
    if mut != 'public':
        for p in perm:
            R.shuffle(p)
    runs = []
    seen = set()
    for _ in range(Q):
        n = R.randrange(G)
        w = R.random()
        if mode == 'g':
            w = R.randrange(d)
            if (n, w) in seen:
                continue  # write-once name: equal draws conflict
            seen.add((n, w))
        runs.append([n, w, ()])
    keep = R.choice([1, 0.5, 0.1])
    runs = [u for u in runs if R.random() < keep]
    tab = collections.defaultdict(list)
    for u in runs:
        tab[u[0]].append(u[1])
    for u in runs:
        u[2] = (sum(x < u[1] for x in tab[u[0]]),)
    caps = [4 * len(tab[R.randrange(G)]) + kap]
    names = []
    for i in range(1, r):
        # A sees level-1 buckets (mode N) and assumes the identity map
        if R.random() < 0.5:
            tgt = R.randrange(lv[i])
            runs = [u for u in runs if (u[3] if len(u) > 3 else u[0]) // d**i == tgt] or runs
        else:
            runs = [u for u in runs if R.random() < keep]
        t = collections.defaultdict(list)
        for u in runs:
            if len(u) == 3:
                u.append(u[0])
            p = perm[i - 1][u[0]]
            u[0], u[1] = p // d, p % d
            h = u[2] if mut != 'nohist' else ()
            names.append((i, u[0], u[1], h))
            t[(u[0], h)].append(u[1])
        for u in runs:
            h = u[2] if mut != 'nohist' else ()
            u[2] = u[2] + (sum(x < u[1] for x in t[(u[0], h)]),)
        s = R.randrange(lv[i])
        caps.append(4 * max([len(v) for (n, h), v in t.items() if n == s] + [0]) + kap)
    if mut == 'nosample':
        caps = [kap] * r
    names += [('item', u[0], u[2]) for u in runs]
    rep = len(names) != len(set(names))
    miss = any(a >= c for u in runs for a, c in zip(u[2], caps))
    return rep, miss


for mut in ['none', 'public', 'nohist', 'nosample']:
    rp = ms = n = 0
    for r, q, d in [(1, 60, 60), (2, 40, 40), (3, 6, 40)]:
        for mode in 'Ng':
            for Q in [2, 30, 600, 4000]:
                for _ in range(60):
                    a, b = trial(r, q, d, Q, 24, mut, mode)
                    rp += a
                    ms += b
                    n += 1
    print(mut, 'runs', n, 'repeat', rp, 'miss', ms)
