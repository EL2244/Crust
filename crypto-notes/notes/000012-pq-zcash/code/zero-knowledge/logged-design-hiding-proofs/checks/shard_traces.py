# shard_traces.py: executable traces for the shard rules (emptied nodes, dead-slot cap,
# cover bytes, equal lists from two honest makers).
import numpy as np

rng = np.random.default_rng(7)
# emptied node: a dead ring of C slots at a uniform place of a run of 58-64
for C in range(1, 8):
    tot = e = 0
    for L in range(58, 65):
        for i in range(0, L - C + 1):
            dead = set(range(i, i + C))
            tot += 1
            e += any(all(x in dead for x in range(s, min(s + 4, L))) for s in range(0, L, 4))
    print('C', C, 'share of places that empty a node', round(e / tot, 2))
# cap on dead slots: k notes, each 16 ways, rings of 7, one copy a shard; best block by dropping runs
for k in (1, 2, 3, 4):
    res = []
    for _ in range(300):
        runs = []
        for p, s in enumerate(rng.multinomial(910, [1 / 16] * 16)):
            it = [(rng.random(), 1, 0) for _ in range(s)] + (
                [(rng.random(), 7, 1) for _ in range(k)] if p else [(rng.random(), 1, 0) for _ in range(k)]
            )
            it.sort()
            l = d = 0
            for _, c, x in it:
                if x:
                    d += c
                else:
                    l += c
                if l + d >= 58:
                    runs.append((l, d))
                    l = d = 0
            if l + d:
                runs.append((l, d))
        runs.sort(key=lambda r: (r[1] - r[0] / 8) / max(r[0], 1e-9))
        n = d = 0
        for l, x in runs:
            if d + x <= 16 + (n + l) / 8:
                n += l
                d += x
        res.append(n)
    print('notes', k, 'live groups kept of %d (cap counts slots)' % (910 + k), round(np.mean(res)))
# cover bytes a group for own runs
for C in (8, 16, 17, 64):
    m = C
    nd = lv = 0
    while m > 1:
        m = -(-m // 4)
        nd += m
        lv += 1
    print('ring', C, 'B a group', round((nd * 30.1 + lv * 513) / C + 30.1 / 3 / C + 42 + 3))
# two honest makers, equal first run / whole offer: tick offset U(-a,a), first sight Exp(1)
for r, a in ((0.76, 0.0), (0.76, 1.0), (0.76, 5.0), (1.0, 1.0), (3.0, 1.0)):
    eq = 0
    N = 20000
    for _ in range(N):
        t = rng.uniform(-40, 10, rng.poisson(r * 50))
        o = rng.uniform(-a, a)
        eq += ((t + rng.exponential(1, len(t)) <= 0) == (t + rng.exponential(1, len(t)) <= o)).all()
    print('rate', r, 'offset', a, 'equal lists', eq / N)
# runs of 16 that stay when k notes are each sent 16 ways, under the cap 16 + n/8 on dead slots
for k in (8, 9, 16, 31):
    print('notes', k, 'runs left', max(j for j in range(1, 17) if k * (j - 1) <= 16 + (57 * j + k) // 8))
