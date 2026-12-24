import random

# Toy of the non-adaptive PCP: random segment family, greedy reduction maximising shared slots; win against 3*repeats/q.
rng = random.Random(9)
q = 24
l = 24 * 4000
Tn = 60000
S = [[rng.randrange(l // q) for _ in range(q)] for _ in range(Tn)]
idx = {}
for c, s in enumerate(S):
    for j, v in enumerate(s):
        idx.setdefault((j, v), []).append(c)
for N in [2, 4, 8, 12]:
    win = 0
    R = 3000
    sh = 0
    for _ in range(R):
        called = []
        seen = {}
        dev = {}
        w = 0
        for n in range(N):
            if not called:
                c = rng.randrange(Tn)
            else:
                cnt = {}
                for k, cs in seen.items():
                    if len(cs) == 1:
                        for d in idx[k]:
                            if d not in dev:
                                cnt[d] = cnt.get(d, 0) + 1
                c = max(cnt, key=cnt.get) if cnt else rng.randrange(Tn)
            dev[c] = rng.randrange(q)
            called.append(c)
            for j, v in enumerate(S[c]):
                k = (j, v)
                if k in seen:
                    sh += 1
                    if dev[c] == j or any(dev[d] == j for d in seen[k]):
                        w = 1
                seen.setdefault(k, []).append(c)
            if w:
                break
        win += w
    print('calls', N, 'win', round(win / R, 3), 'repeats', round(sh / R, 2), '3*repeats/q', round(3 * sh / R / q, 3))
