import random

# Toy of the PCP of Theorem 3: P target cells, challenges and keys in F_{P^2}; a greedy reduction picks challenges
# that complete key sets or repeat a known target.
P = 31


def mul(a, b):  # F_P[i], i^2=-1 (P%4==3)
    return ((a[0] * b[0] - a[1] * b[1]) % P, (a[0] * b[1] + a[1] * b[0]) % P)


coins = [(a, b) for a in range(P) for b in range(P) if (a, b) != (0, 0)]
rng = random.Random(3)
for l0, k in [(400, 4), (150, 4), (60, 3)]:
    S = {c: frozenset(rng.randrange(l0) for _ in range(k)) for c in coins}
    for N in [2, 4, 6]:
        win = 0
        pairs = 0
        R = 1500
        for _ in range(R):
            z = {u: (rng.randrange(P), rng.randrange(P)) for u in range(l0)}

            def ad(c):
                s = (sum(z[u][0] for u in S[c]) % P, sum(z[u][1] for u in S[c]) % P)
                return mul(c, s)[0]

            known = set()
            called = {}
            w = 0
            for n in range(N):
                clo = [c for c in coins if S[c] <= known and c not in called]
                pick = None
                for c in clo:
                    if ad(c) in called.values():
                        pick = c
                if pick is None and N - n >= 2:
                    seen = {}
                    for c in clo:
                        if ad(c) in seen:
                            pick = c
                        seen[ad(c)] = c
                if pick is None:
                    cand = [c for c in coins if not S[c] <= known]
                    near = {}
                    for c in cand:
                        m = S[c] - known
                        if len(m) == 1:
                            near[next(iter(m))] = near.get(next(iter(m)), 0) + 1
                    smp = rng.sample(cand, 60)
                    pick = max(smp, key=lambda c: sum(near.get(u, 0) for u in S[c]))
                a = ad(pick)
                if a in called.values():
                    w = 1
                called[pick] = a
                known |= S[pick]
                if w:
                    break
            m = sum(1 for c in coins if S[c] <= known)
            pairs += m * (m - 1) / 2
            win += w
        print(
            'l0',
            l0,
            'keys',
            k,
            'calls',
            N,
            'win',
            round(win / R, 4),
            'E pairs/l1',
            round(pairs / R / P, 4),
            'plain',
            round(N * (N - 1) / 2 / P, 4),
        )
