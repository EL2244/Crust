# blocks as ticks with a cap of K successor classes a round and block (largest first); a post left out for 3 blocks
# restarts. Toy.
import random, statistics as st
from collections import Counter


def sim(al, lo, hi, K, n=300, nb=600, seed=2, orph=0.02):
    R = random.Random(seed)
    t = 0
    live = []
    done = []
    void = 0
    C = []
    for h in range(nb):
        g = R.expovariate(1 / 75)
        t += g
        bad = R.random() < al
        o = R.random() < orph
        for _ in range(max(1, int(n * g / 75))):
            b = t - R.random() * g
            live.append([b, 0, (), b, 0])
        if o:
            continue
        rdy = [p for p in live if p[3] <= t and (not bad or R.random() < 0.5)]
        cnt = Counter((p[1], p[2]) for p in rdy)
        ok = set()
        for r in range(9):
            ok |= {k for k, _ in Counter({k: v for k, v in cnt.items() if k[0] == r}).most_common(K)}
        fin = set()
        gone = set()
        for p in rdy:
            if (p[1], p[2]) in ok:
                p[1] += 1
                p[2] += (h,)
                p[3] = t + R.uniform(lo, hi)
                p[4] = 0
                if p[1] == 9:
                    done.append((t - p[0]) / 60)
                    fin.add(p[2])
                    gone.add(id(p))
            else:
                p[4] += 1
                if p[4] >= 3:
                    p[1] = 0
                    p[2] = ()
                    p[4] = 0
                    void += 1
        live = [p for p in live if id(p) not in gone]
        C.append(len(fin))
    done.sort()
    m = st.mean(C)
    return dict(
        med=round(done[len(done) // 2], 1),
        p95=round(done[int(0.95 * len(done))], 1),
        restarts=round(void / len(done), 3),
        cohorts=round(m, 1),
    )


for K in (2, 4, 8, 16):
    for al in (0, 0.1, 0.3):
        print('K', K, 'split share', al, [sim(al, lo, hi, K) for lo, hi in ((2, 6), (5, 20))])
