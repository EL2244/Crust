# blocks as ticks: ideal work model, exp(75 s) blocks, 9 inclusions a step (8 rounds + closing). Toy.
import random, statistics as st


def sim(al, lo, hi, mode, orph=0.0, n=400, nb=1500, seed=1):
    # al: share of blocks that omit all posts ('omit') or split them at random ('split'); a post enters the next block
    # or restarts ('next'), or enters any later one ('any'); reply delay U(lo,hi) s
    R = random.Random(seed)
    t = 0
    live = []
    done = []
    void = 0
    classes = []
    sing = 0
    for h in range(nb):
        g = R.expovariate(1 / 75)
        t += g
        bad = R.random() < al
        o = R.random() < orph
        # born, round, history, ready
        new = [[t - R.random() * g, 0, (), None] for _ in range(max(1, int(n * g / 75)))]
        for p in new:
            p[3] = p[0]
        live += new
        fin = {}
        keep = []
        for p in live:
            inc = p[3] <= t and not o and (not bad or (mode[1] == 'split' and R.random() < 0.5))
            if inc:
                p[1] += 1
                p[2] += (h,)
                p[3] = t + R.uniform(lo, hi)
                if p[1] == 9:
                    done.append((t - p[0]) / 60)
                    fin[p[2]] = fin.get(p[2], 0) + 1
                    continue
            elif mode[0] == 'next' and p[1] > 0 and not o:
                p[1] = 0
                p[2] = ()
                void += 1
                p[3] = t + R.uniform(lo, hi)
            keep.append(p)
        live = keep
        classes.append(len(fin))
        sing += sum(1 for v in fin.values() if v == 1)
        if len(live) > 60 * n:
            return 'collapse'
    done.sort()
    return dict(
        med=round(done[len(done) // 2], 1),
        p95=round(done[int(0.95 * len(done))], 1),
        restarts=round(void / len(done), 2),
        cohorts=round(st.mean(classes), 1),
        mx=max(classes),
        alone=round(sing / len(done), 4),
    )


for mode in (('next', 'omit'), ('any', 'omit'), ('any', 'split')):
    for al in (0, 0.1, 0.3):
        for lo, hi in ((2, 6), (5, 20)):
            print(mode, al, (lo, hi), sim(al, lo, hi, mode, 0.02, n=150, nb=700))
