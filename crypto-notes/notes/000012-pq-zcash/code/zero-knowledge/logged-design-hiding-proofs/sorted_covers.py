# Sorted covers for the logged design: blocks whose forms are cut into runs of 58 in (band,key) order, with the closer's
# tree over run tops and a byte cap; reports bytes per form, waits, prover and closer work and empty blocks, with ideal
# proofs.
# rule0 is the bytes per form of the same blocks under one tree.
# Assumed inputs: TN seconds a node; a worker proves par nodes side by side, a closer PN nodes and PS parts of its seal.
# Sizes taken as inputs from the logged design: F bytes a form with stubs, NU a node and RT a batch in the log, TOP a
# node's body, S the merged seal in KB by number of forms (its point at 4096 is assumed). The other byte terms and the
# seal's seconds are assumed.
import numpy as np, math
from multiprocessing import Pool

F = 847
NU = 30.1
RT = 513
TN = 0.25
TOP = 232e3
RUN = 58
PN = 8
PS = 4
S = [(1, 21.7), (16, 22.9), (75, 25.3), (910, 38.1), (4096, 60)]
seal = lambda n: 1e3 * float(np.interp(math.log(max(n, 1)), [math.log(a) for a, b in S], [b for a, b in S]))


def tree(m):
    nd = rb = lv = 0
    while m > 1:
        q, r = divmod(m, 4)
        c = q + (1 if r > 1 else 0)
        nd += c
        rb += 1
        lv += 1
        m = q + (1 if r else 0)
    return nd, rb, lv


def rb(s):  # a last run under 4 goes up unwrapped
    if s < 4:
        return 0, s, 0, 0
    a, b, c = tree(s)
    return a * NU + b * RT, 1, a, c


def cover(sz):
    by = tp = 0
    for s in sz:
        x = rb(s)
        by += x[0]
        tp += x[1]
    n = sum(sz)
    k = -(-n // 1700)
    a, b, c = tree(tp)
    return by + a * NU + b * RT + (420 if n < 300 else 0) + 4000 * (k - 1), a, c


def rule0(n):  # one tree over the whole list
    a, b, c = tree(n)
    return a * NU + b * RT + (420 if n < 300 else 0) + 4000 * (-(-n // 1700) - 1)


def split(n):
    return [RUN] * (n // RUN) + ([n % RUN] if n % RUN else [])


def fixed(n, B, rng, T=400):
    return (
        F
        + (
            seal(n)
            + np.mean([cover(sum((split(s) for s in rng.multinomial(n, [1 / B] * B)), []))[0] for _ in range(T)])
        )
        / n
    )


def sim(kw):
    p = dict(lam=12.13, B=16, D=20.0, hold=4.0, par=2, NB=1200, seed=3, memo=0, cap=4e6, bands=1, edge=1, over=1.0)
    p.update(kw)
    rng = np.random.default_rng(p['seed'])
    B = p['B']
    room = int((p['cap'] - 60e3) / (F + p['memo'] + 45))
    P = [np.zeros((0, 4)) for _ in range(B)]  # arrival, key, band, id
    t0 = 0
    by = by0 = N = 0
    work = np.zeros(B)
    up = 0
    emp = 0
    W = {k: [] for k in ('all', 'lo', 'hi')}
    idn = 0
    cw = 0
    cache = [{} for _ in range(B)]
    cut = {}

    def offers(a, allp, t, hold):
        a = a[a[:, 0] <= t - hold]
        if len(a) == 0:
            return []
        # the shard's part of the best 'room' forms of ALL shards (scaled by 'over'), by band, then age
        key = (t, hold)
        if key not in cut:
            z = allp[allp[:, 0] <= t - hold]
            q = int(p['over'] * room)
            cut[key] = np.partition(z[:, 0] - 1e9 * z[:, 1], q)[q] if len(z) > q else 1e18
        a = a[a[:, 0] - 1e9 * a[:, 2] < cut[key]]
        a = a[np.lexsort((a[:, 1], -a[:, 2]))]
        R = []
        for b in (np.unique(a[:, 2]) if p['edge'] else [None]):  # edge=1: a run closes at a band's edge
            z = a if b is None else a[a[:, 2] == b]
            R += [z[i : i + RUN] for i in range(0, len(z), RUN)]
        return R

    for g in rng.exponential(75, p['NB']):
        t1 = t0 + g
        k = rng.poisson(p['lam'] * g)
        x = np.c_[rng.uniform(t0, t1, k), rng.random(k), rng.integers(0, p['bands'], k), idn + np.arange(k)]
        idn += k
        sh = rng.integers(0, B, k)
        for j in range(B):
            P[j] = np.r_[P[j], x[sh == j]]
        allp = np.concatenate([a[:, [0, 2]] for a in P])
        cut.clear()
        ob = []
        for j in range(B):
            D, hold, par = p['D'], p['hold'], p['par']
            t = t0 + 1.0
            L = []
            while t < t1:
                R = offers(P[j], allp, t, hold)
                nd = lv = nw = 0
                new = {}
                for r in R:
                    h = r[:, 3].tobytes()
                    new[h] = 1
                    if h not in cache[j]:
                        y = rb(len(r))
                        nd += y[2]
                        lv = max(lv, y[3])
                        nw += y[1]
                d = nd * TN / par + lv * TN
                work[j] += nd * TN * min(1, (t1 - t) / max(d, 1e-9))
                if t + d < t1:
                    cache[j] = new
                    L.append((t + d + (1.0 if nw else 0), R))
                    up += nw
                t = max(t + D, t + d)
            ob.append(L)
        best = None
        t = min([L[0][0] for L in ob if L], default=t1)
        while t < t1:
            C = [([R for (r, R) in ob[j] if r <= t] or [[]])[-1] for j in range(B)]
            tot = sum(len(r) for R in C for r in R)
            if tot <= room:
                sel = [(j, r) for j, R in enumerate(C) for r in R]
            else:  # highest least band first, then oldest
                cand = sorted(
                    [(-r[:, 2].min(), r[:, 0].mean(), j, i) for j, R in enumerate(C) for i, r in enumerate(R)]
                )
                sel = []
                n = 0
                for _, _, j, i in cand:
                    r = C[j][i]
                    if n + len(r) <= room:
                        sel.append((j, r))
                        n += len(r)
            sz = [len(r) for _, r in sel]
            n = sum(sz)
            cb, a, c = cover(sz)
            d = a * TN / PN + c * TN + (0.3 + 2.6 * n / 910) / PS
            cw += a * TN + 0.3 + 2.6 * n / 910
            if t + d < t1 and n:
                best = (sel, cb, n)
            t += max(d, 5.0)
        if best:
            sel, cb, n = best
            by += cb + seal(n)
            by0 += rule0(n) + seal(n)
            N += n
            for j, r in sel:
                w = t1 - r[:, 0]
                W['all'].append(w)
                W['lo'].append(w[r[:, 2] == 0])
                W['hi'].append(w[r[:, 2] == p['bands'] - 1])
                P[j] = P[j][~np.isin(P[j][:, 3], r[:, 3])]
        else:
            emp += 1
        t0 = t1
    f = lambda k: (lambda z: '%d/%d' % (z.mean(), np.percentile(z, 95)) if len(z) else '-')(
        np.concatenate(W[k]) if W[k] else np.zeros(0)
    )
    return kw, dict(
        bare=round(F + by / N),
        rule0=round(F + by0 / N),
        wait=f('all'),
        lo=f('lo'),
        hi=f('hi'),
        s=round(work.sum() / N, 2),
        cw=round(work.mean() / t0, 2),
        closer=round(cw / t0, 2),
        thin=round((up * TOP + N * (1300 + p['memo'])) * 8 / t0 / 1e6, 2),
        empty=round(emp / p['NB'], 3),
        left=sum(len(a) for a in P),
    )


if __name__ == '__main__':
    rng = np.random.default_rng(0)
    for n in (16, 75, 300, 910, 1500):
        print(n, [(B, round(fixed(n, B, rng))) for B in (1, 4, 16, 64)], 'rule 0', round(F + (seal(n) + rule0(n)) / n))
    # worst lazy cover (shards end on runs of 4, 5 or 17) and hostile cover (runs of 17, dead slots at 145 B each)
    for n, B in ((910, 16), (75, 1), (75, 16)):
        w = 0
        for l in (4, 5, 17):
            k = min(B, n // l)
            rest = n - k * l
            w = max(w, cover([l] * k + split(rest))[0])
        dead = 16 + n // 8
        k = min(B, (n + dead) // 17)
        w2 = cover([17] * k + split(n + dead - 17 * k))[0] + 145 * dead + seal(n + dead) - seal(n)
        print('worst', n, B, round(w / n), round(w2 / n))
    m = dict(memo=1702, NB=900)
    J = [
        dict(D=10.0),
        dict(),
        dict(D=30.0),
        dict(B=4, par=8),
        dict(lam=1, B=1, NB=4000),
        dict(lam=1, B=1, NB=4000, D=10.0),
        dict(m, D=10.0),
        dict(m),
        dict(m, B=4, par=8),
        dict(m, over=1.05),
        dict(m, bands=3),
        dict(m, bands=3, edge=0),
        dict(bands=2),
        dict(bands=3),
        dict(m, bands=3, lam=17.0),
    ]
    # the cut on the best 'room' forms against no cut (over=50.)
    J += [
        dict(memo=1702, NB=500, D=D, over=o, seed=s) for o in (1.0, 50.0) for D in (10.0, 20.0, 30.0) for s in (3, 4)
    ] + [dict(NB=600, D=D, seed=s, over=50.0) for D in (10.0, 30.0) for s in (3, 4, 5)]
    # runs that ignore band edges, a cut at 1.05 room, no hold and short proving rounds
    J += [
        dict(D=3.0, hold=0.0, par=16, NB=400, edge=0, over=1.05),
        dict(D=5.0, hold=0.0, par=8, NB=400, edge=0, over=1.05),
        dict(B=1, par=32, D=10.0, hold=0.0, NB=500, edge=0, over=1.05),
        dict(B=1, par=16, D=20.0, hold=0.0, NB=500, edge=0, over=1.05),
        dict(B=1, par=16, D=30.0, hold=0.0, NB=500, edge=0, over=1.05),
    ]
    with Pool() as q:
        for a, b in q.imap(sim, J):
            print(a, {k: (float(v) if isinstance(v, np.floating) else v) for k, v in b.items()}, flush=True)
