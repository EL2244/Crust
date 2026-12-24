# exact toy of the budget lemma: moment bound and guessing ratio after opening steps; random adaptive digest; 8 names,
# sigma=1
import itertools, random, math, collections

L2 = math.log2


def wa(i, a):
    return 0 if i <= 0 else L2(a + (1 - a) * 2**i) / a - (1 - a) * i / a


worst = 0
worstL = 0
n = 0
for seed in range(300):
    R = random.Random(seed)
    nS = 6
    tab = {}

    def nxt(S, ys, used):
        k = (S, ys)
        if k not in tab:
            tab[k] = R.choice([p for p in range(8) if p not in used])
        return tab[k]

    dg = {}
    W = []  # (S,pts,ys,d,prior)
    for S in range(nS):
        for ys in itertools.product((0, 1), repeat=3):
            pts = []
            for i in range(3):
                pts.append(nxt(S, ys[:i], pts))
            d = dg.setdefault((S, ys), (ys[2] * 2 + (ys[1] if R.random() < 0.7 else R.randrange(2))))
            W.append((S, tuple(pts), ys, d))
    a = R.choice((0.2, 0.4, 0.6))
    kap = R.choice((0.3, 1, 2))
    pd = 0.25

    # view: dict w->mass P(W,c)/u^|L| = prior u^|Q-L| Lik ; also Lik/Pi per w
    def iotas(view, Lset):
        mar = collections.Counter()
        for w, (ms, _) in view.items():
            for i in range(4):
                mar[(w[0], w[2][:i])] += ms
        return {
            w: {
                w[1][i]: L2(2 * mar[(w[0], w[2][: i + 1])] / mar[(w[0], w[2][:i])])
                for i in range(3)
                if w[1][i] not in Lset
            }
            for w in view
        }

    # (view,L,public prob*u^|L|)
    views = [({w: (1 / nS / 8, 4.0) for w in W if w[3] == d}, {}, 1.0) for d in range(4)]
    for step in range(3):
        mom = 0
        tot = 0
        guess = 0
        B = 0
        for v, Ls, pp in views:
            if not v:
                continue
            io = iotas(v, Ls)
            bs = collections.Counter()
            for w, (ms, r) in v.items():
                mom += pp * ms * 2 ** (a * (sum(wa(x, a) for x in io[w].values()) - L2(r)))
                tot += pp * ms
                bs[w[0]] += pp * ms / r
            guess += max(bs.values())
        assert abs(tot - 1) < 1e-9
        worst = max(worst, mom)
        worstL = max(worstL, guess * nS)
        n += 1
        if step == 2:
            break
        nv = []
        for v, Ls, pp in views:
            if not v:
                continue
            io = iotas(v, Ls)
            for kv in range(1, 8):  # kernel vector of onto linear h: s=1
                out = collections.defaultdict(dict)
                for w, (ms, r) in v.items():
                    ww = {p: wa(x, a) for p, x in io[w].items()}
                    den = max(sum(ww.values()), kap)
                    col = any(p ^ kv in w[1] for p in w[1])
                    rest = 1
                    if not col:
                        for p, x in ww.items():
                            if x > 0:
                                out[min(p, p ^ kv)][w] = (ms * x / den, r * x / den / ((1 - pd) / 4))
                                rest -= x / den
                    if rest > 1e-12:
                        out[None][w] = (ms * rest, r * rest / pd)
                for o, vv in out.items():
                    ask = [] if o is None else [p for p in (o, o ^ kv) if p not in Ls]
                    for ans in itertools.product((0, 1), repeat=len(ask)):
                        x = {}
                        for w, (ms, r) in vv.items():
                            f = 1
                            for p, y in zip(ask, ans):
                                if p in w[1]:
                                    f *= 2 * (w[2][w[1].index(p)] == y)
                            if f:
                                x[w] = (ms * f, r)
                        nv.append((x, {**Ls, **dict(zip(ask, ans))}, pp / 7 / 2 ** len(ask)))
        views = nv
print('stages checked', n, 'max moment (<=1)', worst, 'max ratio E[Pi/Lik;S guessed]*|S| (<=1)', worstL)
