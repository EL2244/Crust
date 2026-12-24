# exact toy of flags: naming moment with and without flags, ask-step moment, posterior ratio
import random, itertools, math

random.seed(2)


# world given key: types t in {0,1}^r (random prior), tag_i=H(u_i) if member else junk with random bias; p1=(key,tags)
# caught; closure asks slots; p2=types
def run(r, S, x0, al):
    T = list(itertools.product((0, 1), repeat=r))
    pr = [random.random() ** 3 + 1e-3 for _ in T]
    z = sum(pr)
    pr = {t: p / z for t, p in zip(T, pr)}
    u = 1 / S  # by symmetry all tags are 0; P(tags|t)=u^r
    order = list(range(r))
    random.shuffle(order)
    read = [i for i in range(r) if random.random() < 0.7]
    # true world: read slots non-member and match; other tags sit in x
    t0 = tuple(0 if i in read else random.randint(0, 1) for i in range(r))
    mom = 0
    mii = 0
    worst = 0

    def rec(k, post, pm, pt, h):
        # post: posterior on t; pm: marginal prob of view; pt: prob of view in world t0 with read slots forced to match
        nonlocal mom, mii, worst
        if k == r:
            mii += pm * 2 ** (al * h)
            for t in T:
                # ref: prior u^|Q-L| relative to view after p1
                if post[t] > 0:
                    worst = max(worst, post[t] / (2**h * pr[t] * S ** sum(t)))
            if pt > 0:
                mom += pt * pr[t0] / post[t0]
            return
        i = order[k]
        w = sum(post[t] for t in T if t[i])
        # mismatch
        if w < 1:
            x = 1 - w
            rec(
                k + 1,
                {t: (0 if t[i] else post[t] / x) for t in T},
                pm * (1 - u) * x,
                pt * (0 if (i in read or t0[i]) else 1 - u),
                h - math.log2(x),
            )
        x = 1 - w + w * S
        fl = max(0, (x - x0) / (x - 1 + w)) if w > 0 else 0
        a = 1 if (i in read or t0[i]) else u
        m = min(x, x0)
        rec(
            k + 1,
            {t: post[t] * (S * (1 - fl) if t[i] else 1) / m for t in T},
            pm * u * m,
            pt * a * ((1 - fl) if t0[i] else 1),
            h - math.log2(m),
        )
        if fl > 0:
            rec(
                k + 1,
                {t: (post[t] / w if t[i] else 0) for t in T},
                pm * u * (x - x0),
                pt * a * (fl if t0[i] else 0),
                h - math.log2(x - 1 + w),
            )

    rec(0, dict(pr), 1, 1, 0)
    return mom, len(read), mii, worst


for x0, al in ((1e9, 0.5), (3, 0.5), (2.385, 0.5), (2.107, 0.25), (2.004, 0.1), (1.3, 0.5), (1.1, 0.1)):
    A = B = C = D = 0
    for it in range(1500):
        m, n, mii, w = run(random.randint(1, 4), random.choice((2, 3, 4, 8, 64)), x0, al)
        A = max(A, m)
        B = max(B, m / min(x0, 1e9) ** n if x0 < 1e8 else m / 3**n)
        C = max(C, mii)
        D = max(D, w)
    print(
        x0,
        al,
        'max moment',
        round(A, 2),
        'ratio to x0^|U| (3^|U| if no flags)',
        round(B, 4),
        'ask-step moment',
        round(C, 5),
        'post/(2^h ref)',
        round(D, 4),
    )
# exact naming sum of the advice bound, discrete Mst steps, J iid forced, unforced catch prob e; target never dies;
# weight forced 1, unforced e => sum over F
for Mst, J, e in ((40, 3, 0.017), (60, 2, 0.0115)):
    worst = 0
    for it in range(200):
        ft = sorted(random.sample(range(Mst), J))
        for j in range(1, J + 1):
            s = 0
            for uu in range(j + 1):
                nxt = ft[j - uu] if j - uu < J else Mst
                s += math.comb(nxt - (j - uu), uu) * e**uu
            worst = max(worst, s)
    print('naming sum', worst, math.exp(Mst * e))
