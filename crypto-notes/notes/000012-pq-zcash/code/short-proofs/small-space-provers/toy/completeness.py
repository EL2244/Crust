# completeness; sampled messages equal their query, tape messages their one-way pass; argument: list of (configuration,
# tuned, tape, sampling rate)
from tuned import *
from ast import literal_eval
import random, sys, collections

per, FG, c0 = findF()
for cfg, tuned, H_, q in literal_eval(sys.argv[1]):
    random.seed(4)
    m = cfg[0] * cfg[1]
    tape = [[random.randrange(2), random.randrange(2)] for _ in range(1 << m)] if H_ else None
    P = PT(*cfg, tapeG(m) if H_ else FG, tuned, tape)
    c = [0] * P.s if H_ else c0
    S = Seg(P, m, c)
    tr = S.tr
    tp = TunedTP(P, m, tr)
    th = [(random.randrange(65536), random.randrange(65536)) for _ in range(m)]
    G = [(th, cmb(tens(th), sum((tr[t] + tr[t + 1] for t in range(1 << m)), []), 2 * P.s))]
    st = collections.Counter()

    def pr(d):
        a = tp(d)
        if d['t'] == 'tape':
            assert a == tape_pass(P, d, c)
            st['tape pass equal'] += 1
        elif d['tab']['src'][0] != 'u' and random.random() < q:
            Q_ = qof(P, d, m)
            assert a == S.ans(Q_), (d['t'], d['tab']['src'])
            st['query equal'] += 1
            st['depth'] = max(st['depth'], Q_.dl)
        return a

    cx = Ctx(P, b'a')
    ok, rd = drive_rounds(cx, RootT(cx, c, tr[-1], G, tape), pr)
    print(
        cfg,
        'tuned',
        tuned,
        'tape',
        H_,
        ok,
        cx.why,
        'msgs',
        len(rd),
        'elements',
        sum(len(u[0]) for u in rd),
        'largest',
        max(len(u[0]) for u in rd),
        {k: v for k, v in cx.st.items() if v},
        dict(st),
        'last pos',
        H_ and sum(tr[-1][k] << b for b, k in enumerate(P.pos)),
        flush=True,
    )
