# The ledger bound B(p) term by term for the five sets of sets.json, keel errors, list sizes, covers of 1 to 8 leaf
# nodes.
from math import *
import parameters as par

S = par.sets()


def B(Q, p, s, T=None):
    return par.terms(Q, 4 * (T or Q) + par.TE, **{**{k: s[k] for k in par.KW}, 'p0': p})


for i, s in enumerate(S):
    assert s['A'] >= s['D'] + par.SHAPE[2] and (s['A'], s['L']) == par.J(s['n'], s['D'], s['mu'])
    print(
        'set',
        i + 1,
        'bits',
        round(par.bits(**{k: s[k] for k in par.KW}), 2),
        {k: round(v, 3) for k, v in B(2.0 ** s['lam'], s['p0'], s).items()},
    )
    # log of the honest queries for one part: two grinds and the tags
    hq = round(log2(2 * 2**22 + s['nt']), 1)
    # honest load at 2^37 parts and at the cap of 2^43, then 2^80 queries; time at least 2^64
    for lq in (37 + hq, 43 + hq, 80):
        q = 1
        for _ in range(500):
            q = sum(B(2.0**lq, q, s, 2.0 ** max(lq, 64)).values())
        print('   queries 2^%.1f bound 2^%.1f' % (lq, log2(q)))
    for e in (20, 40):  # work at which the bound, with the best p, is 2^-e
        lo, hi = 30, 130
        for _ in range(40):
            x = (lo + hi) / 2
            if sum(B(2.0**x, 2.0**-e, s).values()) < 2.0**-e:
                lo = x
            else:
                hi = x
        print('   bound 2^-%d at work 2^%.1f' % (e, lo) if lo > 30 else '   bound 2^-%d not reached' % e)
# exact keel error and list sizes
for rt, t, b in ((2, 87, 22), (2, 89, 20), (2, 85, 24), (4, 42, 24), (2, 108, 22), (4, 52, 24)):
    N = 2**25
    D = N >> rt
    A, L = par.J(N, D, 16)
    print(
        'keel rate 2^-%d t %d b %d A/N %.4f L %d error bits %.2f, before grinding %.2f'
        % (rt, t, b, A / N, L, b - t * log2((A - 1) / N), -t * log2((A - 1) / N))
    )
# covers
for i, s in enumerate(S):
    for n in (128, 1024, 4096):
        lf = par.leaf(s, n)
        for ch in (1, 2, 4, 8):
            c = par.cover(s, lf, ch)
            g = par.gross(s, n, ch)
            print(
                'set',
                i + 1,
                'n',
                n,
                'children',
                ch,
                'keel',
                c['keel'][:3],
                'rounds',
                c['rl'],
                c['rw'],
                'digests',
                c['dig'],
                'levels',
                c['levels'],
                'calls in',
                round(c['calls']),
                'own',
                round(c['check']),
                'body kB',
                round(c['body'] / 1e3),
                's',
                round(c['sec'], 1),
                'bytes',
                par.span(g),
                'body per transaction',
                round(c['body'] / ch / n),
                'relayed',
                par.span(g, -c['body'] / ch / n),
            )
