"""stats.py SIM FILE...: rates and correlations of the runs in FILE (or of SIM alone), against the simulation SIM."""
import sys, json, collections, itertools, numpy as np
from scipy import stats as st
k, ns, lo, hi, sh, ncell = 3, 2, 2657569003, 9000416779, 27, 121      # k: the places of a full list
def load(files):
    B, L, short = {}, [], collections.Counter()
    for f in files:
        for line in open(f):
            r = json.loads(line)
            if r['kind'] == 'batch':
                t = r.get('valid') or list(range(len(r['y']))); y = np.array(r['y'], float).reshape(len(t), ns); c = np.array(r['cell']).reshape(len(t), ns)
                B[r['key'], r['batch']] = {u: (y[i], c[i]) for i, u in enumerate(t)}
            if r['kind'] != 'phase': continue
            short['phases'] += 1; short['signed'] += r.get('sig', 0) == 1
            if 'b' not in r: short['no bits'] += 1; continue
            b = np.array(r['b']).reshape(-1, ns); assert set(r['b']) <= {0, 1}; r['a'] = (b[:, 0] != b[:, 1]).astype(int); r['B'] = b
            first = next((j for j, x in enumerate(r['a']) if x), k); short['release is not the first 1'] += first != r['pos']
            if 'chal' in r and first < k: short['wrong challenge'] += r['chal'] != 2 * first + b[first, 1]
            short['refused'] += first < k and r.get('sig', 1) == 0
            if len(b) == k: L.append(r)
            else: short['short'] += 1; short['short positions'] += len(b); short['short ones'] += r['a'].sum()
    return B, L, short
def pairs(groups, x, m, v):
    """mean product of centred values over the pairs inside groups, as a correlation, and its z"""
    s = n = 0
    for g in groups:
        d = x[g] - m; s += (d.sum() ** 2 - (d ** 2).sum()) / 2; n += len(g) * (len(g) - 1) // 2
    return '%+.4f (z %+.1f, %d pairs)' % (s / n / v, s / v / n ** .5, n) if n else '-'
def by(keys):
    d = collections.defaultdict(list)
    for i, x in enumerate(keys): d[x].append(i)
    return d
def chi(keys, a, p, show=False):
    d = by(keys); x = sum((a[g].sum() - p * len(g)) ** 2 / (len(g) * p * (1 - p)) for g in d.values())
    return ('%s; ' % ' '.join('%s:%.3f' % (u, a[g].mean()) for u, g in sorted(d.items())) if show else '') + 'chi2 %.1f on %d, p %.3f' % (x, len(d), st.chi2.sf(x, len(d)))
def flat(B, L):
    a = np.concatenate([r['a'] for r in L]); s = np.array([r['shift'] for r in L], float).reshape(-1, ns); y = np.array([B[r['key'], r['batch']][t][0] for r in L for t in r['t']])
    ids = [(r['key'], r['batch'], r['codes'][-1], j, r['t'][j], r['codes'][j]) for r in L for j in range(k)]; return a, s, y, ids
Bs, Ls, _ = load(sys.argv[1:2]); As, Ss, Ys, ids = flat(Bs, Ls); p = float(As.mean()); e0 = np.mean([r['a'].sum() == 0 for r in Ls]); allY = np.array([v[0] for b in Bs.values() for v in b.values()])
ref = np.sort(allY[:, 0]); cdf = lambda y: (np.searchsorted(ref, y, 'left') + np.searchsorted(ref, y, 'right')) / (2 * len(ref))
pool = allY[np.random.default_rng(0).permutation(len(allY))[:200000]]
def given(s):
    """acceptance of each place given its shifts, over the noise of the simulation"""
    o = []
    for x in s[:3000]: z = pool[:40000] + x; b = (pool[:40000] >= 0) & (z >= lo + 2 ** sh - 1) & (z < hi); o.append((b[:, 0] != b[:, 1]).mean())
    return np.array(o)
def report(B, L, short, real):
    a, s, y, ids = flat(B, L); n, kap = len(L), L[0]['kap']; ones = np.array([r['a'].sum() for r in L]); e = int((ones == 0).sum()); ci = st.binomtest(e, n).proportion_ci(.95)
    print('keys %d, batches %d, full lists %d; %s' % (len({i[0] for i in ids}), len(B), n, {u: int(v) for u, v in short.items()}))
    print('accept %d of %d = %.4f +- %.4f (model %.4f, p %.3f)' % (a.sum(), len(a), a.mean(), (p * (1 - p) / len(a)) ** .5, p, st.binomtest(int(a.sum()), len(a), p).pvalue))
    print('empty lists %d of %d = %.4f, 95%% %.4f to %.4f (simulation %.4f, (1 - p)^%d = %.4f, expected %.1f, p %.3f)' % (e, n, e / n, ci.low, ci.high, e0, k, (1 - p) ** k, n * (1 - p) ** k, st.binomtest(e, n, (1 - p) ** k).pvalue))
    h = np.bincount(ones, minlength=k + 1); x = n * st.binom.pmf(range(k + 1), k, p); print('lists by number of ones', h.tolist(), 'expected', np.round(x, 1).tolist(), 'p %.3f' % st.chi2.sf(((h - x) ** 2 / x).sum(), k))
    g = given(s); print('shifts: mean %.4g sd %.4g (simulation %.4g, %.4g), KS p %.3f; acceptance given the shifts %.4f, sd %.4f' % (s.mean(), s.std(), Ss.mean(), Ss.std(), st.ks_2samp(s.ravel(), Ss.ravel()).pvalue, g.mean(), g.std()))
    Bb = np.concatenate([r['B'] for r in L]); Br = np.concatenate([r['B'] for r in Ls]); print('sides (B0, B1) = 00, 01, 10, 11:', np.round(np.bincount(2 * Bb[:, 0] + Bb[:, 1], minlength=4) / len(Bb), 4), 'simulation', np.round(np.bincount(2 * Br[:, 0] + Br[:, 1], minlength=4) / len(Br), 4))
    u = cdf(y[:, 0]); um, uv = cdf(Ys[:, 0]).mean(), cdf(Ys[:, 0]).var(); z = s[:, 0]
    for name, key in (('list', lambda i: i[:3]), ('coin', lambda i: (i[0], i[1], i[4] // kap)), ('nonce', lambda i: (i[0], i[1], i[5] % 32)), ('batch', lambda i: i[:2]), ('key', lambda i: i[0])):
        G = list(by(map(key, ids)).values()); print('pairs in one %s: b %s; rank of noise %s; shift %s; square of shift %s' % (name, pairs(G, a, p, p * (1 - p)), pairs(G, u, um, uv), pairs(G, z, Ss[:, 0].mean(), Ss[:, 0].var()), pairs(G, z ** 2, (Ss[:, 0] ** 2).mean(), (Ss[:, 0] ** 2).var())))
    print('by position', chi([i[3] for i in ids], a, p, 1)); print('by slot', chi([i[4] % kap for i in ids], a, p, 1)); print('by returns', chi([min(i[5] // 32, 3) for i in ids], a, p, 1))
    print('by coin number', chi([i[4] // kap for i in ids], a, p)); print('by batch', chi([i[:2] for i in ids], a, p)); print('by key', chi([str(i[0])[-2:] if real else i[0] for i in ids], a, p, real))
    ek = by([r['key'] for r in L])
    if real: print('empty lists by key', ' '.join('%d/%d' % ((ones[g] == 0).sum(), len(g)) for g in ek.values()))
    if not real: m = np.array([z[x].std() for x in by([i[0] for i in ids]).values()]); print('sd of the shift by key: %.4g to %.4g' % (m.min(), m.max()))
    T = [(kb, t, v) for kb, b in B.items() for t, v in b.items()]; ay = np.array([v[0] for _, _, v in T]); ac = np.array([v[1] for _, _, v in T]); au = cdf(ay[:, 0])
    print('all %d kits: void %d of %d;' % (len(T), 80 * len(B) - len(T), 80 * len(B)), ' '.join('side %d live %.4f (simulation %.4f), noise KS p %.3f, by slot %s;' % (d, (ay[:, d] >= 0).mean(), (allY[:, d] >= 0).mean(), st.ks_2samp(ay[ay[:, d] >= 0, d], ref[ref >= 0]).pvalue,
        ' '.join('%.2f' % st.ks_2samp([v[0][d] for _, t, v in T if t % kap == h and v[0][d] >= 0], ref[ref >= 0]).pvalue for h in range(kap))) for d in range(ns)))
    c = ac[(ac >= 0) & (ac < ncell)]; print('  cells uniform p %.3f; rank of noise in one coin %s, neighbours %s, one slot of a batch %s; cells in one coin %s' % (st.chisquare(np.bincount(c, minlength=ncell)).pvalue,
        pairs(by([(kb, t // kap) for kb, t, _ in T]).values(), au, um, uv), '%+.4f (z %+.1f)' % (lambda r: (r, r * len(au) ** .5))(np.corrcoef(au[1:], au[:-1])[0, 1]), pairs(by([(kb, t % kap) for kb, t, _ in T]).values(), au, um, uv),
        pairs(by([(kb, t // kap) for kb, t, v in T]).values(), ac[:, 0].astype(float), np.mean([v[1][0] for b in Bs.values() for v in b.values()]), np.var([v[1][0] for b in Bs.values() for v in b.values()]))))
if len(sys.argv) > 2: report(*load(sys.argv[2:]), True)
else: report(Bs, Ls, _, False)
