"""Honest runs of the sets named as arguments, or of all eight. With the argument 'time', single-core times."""
import sys, time
from edge import *


def value(pp, *parts):
    if pp.p:
        return (words(pp.digits, 'value', *parts) % np.uint64(pp.p)).astype(np.int64)
    return int(words(1, 'value', *parts)[0])


def acc_mass(pp, draws):
    """Share of draws from the public law of (e, w), t at a time, that pass the acceptance test."""
    t, k, d, hits = pp.t, pp.k, pp.d, 0
    for i in range(draws):
        u = unit(t * (3 + pp.l) * pp.n, 'chi', pp.row, i).reshape(t, -1, d)
        x = np.rint(pp.s1 * ndtri(u[:, :2 * k]))
        eps = np.floor(u[:, 2 * k:3 * k] * pp.P) - pp.P // 2
        hits += pp.acc(x[:, :k] + eps, np.concatenate([x[:, k:], centred_gaussian(pp.s2, u[:, 3 * k:])], axis=1))
    return hits / draws


def bx_mass(pp, draws):
    """Share of the vectors x of Lemma C5 with norm at most B_x."""
    bits = (np.unpackbits(words(pp.mp * pp.d // 32, 'x', pp.row, i).view(np.uint8)).astype(int) for i in range(draws))
    return np.mean([pp.norms((b[::2] - b[1::2])[None])[0] <= pp.Bx for b in bits])


timed = 'time' in sys.argv
unknown = set(sys.argv[1:]) - set(ROWS) - {'time'}
if unknown:
    sys.exit('no such set: ' + ' '.join(sorted(unknown)))
edges = 20 if timed else 200
for row in [a for a in sys.argv[1:] if a in ROWS] or ROWS:
    pp = Params(row)
    t0 = time.perf_counter()
    keys = [Key(pp, 'seed', i) for i in range(4)]
    tk = (time.perf_counter() - t0) / 4
    ok = exact = passes = drawn = te = tr = 0
    res, size, pre = [], [], []
    for i in range(edges):
        a, b = keys[i % 4], keys[(i + 1 + i // 4 % 3) % 4]
        ra, rb, seen = value(pp, i, 0), value(pp, i, 1), []
        t0 = time.perf_counter()
        ea, eb = edge(a, b.pk, i, ra, seen), edge(b, a.pk, i, rb)
        t1 = time.perf_counter()
        ok += np.all(rec(pp, i, a.pk.dig, ea[0], b.pk.dig, eb[0]) == pp.add(ra, rb))
        te, tr = te + t1 - t0, tr + time.perf_counter() - t1
        res.append(pp.centre(combine(pp, i, a.pk.dig, ea[0], b.pk.dig, eb[0]) - pp.enc(pp.add(ra, rb))[0]))
        size += [len(ea[0]), len(eb[0])]
        passes, drawn = passes + ea[1] + eb[1], drawn + ea[2] + eb[2]
        for y, e, w in seen:
            exact += not ((e + pp.mul(a.pk.f, w) - y) % pp.q).any()
            Tz = pp.ifft(np.einsum('ijd,jd->id', a.fT[pp.k:], pp.fft(w[pp.k:])))
            pre.append([e.std(), w[:pp.k].std(), w[pp.k:].std(), np.corrcoef(Tz.ravel(), w[:pp.k].ravel())[0, 1]])
    if timed:
        print(row, 'key %.2f s, pass %.1f ms, end %.0f ms (%.2f passes), Rec %.1f ms'
              % (tk, 1e3 * te / passes, 500 * te / edges, passes / edges / 2, 1e3 * tr / edges), flush=True)
        continue
    pre = np.array(pre)
    print(row)
    print('  decoded %d of %d; q/noise %.2f, predicted %.2f; bytes mean %.0f max %d, counted %.0f'
          % (ok, edges, pp.q / np.std(res), pp.q / pp.noise()[2], np.mean(size), max(size), sum(pp.message_bytes())))
    print('  passes per end %.2f; 1/Pr[no abort] %.2f, M_r of the keys %s; Pr[Acc] %.2f'
          % (passes / edges / 2, passes / drawn, ' '.join('%.2f' % k.Mr for k in keys), 2 * edges / drawn))
    print('  mass of Acc %.2f in 10000 draws, mass below Bx %.2f in 4000' % (acc_mass(pp, 10000), bx_mass(pp, 4000)))
    print('  preimages exact %d of %d; deviations over expected: e %.4f x2 %.4f z %.4f; correlation of x2 with Tz %.4f +- %.4f'
          % (exact, len(pre), pre[:, 0].mean() / sqrt(pp.s1 ** 2 + pp.P ** 2 / 12), pre[:, 1].mean() / pp.s1,
             pre[:, 2].mean() / pp.s2, pre[:, 3].mean(), pre[:, 3].std() / sqrt(len(pre))), flush=True)
