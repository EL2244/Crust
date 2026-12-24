"""folds.py OUT [small] [rows] [second]: the procedures of the check at the borders of their contracts, against Python integers and the folds of ref/moulin.py (OUT/lib.so)."""
import sys, os, random, collections
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H + '/..', H + '/../../ref']
from cproc import Lib, P; import numpy as np, moulin, num
L = Lib(sys.argv[1]); R = random.Random(9); G = np.random.default_rng(9); N = collections.Counter(); bad = 0; part = lambda x: len(sys.argv) == 2 or x in sys.argv
A = lambda v, t=np.uint64: np.array(v, dtype=t).reshape(-1); S = 2**44 % P; SI = pow(S, -1, P); up = lambda v: [int(x) * S % P for x in v]; I = lambda v: [int(x) for x in v]
def t(name, sc, arrs, *outs, res=None):
    """outs: (number of the array, expected values from its start)"""
    global bad
    r = L.proc(name, sc, arrs); N[name] += 1
    if res is not None and r != res or any(not np.array_equal(arrs[k][:len(e)], A(e, arrs[k].dtype)) for k, e in outs): bad += 1; print('BAD', name, sc, flush=True)
def emul(a, b):
    r = [0] * 12
    for i in range(12):
        for j in range(12): r[(i + j) % 12] += int(a[i]) * int(b[j]) * (17 if i + j >= 12 else 1)
    return [x % P for x in r]
def epow(a, e):
    r = [1] + [0] * 11
    for b in bin(e)[2:]: r = emul(r, r); r = emul(r, a) if b == '1' else r
    return r
TOP = (P >> 17 << 17) - 1; E = [0, 1, P - 1, P - 2, TOP, TOP + 1, 131071, 131072, P // 2]
V = lambda n: [[P - 1] * n, [0] * n, [TOP] * n, [R.choice(E) for _ in range(n)], [R.randrange(P) for _ in range(n)]]
two = lambda w: [y for x in w for y in (x, (x << 17) % P)]
def row(segs, form, head, before, tail, cols, at=(0,) * 5):
    q = np.zeros(128, np.uint64); q[[0, 1, 8, 9, 11]] = form, head, before, tail, cols; q[2:7] = at
    for n, k in segs: L.proc('j_cseg', [n, k], [q])
    q[7] = q[13]; assert (q[7], q[14]) == (sum(n * k for n, k in segs), sum(n for n, k in segs)); return q
def columns(segs):
    p = b = 0
    for n, k in segs:
        for a in range(0, n, 972):
            for i in range(k): yield p + k * a + i, k, min(972, n - a), b + a
        p, b = p + n * k, b + n
KEY = (30692, 1), (3840, 0), (325, 15), (325, 7), (1472, 1), (64, 2), (1, 127), (1380, 1), (165, 0), (4380, 1), (1, 74), (1, 72)
def batch(kap):
    c, g = -(-256 // kap), -(-80 // kap); b, r = 480 * c, 5600 * c + 356 * g
    return c, r, -(-max(23200 * c + 5058 * g + 99043, 320760) // 972), ((2 * r, 1), (b, 9), (b, 4), (b + 356 * g, 1), (b, 10), (b + 346 * g, 1), (64 * g, 8), (766 * g, 1), (28 * g, 64), (82 * g, 1), (2 * g, 0), (246 * g, 2))
rt, tw = np.zeros(1944, np.uint64), np.zeros(972, np.uint64); L.proc('j_oddtab', [], [rt, tw]); odd = lambda x: num.odd_points(np.array(x, np.int64).reshape(972, -1))
if part('small'):
    for w in V(12):
        t('j_two', [], [A([7] * 24), A(w)], (0, two(w)))
        for v in E:
            for r in (0, P - 1, 2**63 + P - 2**52):
                for g in (two(w), [P - 1] * 24): e = [r + v % 2**17 * g[2 * k] + (v >> 17) * g[2 * k + 1] for k in range(12)]; assert max(e) < r + 2**52; t('j_grow', [v], [A([r] * 12), A(g)], (0, e))
    for a in V(24):
        for x, y in ((P - 1, P - 1), (0, 0), (1, TOP)): t('j_grow2', [x, y], [A([2**63 - 2**52] * 24), A([v % 2**17 for v in a], np.uint32), A([v >> 17 for v in a], np.uint32)], (0, [2**63 - 2**52 + v % 2**17 * x + (v >> 17) * y for v in a]))
    for x in E + [2**22 - 1, 2**22, 2**44, 2**52, 972 * 2**52, 2**63 - 1, 2**63, 2**63 + P, P * (2**63 // P), P * (2**63 // P) - 1] + [R.randrange(2**63) for _ in range(300)]: t('j_down', [x], [], res=x * SI % P)
    rows = [(KEY, 0, 338, 0), (((20736, 15),), 0, 330, 5000000), (((972, 1), (973, 2), (0, 3), (971, 1), (1944, 1), (1, 0), (1, 1)), 1, 11, 0), (((972, 2),), 1, 2, 0), ((), 1, 1, 0)]
    for segs, tail, m, before in rows + [(batch(k)[3], batch(k)[0] + 1, batch(k)[2], 0) for k in range(1, 64)]:
        q, c = row(segs, 0, 0, before, tail, m), list(columns(segs)); full = len(c) + (tail > 0) <= m; assert full or m == 2; c = c[:m - (tail > 0)]
        for e in range(m + 9): t('j_cfind', [e], [A([9] * 4), q], (0, c[e] if e < len(c) else [0] * 4))
        if m < 340 or m == 6629:
            g = V(12)[R.choice((0, 3, 4))]; gp = num.epows(np.array(g), before + int(q[14]) + 973); o, w, big = A([0] * 4), A(up(gp[before + 1])), A(up(gp[972]))
            for e in range(m + 7): x = c[e] if e < len(c) else [0] * 4; t('j_col', [e], [o, w, big, A(g), q], (0, x), (1, up(gp[before + x[3] + 1])))
    x, y, h = A([TOP] * 7776), A([S] * 7776), A([P - 1] * 11664); step = 8 * (TOP % 2**17 + (TOP >> 17)) * (P - 1)      # the largest growth, up to the next reduction
    for b in range(256): t('j_crows', [], [h, x, y, A([P - 1] * 192)], (0, [P - 1 + (b + 1) * step] * 11664))
    assert int(h[0]) < 2**63 + P; t('j_norm', [], [h], (0, [(P - 1 + 256 * step) % P] * 11664))
    for x in V(8) + [[2**42 - 1] * 8, [R.randrange(2**42) for _ in range(8)]]:
        for y in V(8):
            w = [V(12)[R.randrange(5)] for _ in range(8)]; v = [a * b * SI % P for a, b in zip(x, y)]
            t('j_row8', [], [A([5] * 12), A(x), A(y), A([two(u) for u in w])], (0, [5 + sum(v[c] % 2**17 * w[c][k] + (v[c] >> 17) * ((w[c][k] << 17) % P) for c in range(8)) for k in range(12)]))
    for x, y in zip(V(11664), V(11664)[::-1]): t('j_erows', [], [A([3] * 11664), A(x), A(y)], (0, num.emul(np.array(x).reshape(-1, 12), np.array(y).reshape(-1, 12)).reshape(-1)))
    for n in (0, 1, 2, 6, 257, 260):
        for tl in V(6240)[::2]:
            z = np.zeros((2, 972, 12), np.int64); z[:, :n] = np.array(tl).reshape(260, 2, 12)[:n].transpose(1, 0, 2); g, l, a = V(12)[R.choice((0, 3, 4))], V(11664)[R.choice((0, 4))], V(12)[R.randrange(5)]
            t('j_ctail', [n], [A([3] * 23328), A(tl), rt, tw], (0, np.concatenate([num.emul(z[0], z[1]), num.emul(odd(z[0]), odd(z[1]))]).reshape(-1)))
            for s in (0, 1): t('j_tdot', [n, 12 * s], [A(a), A(tl), A(up(l))], (0, (np.array(a) + num.vsum(num.emul(z[s], np.array(l).reshape(972, 12)))) % P))
            if n < 260: e = tl[:]; [e.__setitem__(slice(24 * r + 24, 24 * r + 36), emul(tl[24 * r + 24:24 * r + 36], epow(g, n - 1 - r))) for r in range(n)]; t('j_slide', [n], [A(tl), A(g)], (0, e))
    for n in (0, 1, 971):
        for s in V(12 * n + 24):
            g, z = V(12)[R.randrange(5)], V(12)[R.randrange(5)]; e = (np.array(z) - num.vsum(num.emul(np.array(s[12:12 * n + 12], np.int64).reshape(-1, 12), num.epows(np.array(g), n)[1:]))) % P
            t('j_ctie', [8, n], [A([1] + s).view(np.uint8), A(z), A(g)], (0, A([1] + I(e) + s[12:]).view(np.uint8)))
    for form in (0, 1, 2):                                  # heads of squares and roots, then logged factors; columns across the border and past the end
        for z in V(5 * 3000):
            a, r, ri, lx, ly = (z[3000 * k:3000 * k + 3000] for k in range(5)); n = 1000 * (form > 0); q = row(((n + 500, 1), (800, 3)), form, n, 0, 0, 5, [24000 * k for k in range(5)]); sx = A(z).view(np.uint8)
            pr = [(a[u], a[u]) if form == 1 else ((a[u // 2] - r[u // 2]) % P, (a[u // 2] + r[u // 2]) % P) if u % 2 == 0 else (ri[u // 2], r[u // 2]) for u in range(n)] + list(zip(lx, ly))[:2900]
            l = V(11664)[R.choice((0, 4))]; tb = [P - 1] * 23328 if l[0] == P - 1 else two(l)
            for c, o in enumerate(list(columns(((n + 500, 1), (800, 3)))) + [(0, 0, 0, 0)]):
                col = [pr[o[0] + o[1] * j] if j < o[2] else (0, 0) for j in range(972)]; X, Y = [4] * 7776, [6] * 7776; X[c::8], Y[c::8] = zip(*col)
                t('j_lane', [c], [A([4] * 7776), A([6] * 7776), sx, q, A(o)], (0, X), (1, Y))
                t('j_cdot', [], [A([4] * 12), A([6] * 12), sx, A(tb), q, A(o)], *[(s, [sum(v[s] % 2**17 * tb[24 * j + 2 * k] + (v[s] >> 17) * tb[24 * j + 2 * k + 1] for j, v in enumerate(col)) * SI % P for k in range(12)]) for s in (0, 1)])
    for m in (0, 330, 2046, 2047, 2048, 4095, 6629, 6655):
        t('j_far', [m, 2 * m], [A([1] * 24), A([131071] * 159744, np.uint32), A([P >> 17] * 159744, np.uint32), A([P - 1] * 13312), A([P - 1] * 13312)], (0, [(m + 1) * (131071 + (P >> 17)) * (P - 1) * SI % P] * 24))
    for a in V(12) + [[int(i == k) * c for i in range(12)] for k in range(12) for c in (1, P - 1)] + [I(G.integers(0, P, 12)) for _ in range(10)]:
        t('j_einv', [], [A([3] * 12), A(a)], (0, up(num.einv(np.array(a))) if any(a) else [0] * 12))
        for n in (0, 1, 2, 777): t('j_cgeo', [n], [A([3] * 12), A(a)], (0, num.vsum(num.epows(np.array(a), n)[1:])))
        for m in (330, 6629): t('j_off', [m], [A(a)], res=int(any(a[1:]) or not 1 <= a[0] <= m))
    for m in (338, 6629):
        for v in (0, 1, m, m + 1, P - 1): t('j_off', [m], [A([v] + [0] * 11)], res=int(not 1 <= v <= m)); [t('j_off', [m], [A([v] + [int(i == k) for i in range(11)])], res=1) for k in range(11)]
    x = A([0] * 13312); L.proc('j_pts', [], [x]); zs = moulin.zetas(972)
    for y in V(12) + [[zs[2]] + [0] * 11, [zs[1943]] + [0] * 11]:
        t('j_lagr', [0], [A([0] * 11664), x, A(y)], (0, up(num.elag(zs[0::2], np.array(y)).reshape(-1)))); w = num.elag(zs[:-1], np.array(y)); t('j_lagr', [1], [A([0] * 23316), x, A(y)], (0, up(np.concatenate([w[0::2], w[1::2]]).reshape(-1))))
    for n in (339, 6630, 13259): y = V(12)[4]; t('j_lagi', [], [A([0] * (12 * n)), A(range(13312)), A(y)], (0, up(num.elag(range(n), np.array(y)).reshape(-1))))
if part('rows'):                                            # whole rows: fold 1 and the vectors after it
    for segs, tail, m, before, z in [(KEY, 0, 338, 0, 0), (KEY, 0, 338, 0, 2), (((20736, 15),), 0, 330, 3500000, 1), (((972, 6655),), 0, 6655, 0, 3)] + [(batch(k)[3], batch(k)[0] + 1, batch(k)[2], 0, z) for k, z in ((63, 0), (22, 2), (3, 1), (1, 0), (1, 2))[:5 - 4 * ('few' in sys.argv)]]:
        n = sum(a * b for a, b in segs); x, y = (G.integers(0, P, n) if z == 2 else np.full(n, (P - 1, TOP, 0, u)[z]) for u in (TOP, S)); tl = np.array(V(6240)[2 * z % 5]); g, g1 = np.array(V(12)[4 - 4 * (z == 1)] if z < 3 else [P - SI] * 12), np.array(V(12)[4])      # z = 3: the largest growth in all columns
        b = np.cumsum([before] + [a for a, _ in segs]); no = np.concatenate([b[k] + 1 + np.arange(a * c) // max(c, 1) for k, (a, c) in enumerate(segs)]); q = row(segs, 0, 0, before, tail, m, (0, 0, 0, 0, 8 * n))
        F = moulin.Fold(num.epows(g, int(b[-1])), segs, before, no, x, y, 972, m, tl.reshape(260, 2, 12)[:tail].transpose(1, 0, 2) if tail else None); sx = np.concatenate([x, y, np.full(24 * m + 1, 5)]).astype(np.uint64); h = A([3] * 159744)
        L.proc('j_fold1', [], [h, sx.view(np.uint8), A(tl), A(g), q]); N['j_fold1'] += 1; N['j_eight'] += (m + 7) // 8; w = num.elag(moulin.zetas(972)[0::2], g1)
        L.proc('j_eval1', [16 * n, 16 * n + 96 * m], [sx.view(np.uint8), A(tl), A(up(w.reshape(-1))), A(g), q]); N['j_eval1'] += 1
        ok = np.array_equal(h[12:23316], F.h1().reshape(-1)) and (h[23328:] == 3).all() and np.array_equal(sx[2 * n:], np.concatenate([*(u.reshape(-1) for u in F.at(w)), [5]])); bad += not ok; print('row', m, tail, z, ok, flush=True)
if part('second'):
    for m, c, z in ((6629, 6629, 2), (6629, 330, 4), (330, 330, 0), (331, 330, 3), (338, 338, 4), (2048, 2048, 0)):
        X, Y = (np.array(V(12 * (c + 1))[z] + [0] * (12 * (m - c))).reshape(-1, 12) for _ in 'xy'); xs = tuple(range(m + 1)); h = [num.emul(np.delete(X, 1, 0), np.delete(Y, 1, 0))]
        for o in range(m + 1, 2 * m + 1, 512): w = num._lagm(np.array(xs), num._dinv(xs, P), np.arange(o, min(o + 512, 2 * m + 1)), P); h.append(num.emul(num.mat(w, X), num.mat(w, Y)))
        t('j_fold2', [8, 104 + 96 * m, m, c], [A([5] * 159744), np.frombuffer(bytes(8) + X.tobytes() + Y.tobytes(), np.uint8).copy()], (0, np.concatenate([*(u.reshape(-1) for u in h), np.full(159744 - 24 * m, 5)])))
print(sum(N.values()), 'calls on', len(N), 'procedures,', bad, 'bad'); sys.exit(bad > 0)
