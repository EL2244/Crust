# Shape search at P1. A shape is a fixed point when its circuit holds k copies of its own verifier plus an overhead.
# cost is a model of the commitment work: 0.8 per butterfly and 15 per compression, in units of 10^6.
import math, functools
import soundness as p

C = math.ceil


def front(nb, phi, zk, words, lanes, gmax, bud, lam=128):
    p.PHI = phi
    p.SLACK = 191 - lam
    p.tmin.cache_clear()
    hs = 15

    def lev(m, w, d, g, tmax, wn, hw):
        t = p.tmin(m, d, lam - g + 0.01, 1024, tmax)
        if not t:
            return
        pc, sb = 2 * (d // 3) + d % 3, 3.75 * (d // 3) + d % 3
        lc = max(1, C((hw - 4) / 8))
        n = t << d
        return (
            n * (wn * m / 2 * 0.8 + (lc + 0.57) * hs + (w - wn > 0) * (wn * 4 + 15)) / 1e6
            + 2**g * hs / 1e6
            + t * 2**m * (wn + 6) * 0.4e-6,
            t * (lc + pc) + C((t - 1) / 2) + C((C((g + t * d) / 64) + 3) / 4) + 1,
            t * 8 * (w + sb * 4) + 64,
            dict(t=t, d=d, g=g, m=m, n=n),
        )

    gs = range(12, gmax + 1)

    def par(res):
        res.sort(key=lambda x: x[:2])
        o = []
        best = 1e18
        for r in res:
            if r[1] + 5e-4 * r[2] < best:
                o.append(r)
                best = r[1] + 5e-4 * r[2]
        return o

    @functools.lru_cache(None)
    def tail(m):
        nf = phi * 2**m
        res = [(0, int(3 * nf) // 8 - 1, 24 * nf, ())] if m <= 11 and nf == int(nf) else []
        for k in range(2, 6):
            if m - k < 5:
                break
            for d in range(max(4, m - k - 5), m - k + 10):
                for g in gs:
                    L = lev(m - k, 3 << k, d, g, 200, 3 << k, 3 << k)
                    if L and L[0] < bud:
                        res += [
                            (a + L[0], b + L[1], c + L[2], (dict(L[3], k=k),) + l)
                            for a, b, c, l in tail(m - k)
                            if a + L[0] < bud
                        ]
        return par(res)

    out = []
    for k0 in (5, 6, 7):
        lo = 8 - k0
        R = C(words / 2**lo)
        wn = R + 3 * zk
        w = wn + 9 * zk
        m = nb + lo
        ms = [63] + [2] * (2 * nb + 30) + [4 + 2 * lanes, 64] + [2, 1, 2] * zk
        fc = sum(C(x * 3 / 8) for x in ms) + 1 + zk * (1 + C((w + 3) / 8))
        fb = 24 * sum(ms) + 8 * (w + 4) * zk
        for d in range(max(4, m - 6), m + 8):
            for g in gs:
                L = lev(m, w, d, g, 64 if zk else 300, wn, w + 4 * zk)
                if L:
                    out += [
                        (a + L[0], b + L[1] + fc, c + L[2] + fb, (dict(L[3], k=k0, R=R),) + l)
                        for a, b, c, l in tail(m)
                        if a + L[0] < bud
                    ]
    return [par([r for r in out if r[3][0]['k'] == k]) for k in (5, 6, 7)]


def show(nb, phi, zk, lanes, r):
    ls = r[3]
    p.PHI = phi
    return '%s calls %d bytes %d cost %d bits %.2f' % (
        ','.join(
            map(
                str,
                [nb, ls[0]['R'], lanes, zk, 9 * zk, 0, int(phi * 2 ** ls[-1]['m'])]
                + [y for l in ls for y in (l['k'], l['d'], l['t'], l['g'])],
            )
        ),
        r[1],
        r[2],
        r[0],
        min(x[1] for x in p.errors('P1', nb, lanes + 1, ls)),
    )


def fixed_points(nb, k, ovh, gmax, bud, lam=128, words=204, lanes=1):
    # hiding shapes with k*calls + ovh <= blocks - zone - 1, least total cost for each fraction e/32 of the cube
    for e in range(17, 33):
        phi = e / 32
        best = None
        for f in front(nb, phi, 1, words, lanes, gmax, bud, lam):
            for r in f:
                if k * r[1] + ovh <= phi * 2**nb - 2 ** r[3][0]['k'] - 1:
                    tot = r[0] + 0.05 * (k * r[1] + ovh)
                    if not best or tot < best[0]:
                        best = (tot, r)
        if best:
            print(e, 'total %d' % best[0], show(nb, phi, 1, lanes, best[1]), flush=True)


def merge(nb, need, lim):
    # non-hiding shapes that hold 'need' calls and whose verifier has at most 'lim' calls
    for e in range(17, 33):
        phi = e / 32
        if phi * 2**nb - 1 < need or (phi - 2 / 32) * 2**nb > need:
            continue
        r = [r for f in front(nb, phi, 0, 204, 1, 24, 3000) for r in f if r[1] <= lim]
        if r:
            print(need, lim, show(nb, phi, 0, 1, min(r, key=lambda x: x[0])), flush=True)


if __name__ == '__main__':
    print('two slots')
    fixed_points(12, 2, 160, 24, 3000)
    print('one slot')
    fixed_points(11, 1, 132, 24, 1300)
    # 20 more bits per round pay the round-error term of the union bound over a chain of 2^20 steps
    print('one slot, 148 bits')
    fixed_points(11, 1, 132, 24, 400, 148)
    print('two slots, 148 bits')
    fixed_points(12, 2, 160, 24, 1200, 148)
    print('non-hiding merge')
    for a in (2900, 1480), (3520, 1740), (2760, 1350):
        merge(12, *a)
