# Shape search at P2: fewest verifier calls of a hiding shape within a cost budget of beta per witness word.
# cost is a model of the commitment work, in the units of search_p1.py.
import math, functools
import soundness as p

C = math.ceil
# words per field element, per digest, per call input; tree arity; words per block, log2 of the block size; cost of a
# call
H = dict(blake2b=(5, 6, 20, 3, 616, 10, 32), keccak12=(5, 6, 16, 2, 324, 9, 36))


def search(hn, nb, zk, extra, bud, gmax, wb=0.0005, lanes=1):
    D, DW, NI, AR, JA, LW, hs = H[hn]
    MW = NI - DW
    lam = 256
    ZP = 9
    hs += 4

    def lev(m, w, d, g, tmax, wn):
        t = p.tmin(m, d, lam - g + 0.01, 1024, tmax)
        if not t:
            return
        pc, sb, nf = {3: (2 * (d // 3) + d % 3, 3.75 * (d // 3) + d % 3, 0.57), 2: (d, d, 1)}[AR]
        lc = max(1, C((w - DW * (w == wn)) / MW))
        n = t << d
        return (
            n * (wn * m / 2 * 0.8 + (lc + nf) * hs + (w - wn > 0) * (wn * DW * 0.8 + 15)) / 1e6
            + 2**g * hs / 1e6
            + t * 2**m * (wn + D + 3) * 0.4e-6,
            t * (lc + pc) + C((t - 1) * DW / MW) + C((C((g + t * d) / 64) + D) / DW) + 1,
            t * 8 * (w + sb * DW) + 8 * (DW + D + 1),
            dict(t=t, d=d, g=g, m=m, n=n),
        )

    gs = range(10, gmax + 1, 2)

    @functools.lru_cache(None)
    def tail(m):
        res = [(0, (D << m) // MW, 8 * D << m, ())] if m <= 11 else []
        for k in range(1, 6):
            if m - k < 4:
                break
            for d in range(max(4, m - k - 6), m - k + 11):
                for g in gs:
                    L = lev(m - k, D << k, d, g, 400, D << k)
                    if L and L[0] < bud:
                        res += [
                            (a + L[0], b + L[1], c + L[2], (dict(L[3], k=k),) + l)
                            for a, b, c, l in tail(m - k)
                            if a + L[0] < bud
                        ]
        res.sort(key=lambda x: x[0])
        o = []
        best = 1e18
        for r in res:
            if r[1] + wb * r[2] < best:
                o.append(r)
                best = r[1] + wb * r[2]
        return o

    best = None
    for k0 in range(max(3, LW - ZP + 3), 9):
        lo = LW - k0
        if zk and ZP - lo > nb - 4:
            continue
        R = C((JA + extra) / 2**lo)
        wn = R + D * zk
        w = wn + (DW + 5) * zk
        m = nb + lo
        ms = [63] + [2] * (2 * nb + 3 * LW + 6) + [2 + 2 * lanes, 64] + [2, 1, 2] * zk
        fc = sum(C(x * D / MW) for x in ms) + 4 + zk * w // MW
        fb = 8 * D * sum(ms) + 8 * w * zk
        for d in range(max(4, m - 8), m + 5):
            for g in gs:
                L = lev(m, w, d, g, 2 ** (ZP - 2) if zk else 400, wn)
                if L:
                    for a, b, c, l in tail(m):
                        if a + L[0] < bud:
                            r = (
                                b + L[1] + fc + wb * (c + L[2] + fb),
                                b + L[1] + fc,
                                c + L[2] + fb,
                                a + L[0],
                                R,
                                (dict(L[3], k=k0),) + l,
                            )
                            if not best or r[0] < best[0]:
                                best = r
    if best:
        ls = best[5]
        return '%s %s calls %d bytes %d cost %d rate 1/%.1f bits %.2f' % (
            hn,
            ','.join(
                map(
                    str,
                    [nb, best[4], lanes, zk, (DW + 5) * zk, 0]
                    + [y for l in ls for y in (l['k'], l['d'], l['t'], l['g'])],
                )
            ),
            best[1],
            best[2],
            best[3],
            ls[0]['n'] / 2 ** ls[0]['m'],
            min(x[1] for x in p.errors('P2', nb + LW - 8, lanes, ls)),
        )


if __name__ == '__main__':
    for hn in H:
        for nb, b in (12, 0.35), (12, 0.5), (12, 1), (12, 2), (13, 0.35), (13, 0.5), (13, 1), (14, 0.35):
            print(search(hn, nb, 1, 32, b * H[hn][4] * 2**nb / 1e3, 22), 'beta', b, flush=True)
