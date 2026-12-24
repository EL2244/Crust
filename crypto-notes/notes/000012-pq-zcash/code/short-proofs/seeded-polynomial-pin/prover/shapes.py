# Call formula of the crate and an estimate of its words; search for shapes whose recursion closes.
import math, sys

ce = lambda a, b: -(-a // b)
L = math.log2


def lC(n, a):
    return (math.lgamma(n + 1) - math.lgamma(a + 1) - math.lgamma(n - a + 1)) / math.log(2)


def rad(n):
    r = []
    p = 1
    while p < n:
        p *= 3
        r.append(3)
    i = len(r)
    while i > 0 and p // 3 * 2 >= n:
        p = p // 3 * 2
        i -= 1
        r[i] = 2
    return r


G = {'O': (3, 2, 8), 'T': (2, 1, 3), 'H': (1, 1, 2)}


def search(ell, app, enc, gmax, lam=128):
    best = []
    for up in ('O', 'OH', 'OT', 'OTH', 'OO', 'OTT', 'OOH', 'OOT', 'OTTH', 'OTTT', 'OOTH', 'OOO', 'OOTT'):
        qb = 8 + sum(G[u][0] for u in up)
        dp = 5 + sum(G[u][1] for u in up)
        per = 243 * math.prod(G[u][2] for u in up)
        for t in range(9, 22):
            n = per * t
            z = math.floor(gmax - t * (qb - L(per)))
            if z < 0 or qb * t + z > 256:
                continue
            A = math.floor(t * 2 ** ((qb * t + z - lam) / t)) + 1
            for lc in range(6, 34):
                w = 2 * (4 + 8 * lc - 14)
                if w < 82 or n * 8 * (w // 2 + 14) > enc or w > 600:
                    continue
                for mu in range(19, 28):
                    for h in range(6, 70):
                        k = mu * (h + 1)
                        if k * 1.3 > A or k > 2**qb:
                            break
                        f = (
                            lambda r: r * (64 - L(w + 8))
                            - lC(n, k + 2 * r - 1)
                            - lC(k + 2 * r - 1, r)
                            + lC(A, k + r - 1)
                            >= lam
                        )
                        hi = min((A - k) // 3 + 1, A - k - 4 * mu + 2)
                        if hi < 2 or not f(hi):
                            break
                        lo = 1
                        while lo < hi:
                            m = (lo + hi) // 2
                            if f(m):
                                hi = m
                            else:
                                lo = m + 1
                        rho = lo
                        ok = None
                        for nir in (6, 7, 8):
                            rw, rh = rad(w), rad(h)
                            ry = [3, 3, 2, 2] + rw + [3] * 3 + rh
                            nc = 6 + nir + 8 + 4 * (nir + 8) + len(ry) + len(rw) + 6
                            npad = 16 * (nir + 7) + sum(2 * r - 2 for r in ry)
                            if t + 1 + ce(4 * npad, w) > mu:
                                break
                            K = k + rho - 1
                            K2 = k + 4 * mu - 1
                            C = (
                                1
                                + ce(8 * t + 11, 16)
                                + ce(rho, 4)
                                + ce(K, 8)
                                + ce(nc + 1, 4)
                                + 4 * (nir + 8)
                                + len(ry)
                                + 3
                                + len(rw)
                                + 4
                                + ce(h + 4, 4)
                                + ce(K2, 16)
                                + t * (lc + dp)
                            )
                            ni = ell * C + app + (ell == 2)
                            if ni > 3**nir:
                                continue
                            dm = 17 + 4 * (2 * nir + 14) + 2 * nir + sum(r - 1 for r in ry)
                            na = (w + 23) // 16
                            alg = (
                                16 * ce(rho, 4)
                                + 232
                                + 32 * nir
                                + 328
                                + 470
                                + 16
                                + 1430
                                + 5 * h
                                + 4 * max(0, ce(w, 27) - 9)
                                + 20
                                + 2 * rho * ((max(na, 16) - 1) // 2)
                                + 18 * ((ce(w // 2 + 5, 9) - 1) // 2)
                                + t * (8 * dp + 30 + ce(max(K, K2), 27) // 2)
                            )
                            words = 273 + 113 * ni + ell * alg + 4 * (nc + 2 * ell * dm + 1) + 16
                            if words <= w * mu * h:
                                ok = (C, n * 8 * (w // 2 + 14) >> 20, f'{w},{mu},{h},{t},{rho},{ni},{up},{z}')
                            break
                        if ok:
                            best.append(ok)
                            break
    return sorted(best)[:3]


for ell, app in ((1, 0), (2, 0), (1, 300), (1, 830), (2, 300), (0, 830), (0, 2000), (0, 4000)):
    for enc in (26, 27, 28, 30):
        for g in (20.99, 22.5):
            print(ell, app, enc, g, search(ell, app, 2**enc, g), flush=True)
