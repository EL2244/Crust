# baseline (polynomial test, with/without fold) sized with the double-counting (Markov) step of the pin theorem; an
# estimate
# usage: averaged_baseline.py [mode Bw lam dig nu...]
import sys, numpy as np
from math import log2, ceil
from functools import lru_cache
import sizes, cost_model
from sizes import CN, b, lse, qb


def epsb(n, k, Lam, a, e, tgt):
    C = CN(n)
    N = k + e - 1
    if N + 1 > a:
        return None
    ss = np.arange(0, a - N)  # need N+s+1<=a
    f = np.minimum(C[N + ss + 1], C[N] + C[ss + 1] - b(a, N)) - (ss + 1) * Lam
    ok = np.nonzero(f <= -(tgt + 1))[0]
    if not len(ok):
        return None
    s = int(ss[ok[0]])
    xs = [np.array([f[ok[0]]])]
    for j in range(1, s // e + 1):
        sg = np.arange(s - j * e + 1)
        mu = np.minimum(sg, e - 1)
        m = k - 1 + mu + 1
        ex = j * (mu + 1) + sg
        xs.append(np.minimum(C[m + ex], C[m] + C[ex] - b(a, m)) - (j * e + sg) * Lam)
    v = lse(np.concatenate(xs))
    return s, v


@lru_cache(None)
def params(n, k, Lam, a, tgt):
    # least e for which the bound holds
    hi = min(k - 1, a - k)
    lo = 0

    def st(e):
        r = epsb(n, k, Lam, a, e, tgt)
        return 'big' if r is None else ('ok' if r[1] <= -tgt else 'small')

    while hi - lo > 1:
        m = (lo + hi) // 2
        if st(m) == 'small':
            lo = m
        else:
            hi = m
    if hi < 1 or st(hi) != 'ok':
        return None
    return (hi,) + epsb(n, k, Lam, a, hi, tgt)


def ev(mode, w, h, L, eta, D, D2, k1, k2, Bw, lam, dig, full=False, cop=False):
    if mode[0] != 'r':
        return EV(mode, w, h, L, eta, D, D2, k1, k2, Bw, lam, dig, full, cop)
    tgt = lam + 0.5
    n = 2**h
    k = k1 * k2
    kap = D * L
    r = ceil(2**w / (k * L))
    leaf = ceil((r * L + 72) / 512)
    bf = r * (ceil(log2(k)) / 2 + 1)
    nc = 1 if dig == 256 else 2
    if n * (leaf + nc + bf / 32) > 2 ** (Bw - 1) or 8 * k > n:
        return
    fs = cost_model.fac(kap)
    errs = [log2(w) - kap] + [1 - kap] * w + [-kap] * (1 + len(fs))
    g = [max(0, ceil(tgt + x)) for x in errs]
    gz = (
        max(0, ceil(tgt + log2(2 * k1 - 2 + 2 * k) - D2 * L)) if mode == 'rf' else 0
    )  # s<=2k checked below (conservative)
    alg = sum(2.0**x for x in g) + 2.0**gz
    bud = 2.0 ** (Bw - 1)
    if 4.61 * alg > bud / 4:
        return
    Gq = log2((bud - 4.61 * alg) / 4.61)
    pi = (2 * w + 2 + sum(x - 1 for x in fs) + 1) * kap
    non0 = sum(x + 6 for x in g if x) + (gz + 6 if mode == 'rf' else 0)
    best = None
    q0 = 1
    while qb(n, k, q0) < tgt - Gq:
        q0 += 1
    got = 0
    for q in range(q0, q0 + 12):
        if q > k - 1:
            break
        lo, hi = k, min(6 * k, n // 2, 95000)
        while hi - lo > 1:
            m = (lo + hi) // 2
            if qb(n, m, q) >= tgt - Gq + 0.01:
                lo = m
            else:
                hi = m
        a = lo + 1
        if a < (1.3 if mode == 'rf' else 2.2) * k:
            continue
        p = params(n, k, eta * L, a, tgt)
        if not p:
            continue
        e, s, v = p
        if s > 2 * k or r * e * eta * L < tgt + 9:
            continue
        if (k - 1 + D2 * k2 - 1 + s if mode == 'rf' else 2 * k - 2 + s) > a - 1:
            continue
        sym = eta * (k + e - 1 - q) + (2 * k1 - 1 - D + k + D2 * k2 - 1 - q - D2 if mode == 'rf' else 2 * k - 1 - q - D)
        gq = max(0, tgt - qb(n, a - 1, q))
        non = non0 + ceil(gq) + 6
        bs = sym * L + q * r * L + pi + non + dig
        tot = bs + cost_model.nodes(h, q) * dig
        if best is None or tot < best[0]:
            best = (
                tot,
                dict(
                    w=w,
                    h=h,
                    L=L,
                    eta=eta,
                    D=D,
                    D2=D2,
                    k1=k1,
                    k2=k2,
                    k=k,
                    r=r,
                    e=e,
                    s=s,
                    a=a,
                    q=q,
                    gq=round(gq, 2),
                    gz=gz,
                    eps=round(float(v), 1),
                    tot=ceil(tot / 8),
                ),
            )
        got += 1
        if got >= 2:
            break
    return best


EV = sizes.ev
sizes.ev = ev
if __name__ == "__main__":
    from multiprocessing import get_context

    J = [(sys.argv[1], *map(int, sys.argv[2:5]), int(w)) for w in sys.argv[5:]] or [
        (m, 32, 128, 256, w) for m in ('rf', 'rt') for w in range(17, 27)
    ] + [(m, 32, 256, 384, w) for m in ('rf', 'rt') for w in (20, 22, 24, 25)]
    for l in get_context('fork').Pool().imap(sizes.job, J):
        print(l, flush=True)
