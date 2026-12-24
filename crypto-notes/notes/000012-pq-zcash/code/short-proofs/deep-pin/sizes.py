# Byte count and per-round errors for the deep-pin argument, with the prices of cost_model.py.
# usage: sizes.py [mode Bw lam dig nu...]; without arguments, the rows of sizes.out.
# mode: dp (pin + block fold), nf (pin, no fold), rf (polynomial test + block fold; size model only), rt (polynomial
# test),
#       dps (dp restricted to D'=D and gcd(t,L)=1, so that a polynomial over GF(2) can define the pin's field)
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/polynomial-test'))
import numpy as np
from math import log2, ceil, log, lgamma
from functools import lru_cache
from scipy.special import gammaln
import cost_model

cost_model.nodes = lru_cache(None)(cost_model.nodes)
LF = gammaln(np.arange(200000) + 1.0) / log(2)


def lse(x):
    x = np.asarray(x, float)
    m = x.max()
    return m + log2(np.exp2(x - m).sum())


@lru_cache(None)
def CN(n):
    return np.r_[0, np.cumsum(np.log2(n - np.arange(min(n, 100000), dtype=float)))] - LF[: min(n, 100000) + 1]


b = lambda x, y: LF[x] - LF[y] - LF[x - y]


@lru_cache(None)
def pin(n, k, L, eta, a, t0, r, lam, full):
    "log2 of Q^t*(last two terms of eps_pin) with eps_phi=max(r-1,1)/Q^t, mu0=2^-(lam+2), alpha=2^-(lam+6); and s0"
    C = CN(n)
    rho = np.arange(t0)
    m0 = -(lam + 2)
    g = rho if full or t0 < 30 else np.unique(np.r_[np.arange(14), np.linspace(14, t0 - 1, 12).astype(int)])
    S, U = np.meshgrid(g, g, indexing='ij')
    m = S + U < t0
    S = S[m]
    U = U[m]
    mu = -eta * L * (S + U) + U * log2(n) - LF[U] + n / 2.0 ** (eta * L) / log(2)
    N = L * S - log2(1 - 2.0**-L) + C[k + S] - b(a - U, k + S)
    ok = a - U >= k + 2 * S
    z = np.where(ok, k + 2 * S, 0)
    N = np.where(ok, np.minimum(N, C[z] - b(a - U, z)), N)
    A = 2 * lse(N + np.minimum(0, mu - m0)) + log2(k + 2 * t0 - 3 + r - 1)
    B = lam + 6 + log2(r - 1) + C[2] + lse(C[k - 1 + rho] + (2 - eta) * L * rho)
    return lse([A, B]), int(S[mu > m0].max()), A, B


@lru_cache(None)
def t0of(n, k, L, eta, a, lam):
    C = CN(n)
    ts = np.arange(1, a - k + 2)
    if len(ts) == 0:
        return None
    ok = np.nonzero(C[k - 1] + C[ts] - b(a, k - 1) - eta * L * ts <= -(lam + 2))[0]
    return int(ts[ok[0]]) if len(ok) else None


@lru_cache(None)
def qb(n, x, q):
    return sum(log2(n / (x - i)) for i in range(q))


def ev(mode, w, h, L, eta, D, D2, k1, k2, Bw, lam, dig, full=False, cop=False):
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
    if mode[0] == 'r':
        p = cost_model.params(n, k, eta * L, tgt)
        if not p:
            return
        e, s = p
        sm = s
    else:
        sm = D - 1
        if eta * L * (D2 if mode == 'dp' else D) < lam + 7:
            return
    gz = max(0, ceil(tgt + log2(2 * k1 - 2 + sm) - D2 * L)) if mode in ('dp', 'rf') else 0
    alg = sum(2.0**x for x in g) + 2.0**gz
    bud = 2.0 ** (Bw - 1)
    if 4.61 * alg > bud / 4:
        return
    Gq = log2((bud - 4.61 * alg) / 4.61)
    pi = (2 * w + 2 + sum(x - 1 for x in fs) + (mode[0] == 'r')) * kap
    non0 = sum(x + 6 for x in g if x) + (gz + 6 if mode in ('dp', 'rf') else 0)
    best = None
    q0 = 1
    while qb(n, k, q0) < tgt - Gq:
        q0 += 1
    for q in range(q0, q0 + (12 if mode[0] == 'r' else 2 + q0 // 5)):
        if q > k - 1:
            break
        if mode[0] == 'r':
            x = k - 1 + max(e, D2 * k2 - 1) + s if mode == 'rf' else 2 * k - 2 + s
            if qb(n, x, q) < tgt - Gq:
                continue
            t = t0 = s0 = 0
            a = x + 1
            sym = eta * (k + e - 1 - q) + (
                2 * k1 - 1 - D + k + D2 * k2 - 1 - q - D2 if mode == 'rf' else 2 * k - 1 - q - D
            )
            t, t0 = e, s
        else:
            lo, hi = k, min(5 * k, n // 2)
            while hi - lo > 1:
                m = (lo + hi) // 2
                if qb(n, m, q) >= tgt - Gq + 0.01:
                    lo = m
                else:
                    hi = m
            a = lo + 1
            t0 = t0of(n, k, L, eta, a, lam)
            if not t0:
                continue
            T = lambda a, t0: max(t0, ceil((pin(n, k, L, eta, a, t0, r, lam, full)[0] + tgt + 0.01) / L))
            t = T(a, t0)
            s0 = pin(n, k, L, eta, a, t0, r, lam, False)[1]
            if s0 >= D:
                continue
            if cop:
                while np.gcd(t, L) != 1:
                    t += 1
            sym = t + eta * (k - 1 - q) + ((2 * k1 - 1 - D) + D2 * (k2 - 1) if mode == 'dp' else k - D)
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
                    t=t,
                    t0=t0,
                    s0=s0,
                    a=a,
                    q=q,
                    gq=round(gq, 2),
                    galg=max(g),
                    gz=gz,
                    row=round(sym * L / 8),
                    col=round(q * r * L / 8),
                    path=round(cost_model.nodes(h, q) * dig / 8),
                    rest=round((pi + non + dig) / 8),
                    tot=ceil(tot / 8),
                    worst=ceil((bs + cost_model.worst(h, q) * dig) / 8),
                    GB=round(n * r * L / 8e9, 1),
                    c=round((sym + (eta + (mode[0] == 'r')) * q) * L / k, 1),
                    ak=round(a / k, 2),
                    gap=round(qb(n, k - 1, q) - qb(n, a - 1, q), 1),
                ),
            )
        if mode[0] == 'r':
            break
    return best


def opt(mode, w, Bw, lam, dig, same=False, top=3):
    best = None
    arg = None
    for h in sorted(range(int(Bw) - 12, int(Bw) - top), key=lambda h: abs(h - Bw + 8)):
        for L in range(h, h + (9 if mode[0] == 'r' else 5)):
            for eta in ((1, 2, 3) if mode[0] == 'r' else (2, 3)):
                for D in range(2, 18):
                    if D * L < lam - Bw + 8 or D * L > lam + L + 4:
                        continue
                    seen = set()
                    for k0 in [int(24 * 1.03**i) for i in range(216)]:
                        x = eta * L / log2(2.0**h * 2.7 / k0) if 8 * k0 <= 2**h else 0
                        if x < 1.9 or x > 5:
                            continue
                        qm = ceil((lam - Bw + 3.7) / log2(2.0**h / k0 / 1.25))
                        cm = L * dict(dp=eta + 0.6, nf=eta + 1.5, rf=1.15 * eta + 1, rt=1.15 * eta + 1.9)[mode]
                        if not 0.2 < k0 * k0 * cm / (qm * 2**w) < 3:
                            continue
                        if (
                            best
                            and cm * (k0 - 3 * qm) * 0.93
                            + qm * 2**w / k0
                            + dig * cost_model.nodes(h, qm)
                            + (2 * w + 8) * D * L
                            > best[0]
                        ):
                            continue
                        for D2 in ((D,) if same or mode in ('nf', 'rt') else (D, D + 1)):
                            u0 = (D2 * k0 / 2) ** 0.5 / D
                            for u in (
                                {max(1, int(u0) + j) for j in (-1, 0, 1, 2)} if mode in ('dp', 'rf') else {k0 // D}
                            ):
                                k1 = u * D
                                k2 = k0 // k1 if u else 0
                                if k2 < 1 or (k1, k2, D2) in seen:
                                    continue
                                seen.add((k1, k2, D2))
                                A = (mode, w, h, L, eta, D, D2, k1, k2, Bw, lam, dig)
                                t = ev(*A, cop=same)
                                if t and (best is None or t[0] < best[0]):
                                    best = t
                                    arg = A
    return ev(*arg, full=True, cop=same)


def job(j):
    return '%s %d %d %s' % (j[0], j[1], j[2], opt(j[0][:2], j[4], *j[1:4], j[0] == 'dps')[1])


ROWS = (
    [(m, B, 128, 256, w) for m in ('dp', 'rf') for B in (26, 38) for w in (17, 20, 22, 25)]
    + [(m, 32, 128, 256, w) for m in ('dp', 'rf', 'rt') for w in range(17, 28)]
    + [('nf', 32, 128, 256, w) for w in range(17, 27)]
    + [('dps', 32, 128, 256, w) for w in (17, 20, 21, 22)]
    + [(m, 32, 256, 384, w) for m in ('dp', 'rf') for w in (20, 22, 24, 25, 26, 27)]
    + [('dp', 32, 256, 384, 28), ('rt', 32, 256, 384, 26), ('rt', 32, 256, 384, 27)]
)
if __name__ == "__main__":
    from multiprocessing import Pool

    J = [(sys.argv[1], *map(int, sys.argv[2:5]), int(w)) for w in sys.argv[5:]] or sorted(ROWS)
    for l in Pool().imap(job, J):
        print(l, flush=True)
