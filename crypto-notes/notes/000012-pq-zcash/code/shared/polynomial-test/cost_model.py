# Byte count and per-round errors of the polynomial-test argument; n is a power of two.
# usage: cost_model.py Bw G lam dig nu...   (log budget, log grinding budget, error bits, digest bits, log witness bits)
import sys
from math import log2, lgamma, log, ceil
from functools import lru_cache


def lCu(n, t):
    return (t * log(n) - lgamma(t + 1)) / log(2) if t > 0 else 0.0  # upper bound n^t/t!


def eps1(n, r, k, e, s, Lam):  # log2 of an upper bound on eps_pin
    N = k + e - 1
    xs = [lCu(n, N + s + 1) - (s + 1) * Lam, -r * e * Lam]
    for j in range(1, min(r - 1, s // e) + 1):
        for sg in range(s - j * e + 1):
            mu = min(sg, e - 1)
            xs.append(lCu(n, k - 1 + (j + 1) * (mu + 1) + sg) - (j * e + sg) * Lam)
    m = max(xs)
    return m + log2(sum(2 ** (x - m) for x in xs))


def s_of(n, k, e, Lam, lam):
    N = k + e - 1
    f = lambda s: lCu(n, N + s + 1) - (s + 1) * Lam <= -(lam + 1)
    if not f(8 * k):
        return None
    lo, hi = -1, 8 * k
    while hi - lo > 1:
        m = (lo + hi) // 2
        if f(m):
            hi = m
        else:
            lo = m
    return hi if eps1(n, 10**6, k, e, hi, Lam) <= -lam else None


@lru_cache(None)
def params(n, k, Lam, lam):
    if s_of(n, k, k - 1, Lam, lam) is None:
        return None
    lo, hi = 0, k - 1
    while hi - lo > 1:
        m = (lo + hi) // 2
        if s_of(n, k, m, Lam, lam) is None:
            lo = m
        else:
            hi = m
    return hi, s_of(n, k, hi, Lam, lam)


def nodes(h, q):
    return sum(2.0**d * ((1 - 2.0**-d) ** q - (1 - 2.0 ** (1 - d)) ** q) if d < 20 else q for d in range(1, h + 1))


def worst(h, q):
    return sum(2 * min(q, 2 ** (d - 1)) - min(q, 2**d) for d in range(1, h + 1))


def fac(m):
    o = []
    p = 2
    while m > 1:
        while m % p == 0:
            o.append(p)
            m //= p
        p += 1
    return o


def ev(w, h, L, eta, D, k, Bw, G, lam, dig, es=None):
    tgt = lam + 0.5
    n = 2**h
    Lam = L * eta
    kap = D * L
    r = ceil(2**w / (k * L))
    leaf = ceil((r * L + 72) / 512)
    bf = r * (ceil(log2(k)) / 2 + 1)
    nodec = 1 if dig == 256 else 2
    tree = n * (leaf + nodec + bf * 4 / 128)
    if tree > 2 ** (Bw - 1):
        return None
    p = es or params(n, k, Lam, tgt)
    if not p:
        return None
    e, s = p
    a = 2 * k - 2 + s
    if a >= n / 4:
        return None
    fs = fac(kap)
    errs = [log2(w) - kap] + [1 - kap] * w + [-kap] * (1 + len(fs))
    g = [max(0, ceil(tgt + x)) for x in errs]
    alg = sum(2.0**x for x in g)
    bud = 2.0 ** (G - 1 if G == Bw else G)
    if 4.61 * alg > bud / 4:
        return None
    Gq = log2((bud - 4.61 * alg) / 4.61)
    q = 0
    b = 0
    while b < tgt - Gq:
        b += log2(n / (a - q))
        q += 1
    if q > k - 1:
        return None
    gq = max(0, tgt - b)
    non = sum(x + 6 for x in g if x) + ceil(gq) + 6
    pi = (2 * w + 2 + sum(x - 1 for x in fs) + 1) * kap
    row = (k + e - 1 - q) * Lam + (2 * k - 1 - q - D) * L
    col = q * r * L
    base = row + col + pi + non + dig
    gap = sum(log2(n / (2 * k - 1 - D - i)) for i in range(q)) - b  # slack of the last round, in bits
    return (
        base + nodes(h, q) * dig,
        dict(
            w=w,
            h=h,
            L=L,
            eta=eta,
            D=D,
            k=k,
            e=e,
            s=s,
            r=r,
            q=q,
            a=a,
            gq=round(gq, 2),
            galg=max(g),
            R=len(g) + 2,
            eps=round(eps1(n, r, k, e, s, Lam), 1),
            row=round(row / 8),
            col=round(col / 8),
            path=round(nodes(h, q) * dig / 8),
            alg=round((pi + non + dig) / 8),
            tot=ceil((base + nodes(h, q) * dig) / 8),
            worst=ceil((base + worst(h, q) * dig) / 8),
            hash=round(log2(n * (leaf + nodec)), 1),
            bf=round(log2(n * bf), 1),
            grind=round(log2(2**gq + alg), 1),
            GB=round(n * r * L / 8e9, 1),
            gap=round(gap, 1),
            cbits=eta * r * e * L,
            loss=round(log2(a / k), 2),
        ),
    )


def opt(w, Bw, G, lam, dig):
    best = None
    for h in range(max(12, Bw - 17), Bw - 2):
        for L in range(h, h + 9):
            for eta in (1, 2, 3):
                Lam = L * eta
                for k0 in [int(24 * 1.06**i) for i in range(108)]:
                    if k0 * 8 > 2**h:
                        continue
                    ls = log2(2.0**h * 2.7 / k0)
                    if Lam < 1.9 * ls or Lam > 4.5 * ls:
                        continue
                    for D in range(2, 18):
                        kap = D * L
                        if kap < lam - G + 8 or kap > lam + L + 4:
                            continue
                        k = k0 - k0 % D
                        if best and (3 * k * L + ceil(2**w / k) * 3 > best[0]):
                            continue
                        t = ev(w, h, L, eta, D, k, Bw, G, lam, dig)
                        if t and (best is None or t[0] < best[0]):
                            best = t
    return best


if __name__ == "__main__":
    Bw, G, lam, dig = map(int, sys.argv[1:5])
    for w in map(int, sys.argv[5:]):
        t = opt(w, Bw, G, lam, dig)
        print(Bw, G, lam, t and t[1], flush=True)
