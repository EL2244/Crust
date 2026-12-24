# Advice (Theorem 7): a search in double precision for the longest advice that is ruled out.
# The parameters of each entry go to advice.json, for check_entries.py.
import json, math, numpy as np
from math import log2 as L, lgamma
from functools import lru_cache
from scipy.stats import binom
from scipy.special import logsumexp
from multiprocessing import Pool
from inequalities import theta

n = 8191
X = {0.1: 2.004, 0.25: 2.107, 0.5: 2.385, 0.99: 1}
lf = lambda j: lgamma(j + 1) / math.log(2)
lC = lambda a, b: lf(a) - lf(b) - lf(a - b)
dn = lambda x, d: math.floor(x * 10**d) / 10**d


@lru_cache(None)
def G(q, j, x0):
    if x0 == 1:
        return lC(q, j)
    if j == 1:
        return L(q)
    t = [lC(k - 1, j - 2) + L(q - k) + (k - j + 1) * L(x0) for k in range(j - 1, q)]
    M = max(t)
    return M + L(sum(2 ** (v - M) for v in t))


@lru_cache(None)
def ent(kp, e=0.35, tl=0.002):
    be = 2.0**-kp
    al = e * be
    O = int(n / be)
    while binom.sf(n, O, be) > tl:
        O -= 4
    s0 = int(binom.ppf(tl, O, al))
    v1 = int(binom.isf(tl, O, be - al))
    a1 = al / (1 - be + al)
    s = np.arange(s0, n + 1)
    loss = binom.sf(n, O, be) + binom.cdf(s0 - 1, O, al) + binom.sf(v1, O, be - al)
    return -logsumexp(s * math.log(a1) + (O - v1 - s) * math.log(1 - a1)) / math.log(2), loss, O, s0, v1


KP = {
    13: (6.5, 7.21875),
    16: (4.625, 5.09375),
    17: (4.1875, 4.625),
    18: (3.8125, 4.1875),
    20: (3.125, 3.4375),
    22: (2.578125, 2.8125),
    24: (2.125, 2.34375),
}


def core(t):
    lN, l, q, fl, c2, lam, ms = t
    N = 2.0**lN
    z = 2 * N + q
    best = (-1e9,)
    gam = 0.003
    for kp in KP[lN]:
        k, loss, O, s0, v1 = ent(kp)
        th, x = theta(0.35 * 2.0**-kp, 2.0**-kp)
        for ls in (-1, -1.5, -2, -2.5, -3):
            lT = lam + ls
            lR = lT - 3 - lN
            g = 2 ** (lN + th * (L(th / math.e) - lR))
            p0 = 1 - g - loss - math.exp(-10) - 787 * N * 2 ** (-lR / 2)
            if p0 < 0.1:
                continue
            s2 = 2**ls + c2 * 2.0 ** (2 * lT - 256)
            for al in ((0.1, 0.25, 0.5) if fl else (0.99,)):
                for fc in (0.85, 0.8, 0.75, 0.7, 0.65, 0.6, 0.5, 0.35, 0.25):
                    for sd in (1.5, 2, 2.5, 3, 4):
                        room = 0.945 - 1 / (1 + sd * sd) - gam / p0 - s2
                        if room <= 0:
                            continue
                        lK = lT + L((0.874 - fc) / z)
                        Lam = dn(lK + L(room * p0 / s2 / 1.001), 3)
                        a = dn(lT + L(fc) - lN - L(Lam * math.log(2) + math.log(50 / p0) + 2), 3)
                        for J in range(min(31, q - 2), 0, -1):
                            m = 0.693 * N
                            for it in range(3):
                                f = -dn(-L(50 * math.exp(m / N) * (J + 1) / p0) - 1e-6, 3)
                                mu = math.floor((J + 1) * a - G(q, J + 1, X[al]) - f)
                                E = mu + f + max(G(q, j, X[al]) for j in range(1, J + 1))
                                B = k - Lam - lK - L(200 / p0) - l - E - (Lam + L(200 / p0)) / al
                                if B <= 0:
                                    break
                                A = a + 1.46
                                b = sd * a
                                m = min(m, ((-b + math.sqrt(b * b + 4 * A * B)) / (2 * A)) ** 2)
                            if B <= 0:
                                continue
                            if mu <= best[0]:
                                break
                            c = max(lf(J) - lf(J - j) + j * L(1 + N / m * (E / j / a) ** 2) for j in range(1, J + 1))
                            if c + ms <= Lam:
                                # fmt: off
                                best = (
                                    mu, J, round(Lam - c, 2), round(m, 2), round(a, 2), round(Lam, 2), round(lK, 2), ls,
                                    fc, sd, al, kp, th, x, round(g, 4), round(float(p0), 4), int(k), O, s0, v1,
                                )
                                # fmt: on
                                out = dict(
                                    logN=lN,
                                    ell=l,
                                    q=q,
                                    flags=bool(fl),
                                    birthday=bool(c2),
                                    eta=mu,
                                    J=J,
                                    m=str(dn(m - 0.001, 3)),
                                    a=str(a),
                                    Lambda=str(Lam),
                                    f=str(f),
                                    d=str(sd),
                                    x0=str(X[al]),
                                    vartheta=str(al),
                                    log_inv_beta=str(kp),
                                    hc=[str(x), str(th)],
                                    O=O,
                                    hidden_min=s0,
                                    other_max=v1,
                                    K=int(2.0**lK),
                                    R=int(2.0**lR),
                                    T=int(2.0**lT),
                                )
    return t, best, out


if __name__ == '__main__':
    J = [
        (lN, l, q, fl, c, 128, 0.1)
        for (l, q, fl, c) in ((8192, 64, 1, 0), (8192, 128, 1, 0), (384, 64, 1, 0), (8192, 64, 0, 0), (8192, 64, 1, 1))
        for lN in KP
    ]
    J += [(lN, 8192, q, 1, 0, 128, 0.1) for lN, qs in ((13, (1300, 1310)), (24, (450, 460))) for q in qs]
    print(
        '(log N, state bits, q, flags, birthday term, lambda, slack), (advice bits, J, slack, m, a, Lambda, log K, log T - lambda, share, d, vartheta, log 1/beta, theta, xi, g, p0, k, O, sizes); negative length = vacuous'
    )
    E = []
    with Pool() as p:
        for t, best, out in p.imap(core, J):
            print(t, best, flush=True)
            if best[0] > 0:
                E.append(out)
    with open('advice.json', 'w') as f:
        f.write('[\n' + ',\n'.join(map(json.dumps, E)) + '\n]\n')
