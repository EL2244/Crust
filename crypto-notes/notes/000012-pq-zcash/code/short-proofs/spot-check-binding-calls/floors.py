# Lower bounds on the number of checked calls. Linear program over intervals of sizes, closed-form psi, dual rescaled to
# feasibility.
# Usage: floors.py [job lambda' [log2 M,...]]. any: any oblivious checks; one, many, both: independent checks,
# one attempt, many attempts, both attacks; saltN: salted game with at most 2^N labels.
import numpy as np, os, sys, mpmath as mp
from multiprocessing import Pool
from scipy.optimize import linprog

mp.mp.dps = 60
d = np.concatenate([[0], np.logspace(-13, 0, 420)[:-1], np.arange(1, 30, 0.04), np.arange(30, 150, 1.0)])


def gam(t):
    t = mp.mpf(t)
    return float(((1 + t) ** (1 + t) / (mp.e * t**t) - t * (1 + t) * mp.log(1 + 1 / t)) / mp.log(2))


def psi(x):
    e = np.minimum(0.531, 0.85 * np.sqrt(x))
    for t in np.logspace(-5, 3, 300):
        e = np.minimum(e, t * x + gam(t) * (1 + 1e-9))
    return x + e


fu = np.append((2.0 ** -psi(d))[1:], 0.0)[None, :]  # f at upper end of each d-cell


def cells(r, top):
    lo = list(range(1, 65))
    hi = list(lo)
    x = 65
    while x <= top:
        y = max(x, int(x * (r if x < 2**22 else 1.5)))
        lo.append(x)
        hi.append(y)
        x = y + 1
    return np.array(lo, float), np.array(hi, float)


def par(M, lfib, tail, B=768):
    # largest q0 with kappa*2^q0<=2^lfib (q0=0 if lfib is None); kappa=floor((M-tail)/B') bounds |K|
    q0 = 0
    if lfib is not None:
        while ((M - tail) // (B - q0 - 1)) * 2 ** (q0 + 1) <= 2**lfib:
            q0 += 1
    return B - q0, (M - tail) // (B - q0)


def Hk(mode, R, Bp, k, lo, hi, mus, q1):
    kk = np.minimum(k, hi)
    rest = np.maximum(lo - k, 0)
    g = kk / hi
    if mode == 'S':
        H = np.maximum(
            0, (-np.log2(g) if k else np.full(len(g), R + 12.05))[None, :] - mus[:, None] * rest[None, :] * q1
        )
    else:
        if mode == 'B':
            cost = -np.log2(np.maximum(g[:, None] + (1 - g[:, None]) * fu, 1e-300))
        elif k == 0:
            return None
        else:
            z = np.maximum(kk[:, None] - 1 + rest[:, None] * fu, 1e-12)
            c1 = np.log2(hi[:, None]) - np.log2(z / (-np.expm1(-z))) + 1e-9
            e = lambda n: -np.log2(
                np.maximum((kk[:, None] - 1) / n[:, None] + np.maximum(0, 1 - kk / n)[:, None] * fu, 1e-300)
            )
            cost = np.minimum(np.minimum(c1, np.maximum(e(np.maximum(lo, kk)), e(hi))), -np.log2(g)[:, None] * (1 - fu))
        cost = np.minimum(cost, R)
        H = np.stack([np.max(cost - (m * rest)[:, None] * d[None, :], axis=1) for m in mus]) + 1e-9
    return np.where((k >= hi)[None, :], 0, H) + mus[:, None] * Bp * kk[None, :]


def LP(fams, kap, top, q1=None, r=1.02):
    lo, hi = cells(r, top)
    mus = np.concatenate([[0], 2.0 ** np.arange(-5, np.log2(kap * 140), 0.3) / (768 * kap)])
    ks = list(range(0, 31))
    x = 30.0
    while x < kap:
        x *= 1.06
        ks.append(int(x))
    cur = [np.full((len(mus), len(lo)), float(f[1])) for f in fams]
    best = float(min(kap, 110))
    for j, k in enumerate(ks):
        for i, (mode, R, Bp) in enumerate(fams):
            H = Hk(mode, R, Bp, k, lo, hi, mus, q1)
            if H is not None:
                cur[i] = np.minimum(cur[i], H)
        nx = ks[j + 1] if j + 1 < len(ks) else None
        if nx is not None and nx * best <= kap:
            continue  # level nx infeasible forces v-1>=kap/nx>=best
        A = []
        b = []
        for c, (mode, R, Bp) in zip(cur, fams):
            rhs = np.maximum(R - mus * Bp, 0)
            A.append(np.minimum(c, rhs[:, None]))
            b.append(rhs)
        if nx is not None:
            A.append(np.minimum(np.minimum(hi, nx), kap)[None, :] / kap)
            b.append([1])
        A.append(-lo[None, :] / top)
        b.append([-1])
        A = np.vstack(A)
        b = np.concatenate(b)
        s = linprog(np.ones(len(lo)), A_ub=-A, b_ub=-b, method='highs')
        if s.status not in (0, 2):  # numerical trouble: drop the row for p (a relaxation)
            A = A[:-1]
            b = b[:-1]
            s = linprog(np.ones(len(lo)), A_ub=-A, b_ub=-b, method='highs')
        if s.status == 0:
            y = np.maximum(-s.ineqlin.marginals, 0)
            val = y @ b / max(1, (y @ A).max())
            best = min(best, val)
        elif s.status != 2:
            print('status', s.status, k)
    return round(best + 1, 3)


def any_checks(kap, R, Bp):
    x = np.arange(0.5, 40, 0.0005)
    f = 2.0 ** -(x + 0.0005 + 0.531)
    best = 1
    for v in range(2, 60):
        m = 1 - 2 * v / kap
        if m <= 0:
            break
        lo, hi = 0, 0.2
        for _ in range(50):
            w = (lo + hi) / 2
            if Bp * np.max((w - f) / ((1 - w) * x)) <= m:
                lo = w
            else:
                hi = w
        if (v - 1) * -np.log2(lo) + 1 < R:
            best = v
            arg = (round(m, 3), round(float(-np.log2(lo)), 3))
    return best + 1, arg


def row(case):
    job, lam, lm = case
    M = 2**lm
    # one attempt: lam=84: Q=2^44, p<2^43; 104: Q=2^24; 128: Q=2^24, eps=(2^24+1)/2^128.  list term Lambda Q 2^(B'k-M)=2^(168-lam1-174)
    B1, k1 = par(M, 43 if lam == 84 else None, 174)
    R1 = {84: 82.98, 104: 102.98, 128: 103.97}[lam]
    B2, k2 = par(M, 119, 180)
    R2 = lam - 1.05
    if job == 'any':
        o = any_checks(k1, R1, B1)
    if job == 'one':
        o = LP([('B', R1, B1)], k1, 2 ** (43 if lam == 84 else 24))
    if job == 'both':
        o = LP([('B', R1, B1), ('N', R2, B2)], min(k1, k2), 2**24)
    if job == 'many':
        o = LP([('N', R2, B2)], k2, 2**40)
    if job[:4] == 'salt':
        lp = int(job[4:])
        o = LP([('S', R2, B2)], k2, 2**lp, q1=(113 - lp - 1.443) / 1.006)
    return job, lam, lm, 'B1,k1', B1, k1, 'B2,k2', B2, k2, o


if __name__ == '__main__':
    # fmt: off
    J = [(sys.argv[1], int(sys.argv[2]))] if len(sys.argv) > 2 else [
        ('any', 84), ('any', 104), ('any', 128), ('one', 84), ('both', 104), ('both', 128), ('many', 84), ('many', 104),
        ('many', 128), ('salt20', 84), ('salt20', 104), ('salt28', 84), ('salt40', 84),
    ]
    # fmt: on
    sizes = [int(x) for x in sys.argv[3].split(',')] if len(sys.argv) > 3 else (16, 17, 19, 21, 23)
    for line in Pool(int(os.environ.get('JOBS', 1))).imap(row, [(job, lam, lm) for job, lam in J for lm in sizes]):
        print(*line, flush=True)
