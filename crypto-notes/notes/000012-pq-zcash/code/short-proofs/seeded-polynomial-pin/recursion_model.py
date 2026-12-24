# Fixed point of the cost model of the recursive verifier (one tree, seeded pin, layered sumchecks).
# JN>0: one-tree Johnson test with a clear word of JN bytes per coefficient. only=1: whole trace committed.
import math, os

L = math.log2
ce = math.ceil


def lC(n, a):
    return (math.lgamma(n + 1) - math.lgamma(a + 1) - math.lgamma(n - a + 1)) / math.log(2)


# hash: first-call bytes, chain payload bytes, XOF bytes, arity, digest, ANDs, {layers:(committed bits, state terms,
# segments)}
H = {
    'blake3-binary': (
        64,
        64,
        64,
        2,
        32,
        10416,
        {1: (11504, 10416, 1), 2: (6960, 5376, 1), 4: (3856, 2688, 1), 8: (3200, 1344, 1)},
    ),
    'blake3-ternary': (
        96,
        64,
        64,
        3,
        32,
        10416,
        {1: (11504, 10416, 1), 2: (6960, 5376, 1), 4: (3856, 2688, 1), 8: (3200, 1344, 1)},
    ),
    'blake2b': (
        192,
        144,
        64,
        4,
        48,
        36288,
        {1: (38336, 36288, 1), 2: (23000, 18432, 1), 4: (12224, 9216, 1), 8: (6848, 4608, 1)},
    ),
}
# IN,OUT committed; interior checkpoints run j fwd + j/2 bwd
H['shake128'] = (160, 128, 168, 5, 32, 46400, {6: (4816, 640, 3), 10: (3216, 640, 2), 4: (8016, 640, 5)})
from functools import lru_cache


@lru_cache(None)
def RHO(n, k, den, lam, ga):
    f = (
        lambda r_: r_ * den - lC(n, k + 2 * r_ - 1) + lC(k + int(ga * (r_ - 1)), k + r_ - 1) - lC(k + 2 * r_ - 1, r_)
        >= lam
    )
    hi = min(k, int((n / 2 - k) / 6))
    lo = 1
    if hi < 1 or not f(hi):
        return None
    while lo < hi:
        m = (lo + hi) // 2
        if f(m):
            hi = m
        else:
            lo = m + 1
    return lo


@lru_cache(None)
def rounds(size, deg, E):
    # min calls (and elements, rounds) to sum over 'size' terms, per-variable degree deg*(R-1)
    best = None
    for R in range(2, 9):
        el = deg * (R - 1)
        c = ce(el / E)
        nr = ce(math.log(size, R) - 1e-9) if size > 1 else 0
        x = (nr * c, nr * el, nr)
        if best is None or x < best:
            best = x
    return best


def run(h, lam, Fb, encB, grind, ell, app, only=None, JN=0):
    first, pay, xof, ar, dg, ands, LY = H[h]
    E = pay // Fb
    F = 8 * Fb
    salt = dg + 40
    kec = h == 'shake128'
    out = None
    for j, (cb, st, seg) in LY.items():
        if only and j != only:
            continue
        C = 500.0
        alg = 3e5
        for it in range(60):
            NI = ell * C + app
            # PIOP transcript
            c = e = r = 0

            def add(x):
                nonlocal c, e, r
                c += x[0]
                e += x[1]
                r += x[2]

            a1 = rounds(NI * seg, 2, E)
            a2 = rounds(NI * seg, 4, E)
            if j % 2 == 0 and a2[0] < 2 * a1[0]:
                [add(a2) for _ in range(j // 2)]
            else:
                [add(a1) for _ in range(j)]
            # degree-2 state rounds (weight absorbed in the left operand; weight claim deferred)
            s2 = 2560 if kec else st
            sr = min(
                (
                    (
                        rounds(ce(s2 / rm), 2, E)[0] + ce((2 * rm + 1) / E),
                        rounds(ce(s2 / rm), 2, E)[1] + 2 * rm + 1,
                        rounds(ce(s2 / rm), 2, E)[2] + 1,
                        rm,
                    )
                    for rm in range(1, 6)
                )
            )
            fin = sr[3]
            for _ in range(j):
                add(sr)
            g1, g2_ = rounds(2**15, 2, E), rounds(512, 2, E)
            ex_ = max(0, g1[2] + g2_[2] - j * (sr[2] - 1))
            add((ex_ * g1[0] // g1[2], ex_ * g1[1] // g1[2], ex_))
            l1, l2 = rounds(256, 4, E), rounds(32, 3, E)
            if not (j >= 4 and j % 2 == 0 and a2[0] < 2 * a1[0]):
                add(l1)
                add(l2)
            nco = j * sr[2] + ex_ + l1[2] + l2[2] + 2 * a2[2] + 6
            add((ce(14 / E), 14, 0))
            c += 5 if E <= 4 else 3  # final values of the sums, extra calls
            M0 = (cb - 8 * dg) * NI + ell * alg
            pads = e + 64 + 3 * j * fin // 3 + 30
            M = M0 + pads * F + 3 * (F + 64) + (F + 64) * 12
            best = None
            for qb, Qb in ((32, 64), (16, 64), (20, 80)):
                if F % qb:
                    continue
                cc = F // qb
                for mu in (9, 12, 18, 25, 27):
                    for Hh in list(range(6, 40, 2)) + list(range(40, 140, 5)):
                        kd = mu * Hh
                        w = ce(M / qb / kd)
                        leaf = (w * qb + Qb + 2 * F) / 8 + salt
                        lc = 1 + max(0, ce((leaf - first) / pay))
                        nmax = min(encB / leaf, 2**qb)
                        den = math.floor(10 * (Qb - L(w + 2 * cc))) / 10
                        if nmax < 16 * kd:
                            continue
                        t0 = ce((lam - grind) / L(nmax / kd))
                        for t in (range(t0, t0 + 7) if not JN else range(2 * t0 - 1, 2 * t0 + 14)):
                            for ga in ((3, 4, 5.5) if not JN else (3,)):
                                tb = ce((t + 1) / mu)
                                k = kd + mu * tb
                                ok = None
                                need = 2 ** ((lam - grind) / t)
                                n = ce(1.3 * k * need / t) * t
                                if JN:
                                    n = ce(k * (1.05 * need) ** 2 / t) * t
                                    rho = 0
                                    A = 1.05 * math.sqrt(k * n)
                                    ok = 1
                                for _ in range(0 if JN else 12):
                                    rho = RHO(n, k, den, lam, ga)
                                    if rho is None:
                                        break
                                    A = max(k + int(ga * (rho - 1)), k + cc * mu + rho)
                                    if n >= A * need:
                                        ok = 1
                                        break
                                    n = ce(A * need * 1.002 / t) * t
                                if ok and n > nmax:
                                    ok = None
                                if ok:
                                    d = ce(math.log(n / t, ar) - 1e-9)
                                    ok = (t, n, rho, A)
                                if not ok:
                                    continue
                                t, n, rho, A = ok
                                rr = rounds(w, 2, E)
                                rl = rounds(mu, 2, E)
                                ln = [sum(z) for z in zip(rr, rl, rounds(Hh, 2, E), rounds(qb, 2, E))]
                                tree = t * (lc + d) + ce((t - 1) / (ar - 1))
                                seeds = ce(2 * rho * Qb / 8 / xof)
                                g = ce((k + rho) * Qb / 8 / pay)
                                g2 = ce((k + cc * mu) * qb / 8 / pay)
                                hh = ce((Hh + tb) / E)
                                if JN:
                                    seeds = 0
                                    g = ce(k * JN / pay)
                                    g2 = 0
                                    hh = 0
                                    rl = (0, 0, 0)
                                dim = nco + ln[2]
                                dimb = 3
                                hints = 3
                                qel = 2 * (j * 20 + 60) + 2 * 2 * 110
                                df = ce((dim + dimb + hints) / E)
                                tr = (
                                    c
                                    + ln[0]
                                    + (3 if E < 8 else 2)
                                    + rr[0]
                                    + 1
                                    + rl[0]
                                    + df
                                    + ce((64 + salt + dg) / pay)
                                    + 3
                                )
                                tot = tree + seeds + g + g2 + hh + tr
                                R = r + ln[2] + rr[2] + rl[2] + 4
                                al = (
                                    (t * d + R) * 8 * dg
                                    + R * (5 if E <= 4 else 8) * F
                                    + qb * 17 * F
                                    + rho * Qb * (10 if w <= 250 else 18)
                                    + t * leaf * 8
                                    + t * 8 * F
                                    + qel * F
                                    + 60 * F
                                )
                                by = (
                                    t * (leaf + d * (ar - 1) * dg)
                                    + (k + rho) * Qb / 8
                                    + (k + cc * mu) * qb / 8
                                    + (Hh + tb + e + rr[1] + rl[1] + 10 + 3 + ln[1] + dim + dimb + hints) * Fb
                                    + 200
                                    + 2 * R
                                )
                                if JN:
                                    by += k * JN - (k + rho) * Qb / 8 - (k + cc * mu) * qb / 8 - (Hh + tb) * Fb
                                cand = (
                                    tot + al / cb * 0.25,
                                    tot,
                                    al,
                                    dict(
                                        j=j,
                                        k=k,
                                        mu=mu,
                                        w=w,
                                        q=qb,
                                        Q=Qb,
                                        t=t,
                                        lgn=round(L(n), 1),
                                        rho=rho,
                                        A=A,
                                        bits=round(L(n / A), 2),
                                        leaf=int(leaf),
                                        tree=tree,
                                        seeds=seeds,
                                        g=g,
                                        g2h=g2 + hh,
                                        tr=tr,
                                        kB=round(by / 1000, 1),
                                        Mbit=round(M / 1e6, 2),
                                        MAND=round(NI * ands / 1e6, 1),
                                        encMiB=round(n * leaf / 2**20),
                                        alg=round(al / 1e6, 2),
                                        paths=t * d + ce((t - 1) / (ar - 1)),
                                        lgh=round(L(n * (lc + 1 / (ar - 1))), 1),
                                    ),
                                )
                                if best is None or cand[0] < best[0]:
                                    best = cand
            if best is None:
                break
            done = abs(best[1] - C) < 2 and best[1] <= C + 0.5 and abs(best[2] - alg) < 0.02 * alg
            if done:
                break
            C = best[1] if it < 6 else max(best[1], (C + best[1]) / 2)
            alg = best[2]
            if it > 9:
                break
        # assumed: the calls per input that the last iteration started from
        if best:
            best[3].update(assumed=round(C), converged=done)
        if best and (out is None or best[1] < out[1]):
            out = best
    return out


# application calls are counted in BLAKE3 calls; SHAKE128 takes 0.4 of them. Level 153 leaves 128 bits after a union
# bound over 2^25 steps.
HS = ('blake3-ternary', 'blake3-binary', 'shake128')
sc = lambda h, a: a * 2 // 5 if h == 'shake128' else a
J = [(h, 128, 16, 28, l, sc(h, a), None, 0) for l, a in ((1, 0), (2, 0), (2, 1000), (2, 4000)) for h in HS]
J += [(h, 153, 20, 28, l, sc(h, a), None, 0) for l, a in ((1, 0), (2, 0), (2, 1000)) for h in HS]
J += [('blake3-ternary', 128, 16, e, l, 0, None, 0) for e in (26, 30) for l in (1, 2)] + [
    ('blake2b', 256, 32, 28, l, 0, None, 0) for l in (1, 2)
]
J += [('blake3-ternary', 128, 16, e, l, 0, 1, 0) for e in (28, 30) for l in (1, 2)] + [
    ('blake3-ternary', 128, 16, 28, l, 0, None, b) for b in (16, 24) for l in (1, 2)
]


def job(x):
    h, lam, Fb, e, l, a, only, JN = x
    r = run(h, lam, Fb, 2**e, 20, l, a, only, JN)
    # fmt: off
    return ' '.join(map(str, [
        h, lam, 'encoded 2^%d' % e, 'inputs', l, 'application', a, 'layers', only or 'best', 'Johnson word', JN,
        'calls', r[1],
    ] + [f'{x}={y}' for x, y in r[3].items()]))
    # fmt: on


if __name__ == '__main__':
    from multiprocessing import Pool

    with Pool(int(os.environ.get('JOBS', 1))) as p:
        for x in p.imap(job, J):
            print(x, flush=True)
