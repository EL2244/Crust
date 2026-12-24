# The two-challenge variant, and three-challenge sets for small budgets and for level 256.
from bounds import *
import search


def two(Nc, lam, B, b=20, node=32, salt=64):
    best = None
    for s in (16, 17, 18, 19, 20):
        for c in range(5, 9):
            f = s * c
            F = 2.0**f
            for cpl in (1, 2, 3):
                m = ceil(Nc / cpl)
                cu = ceil(3360 * cpl / s)
                al = ceil(7168 * cpl / s)
                cp = 4 * ceil(256 / s) * cpl
                for eta in (1, 2, 4):
                    for phi in (1, 2):
                        for t in range(14, 60):
                            k2 = ceil(7936 * cpl / s) + t
                            for ac in (4, 6, 8, 12, 16, 24):
                                ps = ceil(cp / ac)
                                ag = ceil(al / ps)
                                a0 = ac + ag
                                sc = ceil(cu / ag)
                                st = m * (ps + sc) + sc * (3 * c - 2) + (ps - sc) * (2 * c - 1)
                                e0 = eta * k2 // max(a0, t + 1)
                                for e in range(max(2, e0 - 2), e0 + 4):
                                    if gcd(e, 2**s - 1) > 1:
                                        continue
                                    nQ = ceil(st / (e - 1))
                                    ks = max(eta * k2, e * a0, e * (t + 1))
                                    P = e * ac
                                    D = ks + P
                                    rq = nQ + (1 + phi) * c
                                    n1 = min(2**s - eta, B * 8 / s / ((m + f) / eta + rq))
                                    n1 = eta * t * int(n1 // eta // t)
                                    A = floor(n1 * 2 ** (-(lam - b) / t)) + 1
                                    if A * A <= n1 * (D + 2 * e) * 1.002 or A < D + P + e:
                                        continue
                                    L1 = Cor(n1, D + 2 * e, A)
                                    e1 = (
                                        L1 * ((3 * (m + c) + D / e + e + ps + 3) / F * 1.001 + 60 * Nc / F**phi)
                                        + MCA(n1, D + e, A, m + f + nQ + 2) / F**phi
                                    )
                                    if -lg(e1) + b < lam:
                                        continue
                                    ns = min(eta, 2)
                                    cB, cS, v = (ceil(x / 8) for x in (s * (m + f), s * rq, f * (s * k2 + phi * D + e)))
                                    fl = t * (cB + cS + ns * salt) + v + 38
                                    pn = t * dep(n1 / t)
                                    by = fl + pn * node
                                    if best is None or by < best[0]:
                                        best = (
                                            by,
                                            'KB %.1f (%.1f with implied symbols left out) calls %d'
                                            % (
                                                by / 1e3,
                                                (by - (s + phi) * t * f / 8) / 1e3,
                                                t
                                                * (b3(salt + cB) + b3(salt + cS) + 1 if eta > 1 else b3(salt + cB + cS))
                                                + pn
                                                + b3(node * t)
                                                + b3(node + v)
                                                + 3,
                                            ),
                                            dict(
                                                s=s,
                                                f=f,
                                                m=m,
                                                cpl=cpl,
                                                eta=eta,
                                                phi=phi,
                                                t=t,
                                                e=e,
                                                a0=a0,
                                                ps=ps,
                                                D=D,
                                                n1=n1,
                                                A=A,
                                                L1=L1,
                                                b1=max(0, ceil(lam + lg(e1))),
                                            ),
                                        )
    return best[1:]


def J(j):
    return two(*j[1:]) if j[0] == 'two' else search.three_coin(*j[1:])


if __name__ == '__main__':
    import os
    from multiprocessing import Pool

    jobs = [('two', N, l, 512e6) for l in (100, 128) for N in (140, 500, 1000, 2016)] + [
        ('three', N, l, B) for N in (500, 2016) for l in (100, 128) for B in (64e6, 128e6)
    ]
    jobs += [('three', N, 256, 512e6, [(18, 14), (18, 15), (19, 14)], 48, 96) for N in (140, 500, 1000, 2016)]
    with Pool(int(os.environ.get('JOBS', 1))) as p:
        for j, x in zip(jobs, p.imap(J, jobs)):
            print(j[1:] if j[0] == 'three' else j, x, flush=True)
