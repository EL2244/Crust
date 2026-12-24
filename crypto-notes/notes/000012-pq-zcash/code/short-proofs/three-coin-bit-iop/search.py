# Parameter search for the three-challenge proof: the smallest body for a number of hash calls, a level and a memory
# budget.
from math import ceil, floor, gcd, log2 as lg, sqrt


def john(n, D, mu):
    a = sqrt(D / n) * (1 + 1 / (2 * mu))
    rho = D / n
    return a, (a - rho) / (a * a - rho)


def Eord(n, D, a, l):  # log2 of the number of bad values in Fact M
    mu = max(3, ceil(1 / (2 * (a * n / sqrt(n * (D - 1)) - 1))))
    return lg(8 / 3 * l * n * n * (mu + 0.5) ** 3 / (D - 1))


# mean number of sibling nodes on t Merkle paths, one in each unbalanced subtree of n/t leaves
def path(n, t):
    h = floor(lg(n / t))
    fr = n / t / 2**h
    return t * (h + 2 * (fr - 1) / fr)


def three_coin(Nc, lam, B, fields=None, node=32, salt=64, b=20):
    best = None
    for s, c in fields or [(16, 7), (16, 8), (17, 7), (18, 6), (18, 7), (19, 6), (19, 7), (20, 6), (21, 6)]:
        f = s * c
        for k0 in (512, 1024, 2048):
            cc = 8192 // k0
            for a in range(1, 8):
                m2 = s * a
                cpl = (m2 - 1) // cc
                if cpl < 1:
                    continue
                m = ceil(Nc / cpl)
                mu_ = cpl * cc + 1
                if m < 40:
                    continue
                ncopy = cpl * max(1, 1024 // k0) + 1
                n0 = max(ceil(k0 / s), min(k0, 1024) // 256 * ceil(256 / s))
                n1c = ceil(k0 / 2 / s)
                for eQ in (1, 2, 4):
                    for ln1 in [x / 4 for x in range(60, 4 * s + 1)]:
                        n1 = 2**ln1
                        if (
                            n1 * eQ > 2**s
                            or n1 * s * (m + f) / 8 > B
                            or (n1 * s * (m + f) * 2.5 / 8 < B / 6 and n1 * eQ * 1.01 < 2**s)
                        ):
                            continue
                        N1 = n1 * eQ
                        for mu1 in (4, 10, 30):
                            for t1 in range(15, 170):
                                tail = ceil(t1 / a)
                                k2 = k0 + tail
                                k = a * k2
                                ext = 1024 + (tail if k0 == 512 else 0)
                                # quick prune on t1
                                aq, _ = john(N1, eQ * k * 1.15, mu1)
                                if aq >= 0.8:
                                    break
                                tq = (lam - b + 5) / -lg(aq)
                                if t1 < tq - 2 or t1 > tq + 2:
                                    continue
                                g = ceil((t1 + 1) / mu_)
                                sc = ceil(n1c / g)
                                s0 = ceil(n0 / g)
                                st = m * (s0 + sc) + sc * (3 * c - 2) + (s0 - sc) * (2 * c - 1)
                                e0 = eQ * k // (g * mu_)
                                for e in range(max(3, e0 - 2), e0 + 5):
                                    if gcd(e, 2**s - 1) > 1:
                                        continue
                                    kQ = max(eQ * k, e * g * mu_)
                                    P = ncopy * g * e
                                    D = kQ + P
                                    a1, L1 = john(N1, D + 2 * e, mu1)
                                    if a1 >= 0.8 or a1 * N1 < D + P + 2 * e:
                                        continue
                                    rQ = ceil(st / (e - 1)) + 3 * c
                                    rB = m + f
                                    e1 = -lg(L1 * (2 * (4 * m + 3 * c) + 2 * D / e + 3 * e) / 2**f)
                                    if e1 + b < lam:
                                        continue
                                    m2p = m2 + 2 * ceil(D / k2)
                                    enc1 = n1 * s * rB / 8 + N1 * s * rQ / 8
                                    if enc1 > B:
                                        continue
                                    n2 = min((B - enc1) / (m2p * f / 8), 2**21)
                                    if n2 < 8 * k2:
                                        continue
                                    for sq, mu2 in [(0, 1.5), (0, 2), (0, 3), (0, 5), (0, 10), (1, 10), (1, 30)]:
                                        if sq:
                                            a2, L2p = john(n2, k2 + ext, mu2)
                                            rho = k2 / n2
                                            L2 = (a2 - rho) / (a2 * a2 - rho)
                                            x = L2p * m2p / 2**f
                                        else:
                                            a2, L2 = john(n2, k2, mu2)
                                            x = 2 ** (Eord(n2, k2, a2, m2p - 1) - f)
                                        if a2 >= 0.8 or a2 * n2 < k2 + ext + (s + 2) * t1:
                                            continue
                                        eps2 = L2 * (a1**t1 + (4 * m2p + (s + 2) * t1) / 2**f) + x
                                        if -lg(eps2) + b < lam:
                                            continue
                                        t2 = ceil((lam - b) / -lg(a2))
                                        ns = 1 if eQ == 1 else 2
                                        c1 = t1 * s * (rB + rQ) / 8
                                        c2 = t2 * m2p * f / 8
                                        m3 = (2 * k2 + ext) * f / 8
                                        S = (4 * m2p + e) * f / 8
                                        p = (path(N1, t1) + path(n2, t2)) * node
                                        by = c1 + c2 + m3 + S + p + t1 * ns * salt
                                        if best is None or by < best[0]:
                                            # fmt: off
                                            best = (
                                                by,
                                                "KB %.1f s%d f%d k2 %d a%d m2' %d m %d rQ %d eQ%d g%d e%d P%d n 2^%.2f,2^%.2f t %d,%d mu %s b1 %.0f c1 %.1f c2 %.1f m3 %.1f S %.1f p %.1f"
                                                % (
                                                    by / 1e3, s, f, k2, a, m2p, m, rQ, eQ, g, e, P, ln1, lg(n2), t1, t2,
                                                    (mu1, sq, mu2), lam - e1, c1 / 1e3, c2 / 1e3, m3 / 1e3, S / 1e3,
                                                    p / 1e3,
                                                ),
                                            )
                                            # fmt: on
    return best[1] if best else None


def W(j):
    return three_coin(*j)


if __name__ == '__main__':
    import os
    from multiprocessing import Pool

    J = [(Nc, lam, B) for Nc in (140, 500, 1000, 2016) for lam in (100, 110, 128) for B in (256e6, 512e6)] + [
        (2016, lam, 1024e6) for lam in (100, 110, 128)
    ]
    J += [(Nc, 110, 512e6, None, nd, sl) for Nc in (140, 500, 1000, 2016) for nd, sl in ((48, 64), (64, 96))]
    with Pool(int(os.environ.get('JOBS', 1))) as p:
        for j, x in zip(J, p.imap(W, J)):
            print(j, x, flush=True)
