# The figures of Section G, and a toy test of Lemma 1(b) in which light blocks have flip fraction zero.
# Counts, errors and bounds are base-2 logarithms throughout the first part: k=4 is arity 16, and c=3 is 8 calls per
# sealed leaf.
from math import log2, sqrt, ceil, log
import numpy as np

ls = lambda *a: max(a) + log2(sum(2 ** (x - max(a)) for x in a))


def solve(f):
    lo, hi = 1, 400
    for _ in range(90):
        m = (lo + hi) / 2
        if f(m) > -1:
            hi = m
        else:
            lo = m
    return round(lo, 2)


n = 2048


def B(q, qC, N, ep, sg, k=4):  # delta_ro of Theorem 1, with round error 2^-ep and sg-bit digests
    Q = ls(q, qC)
    I = ls(ls(Q, N) - sg, k + Q - n)
    return 3 + 2 * ls(q + ls(-ep, I) / 2, qC + I / 2)


def view(Q, N, sg, c=3):
    return ls(c + 1 + N + (Q - sg) / 2, 1 + Q + (N - sg) / 2)  # delta_view


# seconds per hash call and per merged transaction, as measured in hiding-binary-iop, Section 6.1
CALL = 13e-9
AGG = 0.073
LEVEL = (0.997, 1.190, 1.190, 0.873, 2.380)  # seconds per proof at levels 1 to 5, from the same section
CHAIN = 5 * 2048  # calls in the prototype's chain from the seed to the generator's key
yr = lambda tps: log2(tps * 365.25 * 86400)
print("year", yr(100), yr(50000))
qP = {"P1": 27.6, "P2": 26.7}  # calls per attempt, and a bound on the number of rounds, from shapes.out
MU = {"P1": 64, "P2": 68}
for nm, ep, sg in (("P1", 128, 256), ("P2", 256, 384)):
    q = solve(lambda q: B(q, 0, 0, ep, sg))
    m = 3 * sg + 256
    print(
        nm,
        "q",
        q,
        "eps",
        solve(lambda q: 3 + 2 * q - ep),
        "coll",
        solve(lambda q: 3 + 3 * q - sg),
        "classical",
        solve(lambda q: ls(q - ep, 2 * q - sg - 1)),
    )
    for N in (yr(100), yr(50000)):
        qC = N + qP[nm]
        Q = ls(q, qC)
        d0 = ls((3 + Q - n) / 2, Q + 9 - n / 2, Q - 848, m - 2953)
        ds = ls(log2(4 / 3) + d0, log2(5) + 1.5 * Q - n / 2)
        print(
            "  N",
            round(N, 2),
            "qC",
            round(qC, 2),
            "q half",
            solve(lambda x: B(x, qC, N, ep, sg)),
            "B at q=0",
            round(B(-500, qC, N, ep, sg), 1),
            "B at q=mu*N",
            round(B(N + log2(MU[nm]), qC, N, ep, sg), 1),
            "view at q",
            round(view(Q, N, sg), 1),
            "N'",
            round(1 + N + (Q - sg) / 2, 1),
            "delta*",
            round(ds, 1),
            "remainder of Corollary 2",
            round(log2(7) + 1.5 * Q - n / 2, 1),
            "tau bits",
            ceil(4 * Q),
        )
        print(
            "    seeds: view at c=9",
            round(view(Q, N, sg, log2(9)), 2),
            "with the chain",
            round(view(Q, N, sg, log2(9 + CHAIN)), 2),
            "term for 256-bit seeds",
            round(1 + Q + (N - 256) / 2, 1),
        )
    for L in (1, 2, 3, 4, 6, 8, 11):
        print("  levels", L, solve(lambda q: log2(L) + B(q, 0, 0, ep, sg)))
    # 9.9: merging work at P2 over P1, from the same section
    w = log2(AGG / CALL) + (log2(9.9) if nm == "P2" else 0)
    for tps in (100, 50000):
        t = yr(tps) + w + 1
        print(
            "  typed levels: steps per tx",
            round(w, 2),
            "t",
            round(t, 2),
            "six-level bound from honest work",
            round(log2(6) + B(t, 0, 0, ep, sg), 1),
        )
        # canonical caps at k=16: 17^(5-l) extractions at level l for each final proof of 1,024 transactions
        caps = sum(17 ** (4 - i) * s for i, s in enumerate(LEVEL)) / 1024
        t = yr(tps) + w + log2(1 + caps / AGG)
        print(
            "    canonical caps: t",
            round(t, 2),
            "level 0 alone",
            round(B(t, 0, 0, ep, sg), 1),
            "six levels",
            round(log2(6) + B(t, 0, 0, ep, sg), 1),
        )
    print(
        "  ceilings circuit: coll",
        sg / 5,
        "key256",
        64,
        " memory: coll",
        round(sg / 3, 1),
        "nD=Q t25",
        round(min(sg / 3, 128) - 25, 1),
    )
print("canonical cap at level 1 over the number of proofs there", round(17**4 / 64))
for N in (yr(100), yr(50000)):
    r = [round(x, 1) for x in (128 - N / 2, 128 - N / 2 - 25, (128 - N / 6) / 2)]
    print("ceilings for any of N 256-bit secrets, N", round(N, 2), r)
print("needs: P1 2^64", B(64, 0, 0, 132, 256), " P2 2^128", B(128, 0, 0, 261, 389))
print("steps in the 0.18 s of a wallet proof", round(log2(0.18 / CALL), 1))
print("folding error with 64 claims", log2(64) - 192, log2(64) - 320)
print("910 transactions: levels at arity 2, 3", ceil(log(910, 2)) + 1, ceil(log(910, 3)) + 1)
# toy: one cell per point, 2 points, L values; property = heavy point holds a value in a set of density I1, or light
# point in a set of density I0.
# A classical mark, written adaptively from a measured work qubit, picks the point; at most q heavy steps among T.
rng = np.random.default_rng(3)


def ru(d):
    z = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    return np.linalg.qr(z)[0]


def trial(L, h, l, T, q, ph):
    d = L + 1
    z = np.r_[np.ones(L) / sqrt(L), -1]
    C = np.eye(d) - np.outer(z, z)
    s = np.zeros((d, d, 2), complex)
    s[L, L, 0] = 1
    br = {(): s}
    for t in range(T):
        nb = {}
        for k, v in br.items():
            v = v @ ru(2).T
            for b in (0, 1):
                w = np.zeros_like(v)
                w[:, :, b] = v[:, :, b]
                heavy = b == 1 and sum(x[1] for x in k) < q
                ax = 0 if heavy else 1
                w = np.moveaxis(w, ax, 0)
                w = np.tensordot(C, w, 1)
                for a in range(d):
                    if ph:
                        w[a] *= -1 if a < (h if heavy else l) else 1
                    else:
                        w[a] = w[a] @ ru(2).T
                w = np.moveaxis(np.tensordot(C, w, 1), 0, ax)
                nb[k + ((b, int(heavy)),)] = w
        br = nb
    M = np.zeros((d, d), bool)
    M[:h, :] = True
    M[:, :l] = True
    p = sum((abs(v[M]) ** 2).sum() for v in br.values())
    return p, 8 * (q * sqrt(h / L) + T * sqrt(l / L)) ** 2


for L, h, l, T, q in ((64, 2, 0, 8, 1), (64, 1, 0, 8, 2), (128, 1, 0, 7, 3), (256, 8, 0, 6, 1)):
    r = max(trial(L, h, l, T, q, ph)[0] for ph in (0, 1) for _ in range(3))
    print("toy", L, h, l, T, q, "max p", round(float(r), 4), "bound", round(8 * (q * sqrt(h / L)) ** 2, 4))
