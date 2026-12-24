# Cut with a Dirichlet window: shares flagged below and above the band, both signs
import numpy as np, math


def cheb(N, x):
    return np.where(
        abs(x) <= 1, np.cos(N * np.arccos(np.clip(x, -1, 1))), np.cosh(N * np.arccosh(np.maximum(abs(x), 1)))
    )


for t1, t2, N in [
    (0.26, 0.30, 400),
    (0, 0.1, 160),
    (0.5, 1.5, 16),
    (1.3, math.pi / 2, 112),
    (7.4e-4, 8.5e-4, 16 * 12000),
    (7.4e-5, 8.5e-5, 16 * 200000),
]:
    D = (t2 - t1) / 2
    N1 = N // 8 + 1
    Np = 1 << math.ceil(math.log2(9 * N1))
    x = np.pi * np.arange(Np) / Np
    fl = np.minimum(x, np.pi - x) <= t1 + D
    de = 36 * math.exp(-N * (t2 - t1))

    def sh(th, dirich=True):
        u = th - x
        s = np.sin(u)
        d = np.where(abs(s) < 1e-14, 1, np.sin(N1 * u) / (N1 * np.where(abs(s) < 1e-14, 1, s))) if dirich else 1
        p = (cheb(N, np.cos(u) / math.cos(D)) * d) ** 2
        return p[fl].sum() / p.sum(), p[~fl].sum() / p.sum()

    lo = max(sh(s * t)[1] for t in np.linspace(0, t1, 7) for s in (1, -1))
    hi = max(
        sh(s * t)[0]
        for t in np.r_[np.linspace(t2, min(2 * t2, math.pi / 2), 7), np.linspace(t2, math.pi / 2, 5)]
        for s in (1, -1)
    )
    print(
        t1,
        round(t2, 6),
        N,
        "delta %.2e lost low %.2e passed high %.2e; control no Dirichlet factor, lost low %.2e"
        % (de, lo, hi, sh(t1, False)[1]),
        flush=True,
    )
