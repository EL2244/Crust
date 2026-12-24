# Numerical check of the logarithmic-growth cascade at four sizes (theta=1, exact first moment, real water-filling =
# lower bound on bits)
import numpy as np

for q, lam, lM in ((410, 270, 26), (410, 410, 30), (1700, 1000, 30), (13200, 9000, 36)):
    C = 5 * q
    l = q + 5
    L = np.log2(C) - 7
    a = L * L / (2 * (lam + l + L))
    sg = np.ceil(np.log2(C))
    w = int(np.ceil(L / a))
    J0 = 3 * w
    M = 2.0**lM
    J1 = int(np.ceil(np.log2(a * M / (8 * sg)) / a))
    n = np.ceil(2 ** (a * np.arange(J1)))
    o = 3 + np.ceil(np.log2(n + 1))
    cs = np.cumsum(sg * n + o)
    rho = 2.0**-sg
    worst = 1e18
    for j in list(range(0, J1, max(1, J1 // 300))) + [J1]:
        sup = cs[j] if j < J1 else M + cs[-1]
        if sup <= (C - 4) * J0 - l - 1:
            continue
        bud = (sup + J0 * (l + 5)) / C
        nn = n[:j]
        lo, hi = 0, nn.max()
        for _ in range(60):
            t = (lo + hi) / 2
            c = np.clip((t - nn * rho) / (1 - rho), 0, nn)
            if c.sum() < bud:
                lo = t
            else:
                hi = t
        c = np.clip((hi - nn * rho) / (1 - rho), 0, nn)
        worst = min(worst, np.sum(np.log2(nn / (c + (nn - c) * rho))))
    print(
        q,
        lam,
        lM,
        'v',
        1 + J0 + J1,
        'bound',
        round(np.log2(a * M) / a + 3 * (L / a + 1) + 2),
        'M/C',
        int(M / C),
        'bits',
        round(worst),
        'need',
        lam + l,
        'p ok',
        n.sum() + J0 + 1 <= M / (4 * np.log2(C)) + 1 + J0 + J1,
    )
