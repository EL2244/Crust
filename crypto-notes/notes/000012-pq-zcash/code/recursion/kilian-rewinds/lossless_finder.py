# Lossless finder: E_theta sigma(lam d) >= d on [delta,1-delta], delta=2^-r; the least ratio is at least 1.
from math import sqrt, log
import numpy as np

for l in [1, 7, 100, 1e4, 2.0**30]:
    for r in [1, 2, 5, 20, 78]:
        de = 2.0**-r
        Y = lambda z: sqrt(2 * l * z) + 2 * z
        th = np.concatenate([np.logspace(-r * 0.30103 - 2, 0, 6001)])
        wt = np.diff(np.concatenate([[0], th]))
        lam = np.maximum(Y(log(2)) / np.maximum(de, th / 2), 2 * Y(r * log(2)))
        ds = np.concatenate(
            [np.logspace(-r * 0.30103, -0.30103, 200), 1 - np.logspace(-0.30103, -min(r, 45) * 0.30103, 200)]
        )
        m = 1e9
        for d in ds:
            y = lam * d
            fail = np.exp(l * (np.log1p(y / l) - y / l)) if l < 1e6 else np.exp(-y * y / (2 * (l + y)))
            if d <= 0.5:
                m = min(m, (wt * (1 - fail)).sum() / d)
            else:
                m = min(m, (1 - d) / max((wt * fail).sum(), 1e-300))
        print(
            'l %g r %d least ratio %.3g, mean intensity/(r sqrt l) %.3f' % (l, r, m, (wt * lam).sum() / (r * sqrt(l)))
        )
