# Numerical checks of elementary steps in Lemma 3 and Theorems 3 and 4.
import numpy as np
from scipy.stats import binom

y = np.linspace(0, 400, 400001)
for lam in (84, 104, 128):
    A = lam - 1.05
    N = 2.0 ** (lam - 8)
    h = -np.expm1(-N * 2.0**-y)
    x = N * 2.0**-A
    l = -np.expm1(-x) - np.log(2) * x * np.exp(-x) * (y - A)
    print(
        'lambda',
        lam,
        'tangent below the curve',
        (h - l).min() > -1e-12,
        'value above 2^-7+2^-20',
        -np.expm1(-x) > 2**-7 + 2**-20,
    )
    assert (h - l).min() > -1e-12 and -np.expm1(-x) > 2**-7 + 2**-20
bad = 0
for m in (1, 2, 5, 30, 300):
    for k in (1, 2, 5):
        for p in (0.001, 0.05, 0.3, 0.9, 1):
            X = np.arange(m + 1)
            z = k - 1 + m * p
            bad += (binom.pmf(X, m, p) / (k + X)).sum() > -np.expm1(-z) / z + 1e-12
print("binomial bound, violations", bad)
assert bad == 0
P = np.linspace(1e-6, 1, 10**6)
print('largest ratio', np.max((P + (1 - P) * np.exp(-64 * (1 - P))) / P))
