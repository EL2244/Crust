# The losses of Theorem 2 and of Theorem 11 at lambda = 128, from their formulas.
from math import ceil, log2

lam = 128
c = 5 * lam ** 2
for e in 20, 28, 29, 30:
    r = ceil(e / log2(lam))
    print(f'N = w = 2^{e}: Theorem 2 loses 2^{10 + 4 * e}, Theorem 11 loses 2^{r * log2(32 * c * (r + 1) ** 2):.1f}')
