"""The rounding floor(p x / q) at p = (q - 1) / 8 against the uniform distribution on p values (proofs/stateless-dealing.md).

Run: python3 dealing_lowest_value.py
The lowest value has chance 9 / q in place of 1 / p, and all others are equally likely. So the count of the lowest value
is sufficient, and the best advantage is the distance of two binomial distributions. A query gives 256 values.
"""
import numpy as np
from scipy.stats import binom

q = 8380417
p = (q - 1) // 8
cells = np.bincount(p * np.arange(q, dtype=np.int64) // q)
print("cells:", len(cells), "; the lowest holds", cells[0], "; the others", sorted(set(cells[1:].tolist())))
k = np.arange(20000)
distance = lambda n, a: abs(binom.pmf(k, n, a) - binom.pmf(k, n, 1 / p)).sum() / 2
for bits in (15, 17, 18, 19, 20, 22):
    print(f"2^{bits} queries: advantage {distance(256 * 2**bits, 9 / q):.2f}")
print(f"control, a count of a value with eight residues, 2^22 queries: {distance(256 * 2**22, 8 / q):.2f}")
