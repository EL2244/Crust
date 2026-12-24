"""The least margin of views before one keyed view (proofs/varve-chain-waits.md).
Run: python3 calc/chain/margin_of_views.py. Under the premise on leaders a margin j is passed only if the leaders of j + 2 views in a row are all corrupt."""
from fractions import Fraction
from math import comb


def few(n, f, most):
    """The chance that m uniform draws from n parties take at most f values, for m up to most."""
    seen, out = [Fraction(1)] + [Fraction(0)] * f, [Fraction(1)]
    for _ in range(most):
        seen = [seen[d] * d / n + (seen[d - 1] * (n - d + 1) / n if d else 0) for d in range(f + 1)]
        out.append(sum(seen))
    return out


print("margin j: leaders in turn; drawn leaders, least j for 2^-40 and 2^-64, fixed ahead and corrupted once named")
for n in (7, 25, 37, 100):
    f = (n - 1) // 3
    fixed, named = [Fraction(f, n) ** m for m in range(120)], few(n, f, 120)
    assert all(fixed[m] <= named[m] <= min(1, comb(n, f) * fixed[m]) for m in range(120)) and named[f] == 1
    least = [[next(j for j in range(118) if run[j + 2] <= Fraction(1, 2 ** bits)) for bits in (40, 64)] for run in (fixed, named)]
    plan = [[next(j for j in range(118) if 2 ** 14 * run[j + 2] <= Fraction(1, 2 ** bits)) for bits in (40, 64)] for run in (fixed, named)]
    print(f"N={n}: in turn {f - 1}; fixed {least[0]}; corrupted once named {least[1]}; over 2^14 keyed views {plan[0]}, {plan[1]}")
