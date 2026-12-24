"""What the covering with 18 sets saves at 9 of 13 (proofs/pingo-keys.md, section 6).

Run: python3 shared_keys_cover.py   (under a minute)
The pad B grows as the root of the variance of a rest. At equal deviations the format passes equally often, so the attempts follow the level.
Control: the covering with 19 sets returns the level and the attempts of its row.
"""
from math import ceil, exp, expm1, sqrt

import _pingo as model
from _shared_keys import combinations, covering, np

SHORT = (6870, 1403, 6060, 3701, 6603, 7347, 5711, 2556, 999, 8024, 3818, 6207, 5589, 4857, 7526, 1950, 3981, 6963)
B, FIRST, SECOND = 0.1015, 112500, 23250


def rests(listed=None):
    """Mean and largest variance of a rest over all active sets, in stock keys."""
    lack = covering(13, 9, listed)
    var = [((lack >> i & 1 == 0) / np.bitwise_count(sum(1 << j for j in x) & ~lack)**2).sum() / 2816 for x in combinations(range(13), 9) for i in x]
    return np.mean(var), max(var)


passes = model.pad(9, 13, 1, model.STOCK, FIRST, SECOND)[1]
attempts = lambda top: exp(top) / -expm1(-model.WINDOW) / passes
long_, short, top = rests(), rests(SHORT), model.exact(9, 4, B)[0]
print(f"19 sets | variance {long_[0]:.3f} in the mean, {long_[1]:.3f} at most | B {B} | level {top:.2f} | attempts {attempts(top):.1f} (control: 2.86 and 20.3)")
assert (top, round(attempts(top), 1)) == (2.86, 20.3)
for name, x, y in (("mean", long_[0], short[0]), ("largest", long_[1], short[1])):
    b = ceil(B * sqrt(y / x) * 1e4) / 1e4
    new = model.exact(9, 4, b)[0]
    print(f"18 sets, by the {name} variance {y:.3f} | B {b} | level {new:.2f} | attempts {attempts(new):.1f} | saved {100 * (1 - exp(new - top)):.1f}%")
