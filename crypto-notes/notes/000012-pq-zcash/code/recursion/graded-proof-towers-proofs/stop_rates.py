# Section 4: abort rates from Lemma (stop), Assumption (coin tests) and Lemma 10. Prints log2 of each bound.
from math import exp, log2


def part_a(c1, searches, x):
    """searches: pairs (ground bits w, mean number of tries m)."""
    bound = exp(-3 * x * c1)
    for w, m in searches:
        assert x * m < 1
        bound *= exp(-4 * x * 2**w) / (1 - x * m)
    return bound


def part_b(c1, w):
    return exp(-2.94 * c1 / 2**w)


def show(name, stop, other):
    print('%s: stop %.2f, alpha %.2f' % (name, log2(stop), log2(stop + other)))


for columns, points in ((53248, 17), (55296, 15)):
    bits = [9] * 2 + [10] * 30 + [11] * 14 + [12] * 27 + [17, points]
    searches = [(w, 2**w / (1 - 2**-15)) for w in bits]
    searches.append((11, 2**13))  # the fifteenth search of 11 bits is the round of test (N2)
    show('wallet proof of %d columns' % columns, part_a(10 * columns, searches, 0.93 * 2**-17), 2**-30.2 + 2**-360)
show('batch', part_b(8 * 2**21, 20), 48 * 2**-64 + 3157 * 2**-128 + 2**-83)
show('top', part_b(7 * 2**20, 20), 2**-86)

# The abort term m' (9/8 alpha')^j over 2^24.3 blocks of 32 closes, at the rates as the page rounds them.
for name, alpha in (('tops', 2**-29), ('batches, one to a top', 2**-58.4)):
    terms = tuple(24.3 + 5 + j * log2(9 / 8 * (alpha + 2**-68)) for j in (1, 3))
    print('%s, 2^29.3 Makes: one attempt %.2f, three attempts %.2f' % (name, *terms))
