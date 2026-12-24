# Three scales: the cube of the points off the cube in one merge (Theorem 4), the bounds of Theorem 8 at a given
# field, and the grinding that the curves' rounds of Theorem 27 would need for an error of 2^-256.
import re
from math import log2

points = int(re.search(r'points along the curves +(\d+)', open('queries.out').read())[1])
print('one merge: points off the cube 2^%.2f, cubed 2^%.2f' % (log2(points), 3 * log2(points)))


def error(sigma):
    """log2 of the first term of Appendix A's bound on epsilon."""
    return 1 + sigma * log2(13 / 16)


sigma = 128 // 3
print(
    'Theorem 8, 128-bit field: sigma %d, eta 2^%d, bound on epsilon at least 2^%.2f' % (sigma, 1 - sigma, error(sigma))
)
sigma = next(s for s in range(1, 1000) if error(s) <= -128)
print('Theorem 8, epsilon 2^-128: sigma at least %d, field of at least %d bits' % (sigma, 3 * sigma))

for step, nodes in ((3, 112), (5, 28)):
    bits = 128 - log2(nodes * 2048)
    print('step %d over GF(2^128): error 2^-%.2f, grinding for 2^-256: %.2f bits' % (step, bits, 256 - bits))
