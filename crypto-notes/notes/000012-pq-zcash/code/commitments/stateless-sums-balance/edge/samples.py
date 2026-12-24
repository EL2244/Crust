"""What Theorem 1 leaves to the implementation and to the model of cost (C.4, C.5). Values are logarithms to base 2.
Bias: the cost per query of reducing strings with b spare bits modulo q, and where it reaches 1 for 64-bit words.
Failures: the number of halves at which E/2 times the estimated rate reaches 1.
Samples: the session instance at h honest keys, under the primal attack with up to 4n samples, and under the
algorithms of many_samples.py with unlimited samples. Coded BKW has ideal quantizers and runs on the least dimension."""

import os
import re
from math import ceil, e, exp, log2, pi, sqrt
from params import KEYS, ROWS, Set

here = os.path.dirname(os.path.abspath(__file__))
path = os.path.join(here, '..', '..', '..', 'delivery', 'lwe-diversified-addresses', 'many_samples.py')
source = open(path).read()
many = {'__file__': path}
exec(source[: source.index("\nprint('Coded-BKW")], many)  # its definitions, without its own list
from lattice_size import shape

blocks = open(os.path.join(here, 'blocks.out')).read()
for row in ROWS:
    s = Set(row)
    n, root, dev = s.n, log2(2 * s.t * s.n) / 2, sqrt(2) * s.eta
    print(
        '%s: bias per query %.1f at b = 128, below the statistical term from b = %d, 1 at %.1f for 64-bit words;'
        % (row, root - 128, ceil(root - s.terms()['query']), 64 - log2(s.q) - root),
        'failures reach 1 at %.1f halves' % (1 - s.failure()),
    )
    b = int(re.search(row + r': .*session (\d+)', blocks).group(1)) - 1
    wins = any(dev * sqrt(b) <= exp(shape(s.q, k, n, b)[2][n + k - b]) for k in range(4 * n, 2 * n, -n // 64))
    print(
        '  samples %.1f; block size %d with 2n to 4n samples %s; floor for Arora-Ge %.1f; setup %.1f kB'
        % (
            log2(s.t * n + 2**KEYS * (s.l + 1) * n + s.t * s.mp * s.d),
            b,
            'succeeds' if wins else 'fails',
            many['arora_ge'](n, dev, 0)[1][0],
            (s.t + 1) * s.k * n * log2(s.q) / 8000,
        ),
        flush=True,
    )
s = min(map(Set, ROWS), key=lambda s: s.n)
dev = sqrt(2) * s.eta
print(
    'coded BKW on %s, dimension %d: %.1f' % (s.row, s.n, many['bkw_relaxed'](s.n, s.q, dev, dev, 1 / (2 * pi * e))[0])
)
