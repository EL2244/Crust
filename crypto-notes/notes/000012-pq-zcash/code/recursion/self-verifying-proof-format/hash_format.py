# Theorem 3(a): the number of queries at which its two terms cross, and at which its bound reaches 1/2.
# Section 6: the highest counters of the verifier's calls, which must stay below 32. Reads the shapes from levels.out.
import re
from math import log2, sqrt

first = 2.0**-132 + 2.0**-244 + 2 * 2.0**-256  # the factor of Q
second = 3 * 2.0**-256 / 2  # the factor of Q^2
print('terms cross at log2 Q = %.2f' % log2(first / second))
print('bound reaches 1/2 at log2 Q = %.2f' % log2((sqrt(first**2 + 2 * second) - first) / (2 * second)))


def last_block(words):
    """The last output block read, with four words from the state and then eight from each block."""
    return max(0, -(-(words - 4) // 8))


for line in open('levels.out'):
    m = re.match(r'(\w+) (level \d|last) n (\d+) .*? t (\d+) g (\d+)', line)
    if not m:
        continue
    name, level, (n, t, g) = m[1], m[2], map(int, m.groups()[2:])
    height = (n // t).bit_length() - 1
    counters = {
        'root chunk': -(-t // 16) - 1,  # t message blocks, 16 to a chunk
        'test output block': last_block(-(-(g + t * height) // 64) + 3),
    }
    if level == 'last':
        counters['seed output block'] = last_block(2 * (int(re.search(r' r (\d+)', line)[1]) + 1))
    assert max(counters.values()) < 32
    print(name, level, ', '.join('%s %d' % x for x in counters.items()))
