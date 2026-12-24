#!/usr/bin/env python3
"""Window densities of the two signers, and the chance that a capped search fails (Lemma 2). Logarithms are to base 2."""

from collections import Counter
from math import log, log1p, log2


def densities(digits, total, read):
    """Shares of digests whose base-4 digits add up to total, without and with the window.

    Digit i must end within 15 places of a fixed offset that depends on the sum so far.
    Only the first 'read' digits come from the digest; a further one is slack.
    """
    offset = [min(max((2 * j + 1) * digits // (2 * total) - 7, 0), digits - 15) for j in range(total)]

    def count(window):
        ways = {0: 1}
        for i in range(digits):
            step = Counter()
            for s, n in ways.items():
                for a in range(4):
                    if s + a <= total and (a == 0 or not window or 0 <= i - offset[s + a - 1] < 15):
                        step[s + a] += n
            ways = step
        return ways[total] / 4**read

    return count(False), count(True)


def all_fail(p, trials):
    return trials * log1p(-p) / log(2)


if __name__ == '__main__':
    for name, shape in (('tower', (64, 71, 64)), ('wider', (77, 84, 76))):
        valid, windowed = densities(*shape)
        print(
            f'{name} signer: valid digest 2^{log2(valid):.2f}, in the window 2^{log2(windowed):.2f}, '
            f'outside it 2^{log2(valid - windowed):.2f}; 2^24 counters all fail 2^{all_fail(windowed, 2 ** 24):.0f}'
        )
    d = all_fail(2**-11, 2**23)
    print(f'2^23 randomizers all miss 11 zero bits 2^{d:.0f}; union over 2^800 searches 2^{800 + d:.0f}')
