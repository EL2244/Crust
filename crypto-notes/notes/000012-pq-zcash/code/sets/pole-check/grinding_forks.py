# row grinding, overflow cap, fork rule with judging restricted to heaviest open chains
from math import log2
import random

for nm, n, lh, l0, item, gap, gw, dO in (
    ('low', 67500, 14, 21, 590, 997, 201760, 29),
    ('high', 33750000, 20, 27, 878, 1285, 12454880, 38),
):
    s = 960 / 9
    h = 2**lh
    e0 = n * 4096 / h / 2**l0
    R = gw / item
    tr = h / R / e0
    m = n / (1 + item / s)
    print(
        nm,
        'rows %.0f trials/value 2^%.1f extra slots %.1f values %.3g fill 2^%.1f; heights per opening-wise %.2g, full pass %.2g'
        % (R, log2(tr), item / s, m, log2(tr * m), m * 2**20, 2 * n * 4096),
    )
    c = n * s / (2 * gap - 64 + 3 * s)
    print(
        '  overflow cap, shared taken cells %.3g hashes/R %.2f holder MB %.2f'
        % (c, 4 * dO * c / (2 * n), 128 * c / 1e6)
    )


# one state, side blocks dropped; the adversary picks which judgeable header is served next
def sim(strict, al, rel, phi, k, seed, T=4000):
    R = random.Random(seed)
    n = {'h': 1, 'a': 0}
    tip, ht, fin, false = 'h', 0, None, False
    for s in range(T):
        n['a' if R.random() < al else 'h'] += 1
        for step in range(20):
            c = 'ha'[step % 2]
            o = 'a' if c == 'h' else 'h'
            if fin not in (None, c) or (strict and n[c] < n[o]) or (c == 'h' and s < rel):
                continue
            cur = ht if tip == c else 0
            if cur >= n[c]:
                continue
            tip, ht = c, cur
            if cur + 1 > phi and fin is None:
                if n[o] >= n[c]:
                    continue
                fin = c
            ht += 1
        if tip == 'a' and ht >= k and n['a'] > n['h']:
            false = True
    return false, fin == 'a', tip == 'h' and ht == n['h']


for al in (0.05, 0.2):
    for rel in (200, 3000):
        for st in (0, 1):
            print(
                al,
                rel,
                'heaviest only' if st else 'any header',
                tuple(map(sum, zip(*[sim(st, al, rel, 128, 10, s) for s in range(200)]))),
            )
