# Bits of the tower's quantum bound as the price of a hash call falls: g = g0 / 2^sc. Rounded down; void: the bound
# exceeds 1 at every budget.
from math import floor
from tower_ladder import bits, amp, log2

FIRST = dict(G=-log2(0.75), B=-log2(0.75), H=-log2(0.75), K=-log2(0.9))
PRICES = (('g0', 0), ('first', FIRST), ('g0/2', 1), ('g0/2^1.5', 1.5), ('g0/4', 2), ('g0/2^2.5', 2.5), ('g0/8', 3))
down = lambda x: x if x == 'void' else '%.1f' % (floor(10 * float(x) + 1e-6) / 10)
for hist in 0, 1:
    print('with a history proof' if hist else 'no history proof')
    print(
        '%-9s' % 'price',
        'callers of the hash, depth 1 2 3 | of the cipher | lg of the bound at 2^30 calls, callers of the cipher',
    )
    for name, sc in PRICES:
        print(
            '%-9s' % name,
            *(down(bits(d, hist, 0, sc)) for d in (1, 2, 3)),
            '|',
            *(down(bits(d, hist, 1, sc)) for d in (1, 2, 3)),
            '|',
            *('%.1f' % log2(amp(30, d, hist, 1, sc)) for d in (1, 2, 3)),
        )
