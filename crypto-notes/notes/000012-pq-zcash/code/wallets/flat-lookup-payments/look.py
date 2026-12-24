#!/usr/bin/env python3
"""The chance that j tagged entries keep one receipt out of a look (Section 4), by the order of bodies in Appendix A."""

from fractions import Fraction

ROWS = 4  # incoming rows of Bodies in steps 1 and 2


def read(order):
    """order: the rows that each hit needs.  Hits are read whole, in order, while the rows last, and the rows left over
    go to the heads of the next hits.  Returns the positions of the hits that are read whole."""
    left = ROWS
    for i, rows in enumerate(order):
        if rows > left:
            return list(range(i)) + [k for k in range(i, min(i + left, len(order))) if order[k] == 1]
        left -= rows
    return list(range(len(order)))


def hidden(j, rows, places):
    """The receipt fits in one row, and stands at each of the given places in the order with equal chance."""
    return Fraction(sum(p not in read([rows] * p + [1] + [rows] * (j - p)) for p in places), len(places))


# Entries to distinct keys share the first rank with the receipt, and entries to the receipt's key are ranked with it at
# random:
# in both cases its place is uniform.  Of entries to one other key, only one shares its rank.
J = range(1, 9)
print('%-52s' % 'entries', *['%4d' % j for j in J])
for rows in (1, 2, 3):
    print(
        '%-52s' % ("%d-row reads, distinct keys or the receipt's key" % rows),
        *['%4s' % hidden(j, rows, range(j + 1)) for j in J],
    )
    print('%-52s' % ('%d-row reads, one other key' % rows), *['%4s' % hidden(j, rows, range(2)) for j in J])
