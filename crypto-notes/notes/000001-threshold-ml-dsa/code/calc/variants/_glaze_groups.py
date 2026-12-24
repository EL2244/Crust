"""Rows of the joined form of Glaze on a key on small groups, with no count, in ML-DSA-87's format.
The programs for scores, slack, ripple, key check and pool are those of _glaze_joined.py, and the keys are those of _group_keys.py."""
from _glaze_joined import *
from _group_keys import BITS, GRID, KEYS, Key
from _group_keys import W as NOISE

LESS = (700, 450)
# At 7 of 10 the printed variances pass the budget at the width 0.45, so these keys take variances a thousandth larger, on the same weights.
WIDER = {(7, 10, 2): "18.52 18.52 52.38 8.728", (7, 10, 3): "19.78 16.22 18.13 19.47"}


@functools.cache
def key_of(t, n, h):
    key = Key(t, n, h)
    if (t, n, h) in WIDER:
        key.alpha = dict(enumerate(map(Fraction, WIDER[t, n, h].split()), start=1))
    return key


class Grouped(namedtuple("Grouped", Row._fields + ("h", "rho")), Row):
    """A row with the size h of a group and the widths of its key, in thousandths."""
    __slots__ = ()
    key = property(lambda r: key_of(r.t, r.n, r.h))
    widths = property(lambda r: r.rho)
    rest = property(lambda r: r.key.variance(r.signers))
    floor = property(lambda r: int(1000 * r.rest))
    name = property(lambda r: "%d of %d, %d sign, h = %d, (%.1f, %.3g)" % (r.t, r.n, r.signers, r.h, r.rho[0] / 1000, r.rho[1] / 1000))


ROWS = [
    Grouped(140, F87, 7, 10, 7, 102500, 25000, 50000, 3603, 123, 781000000, 128, 163, 885, 8, 2, 996, 8192, 2, LESS),
    Grouped(141, F87, 17, 25, 17, 100000, 26000, 50000, 6411, 137, 1154000000, 128, 161, 2486, 13, 12, 978, 4096, 3, LESS),
    Grouped(142, F87, 17, 25, 17, 105000, 25500, 60000, 5981, 125, 1093000000, 128, 161, 2320, 13, 10, 984, 4915, 4, LESS),
    Grouped(143, F87, 17, 25, 17, 105000, 25500, 50000, 5718, 121, 1055000000, 128, 161, 2219, 12, 9, 988, 5461, 5, LESS),
    Grouped(144, F87, 17, 25, 25, 100000, 24000, 50000, 2856, 49, 699000000, 128, 0, 1351, 10, 4, 1006, 4096, 3, LESS),
    Grouped(145, F87, 17, 25, 25, 100000, 24000, 50000, 2737, 44, 687000000, 128, 0, 1295, 9, 4, 1006, 4096, 4, LESS),
    Grouped(146, F87, 13, 19, 13, 102500, 25500, 50000, 5858, 146, 1076000000, 128, 162, 1980, 12, 7, 988, 4681, 2, LESS),
    Grouped(147, F87, 13, 19, 13, 102500, 24500, 50000, 5343, 132, 1004000000, 128, 162, 1807, 11, 6, 1002, 5461, 3, LESS),
    Grouped(148, F87, 7, 10, 7, 97500, 23500, 50000, 3510, 120, 770000000, 128, 163, 861, 8, 2, 1010, 8192, 3, LESS),
    Grouped(149, F87, 17, 25, 17, 110000, 27000, 55000, 8191, 173, 1417000000, 128, 0, 3171, 15, 25, 938, 1966, 4, NARROW),
]
LISTS, SMALL = ((141, 144), (142, 145)), 148
RIVAL = {140: 223, 141: 221, 142: 221, 143: 221, 144: 225, 145: 225, 146: 222, 147: 222, 148: 223, 149: 203}
