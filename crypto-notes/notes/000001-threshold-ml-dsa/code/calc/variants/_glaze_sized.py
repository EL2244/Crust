"""Rows of the joined form of Glaze for 2^44 attempts of each party: counts by the number h of honest signers, level, ripple, prices under a schedule
of blocks side by side, and the tossed layout. The programs for scores, slack, key check and pool are those of _glaze_joined.py."""
import _glaze_joined as joined
from _glaze_groups import key_of
from _glaze_joined import *

TILT, LESS, CUT_B, ORDER, MOST, RIPPLE, BLOCKS = (5141, 1702), (700, 450), 18, 2 ** 14, 0.32, 0.005, 5500


class Sized(namedtuple("Sized", Row._fields + ("rho", "h", "lq", "side")), Row):
    """A row with the widths of its key, the size h of a group (0 on replicated pieces), log2 of the count of each party and the blocks of a batch."""
    __slots__ = ()
    widths = property(lambda r: r.rho)
    key = property(lambda r: key_of(r.t, r.n, r.h))
    rest = property(lambda r: r.key.variance(r.signers) if r.h else Row.rest.fget(r))
    name = property(lambda r: "%s (%g, %g), %d of %d, %d sign%s" % (r.fmt.name, r.rho[0] / 1e3, r.rho[1] / 1e3, r.t, r.n, r.signers, ", h = %d" % r.h if r.h else ""))
    units = property(lambda r: r.m * 2.0 ** r.lq)  # the sum over h of h times the attempts in pools with h honest members
    most = property(lambda r: r.units / r.honest[0])  # attempts in all
    released = property(lambda r: r.most / r.k)


class Level(Budget):
    """The count at h honest signers times the three parts of Z - 1."""

    def __init__(self, r, line=0.0, **k):
        self.units = r.units
        line += (sqrt(2 * log(4 * r.most)) - 10.05) / (r.big_b * sqrt(r.signers))
        super().__init__(r.signers, r.big_b, r.wide, row_margin(r), r.comb, line=line, **k)

    def parts(self, level, n, h):
        return tuple(x * self.units / h / QA for x in super().parts(level, n, h))


def rippled(r, h=None):
    """log2 of eps[2], and of the chance of the event B at the threshold 2^-18, with one factor for each of the least count of honest signers."""
    at = lambda s: log_eps(s, float(r.omega2), r.wide, r.big_b, r.d0 / 1e4, r.comb, h or r.honest[0]) / LN2
    grid = np.geomspace(2, 200, 21)
    i = min(range(21), key=lambda j: grid[j] * (CUT_B + at(grid[j])))
    return at(2), min(s * (CUT_B + at(s)) for s in np.linspace(grid[max(i - 1, 0)], grid[min(i + 1, 20)], 21))


def ripple_cost(r, x, released=None):
    """Lambda_r at the order 2^14. The cut of the radius counts once for each honest signer of a release."""
    q, grow = released or r.released, (1 + 1.01 * 2.0 ** -CUT_B) ** ORDER
    return q * (2.0 ** x[1] + grow * 0.501 * ORDER * 4.0 ** x[0]) + grow * (3 if r.comb == 128 else 8) * r.units / r.k * 2.0 ** -77


@functools.cache
def shares(name, rule, dev2, dev0):
    """The chance that the hints fail in each quarter of the attempts, sorted by the score of the pick."""
    c, least = joined._quarters(name, *rule[:2])
    share = np.exp(joined._basis(max(dev2, least), dev0)[:5] @ c)
    return (1 - float(ndtr(joined._basis(dev2, dev0) @ joined._fit(name, *rule)))) * share / share.mean()


X = np.linspace(0, 1, 401)


def batch(r, k, side, rule=RULE):
    """A batch binds side blocks of k attempts. The best passing attempt of each block is called, in the order of the scores, until one signs.
    It gives the chance that a batch signs and its mean count of calls."""
    each, box = (1 - exp(-W)) / exp(r.level / 1000), math.prod(boxes(r.fmt, r.dev1))
    best = np.diff(1 - (1 - each * X) ** k)
    good = best * (1 - np.repeat(shares(r.fmt.name, rule, r.dev2, r.dev0), 100)) * box
    before = np.cumsum(good) - good / 2
    return 1 - (1 - good.sum()) ** side, side * float(best @ (1 - before) ** (side - 1))


def full(r, k):
    """The pool with the fewest bytes for an attempt, among one layout and those of up to four layouts and 5,500 blocks inside the caps."""
    sizes = {SLOTS // k * k} | {min(j * SLOTS // k, BLOCKS) * k for j in (1, 2, 3, 4)}
    return min((a for a in sizes if fits(4 * up(a, 4), r.chain, r.comb, "inside")), key=lambda a: (pool(r.signers, 4 * up(a, 4), r.chain, r.comb, "inside")[0] + KEY_PROOF) / a)


def price(r, k=None, side=None, rule=RULE, tossed=None, coins=None, cells=None, less=(0, 0), size=None):
    """kB sent and received for each party and later signature, with the pool, and rounds after the message with spare batches committed for the repeats."""
    f, s, k, side = r.fmt, r.signers, k or r.k, side or r.side
    signs, calls = batch(r, k, side, rule)
    size = size or (r.blocks * k if k == r.k and r.blocks else full(r, k))
    calls, blocks, cells, depth = calls / signs, side / signs, cells or 352 * f.k, max(1, ceil(log2(k)))
    coins = coins(r, size) if coins else pool(s, 4 * up(size, 4), r.chain, r.comb, "inside")
    node, one, call = (96, tossed["size"], 128) if tossed else (48, block()[0], 0)
    ahead = [x + y * (KEY_PROOF + 70 + node * (size // k)) - z * size for x, y, z in zip(coins, (1, s), less)]
    one += 48 * depth + 2
    sent = ahead[0] * k * blocks / size + k * blocks * (cells + 5.5) + blocks * 96 + calls * (one + 20 + 640 * f.l + call)
    got = ahead[1] * k * blocks / size + k * blocks * HASH[f.name] + blocks * 100 + calls * ((r.t - 1) * one + (59.5 + call) * s + cells + 64 * depth + 26)
    return dict(sent=sent / 1e3, got=got / 1e3, rounds=2 / signs + (4 if tossed else 2) * calls, attempts=k * blocks, calls=calls, blocks=blocks, size=size,
                signed=size / k / blocks, ahead=[x / 1e6 for x in ahead])


show = lambda x: "%.0f; %.0f (%.1f)" % (x["sent"], x["got"], x["rounds"])


# ---- the tossed proof
SS, EXTRA = np.linspace(1, 400, 800), 27 + 70 * 26 / 8 + 32


def mass(r, h, cut):
    """x_0, under whose negative h honest scores sum with chance 2^cut at most, and G, the mass of the draw for a freed attempt."""
    s = SS[SS * r.wide < 0.95]
    depth = float(((h * honest_mgf(-s, r.big_b, r.wide) - (cut - 0.01) * LN2) / s).min())
    return depth, np.exp(np.array(COMBS[r.comb]) * UNIT).mean() / (2 * LN2) * (1 + 2.0 ** -25) * exp(depth) * (1 + 2.0 ** (1 - r.chain))


def layout_of(s, beta, q, eta, log_n):
    size, e, _, shape = argument(817, 470, EXTRA, s, beta, q, eta, log_n, (8, 0), SHORT, 5, 5)
    hashed = log2(sum(2.0 ** (y + 200) for y in (e[1], e[2], SHORT, -255, -s * log2(P)))) - 200
    return dict(size=size - 4, test=e[0], call=e[3], hashed=hashed, errors=e, shape=shape, set=(s, beta, q, eta, log_n), masks=up(3 * s + 3, s),
                hashes=2 ** log_n * shape["wide"] / (2 ** 14 * block()[3]["wide"]))


def freed(r, x, cut):
    """The nats that freed releases add, and log2 of the term for a freed release at a low total."""
    nats = max(r.units / h * mass(r, h, cut)[1] * ((r.signers - h) * 2.0 ** x["test"] + 2.0 ** x["call"]) for h in r.honest)
    return nats, log2(r.most * ((r.t - 1) * 2.0 ** x["test"] + 2.0 ** x["call"])) + cut


# ---- the fitter
def least(lo, hi, holds):
    while hi - lo > 1:
        lo, hi = (lo, (lo + hi) // 2) if holds((lo + hi) // 2) else ((lo + hi) // 2, hi)
    return hi


goal_f = lambda r: -90.3 - log2(r.units)  # an honest proof fails with at most this chance


def slacked(r):
    m0, s, _ = r.derived
    return r._replace(slack=10 ** 6 * least(100, 4290, lambda x: slack_fails(r.big_b, s / 2 ** 64, m0, r.wide, x * 1e6 * UNIT) <= goal_f(r) - 0.02))


def levelled(r, most=MOST):
    """The least level and its chain at the budget most, where a bit of the chain weighs as 0.012 nat."""
    b, hs = Level(r), list(r.honest)
    low = least(20, 9000, lambda x: b.total(x / 1000, 80, hs[:1]) <= most)
    found = [(x + 12 * n, x, n) for n in range(4, 34) if b.total((low + 60) / 1000, n, hs) <= most for x in [least(low - 1, low + 60, lambda y: b.total(y / 1000, n, hs) <= most)]][:3]
    return r._replace(level=min(found)[1], chain=min(found)[2])


def padded(r, released=None):
    """The least D_0 that keeps the ripple and its event."""
    holds = lambda d: (lambda x: x[0] <= -CUT_B - log2(200) and ripple_cost(r, x, released) <= RIPPLE and x[1] + log2(r.most) <= -96)(rippled(r._replace(d0=d)))
    return r._replace(d0=0 if holds(0) else least(0, 400, holds))


def keyed(r, count=60000):
    """The least B at which the union bound on a failed key is 1.5%, or 0.5% where more than T sign, at the scale of this B."""
    for _ in range(4):
        fails, m0 = key_fails(r, count), r.derived[0]
        r = r._replace(b5=least(r.b5 * 8 // 10, r.b5 * 13 // 10, lambda b: fails(r._replace(b5=b).big_b)[0] <= (0.005 if r.signers > r.t else 0.015)))
        if r.derived[0] == m0:
            return r
    return r


def barred(r, rule=RULE):
    rate = hints(r.fmt, rule, r.dev2, r.dev0) * boxes(r.fmt, r.dev1)[0]
    return r._replace(bar=int(1024 * rate - 3 * sqrt(1024 * rate * (1 - rate))) // 2 * 2)


def settle(r, most=MOST):
    """B, D_0, slack, level, chain, bar and pool for the widths, m_1, comb and block of a row."""
    for _ in range(3):
        was, r = r.d0, padded(keyed(r))
        if r.d0 == was:
            break
    r = barred(levelled(slacked(keyed(r)), most))
    return r._replace(blocks=full(r, r.k) // r.k)


ROWS = [
    Sized(41, F65, 7, 10, 7, 107500, 26500, 60000, 9229, 215, 1409000000, 64, 227, 1760, 11, 5, 1006, 3276, TILT, 0, 44, 1),
    Sized(42, F65, 13, 19, 13, 120000, 29000, 55000, 12802, 222, 1908000000, 64, 0, 3383, 15, 12, 948, 5461, TILT, 0, 44, 2),
    Sized(43, F65, 17, 17, 17, 117500, 28000, 55000, 9809, 142, 1474000000, 64, 0, 2870, 14, 16, 978, 4096, TILT, 0, 44, 1),
    Sized(44, F65, 17, 25, 17, 127500, 30500, 55000, 14610, 223, 2164000000, 64, 0, 4422, 18, 15, 868, 3276, TILT, 0, 44, 4),
    Sized(45, F65, 17, 25, 25, 115000, 27500, 50000, 7428, 62, 1171000000, 64, 0, 2634, 13, 12, 990, 5461, TILT, 0, 44, 1),
    Sized(46, F65, 13, 19, 13, 120000, 29500, 60000, 14441, 250, 2138000000, 64, 0, 3802, 17, 19, 926, 2586, TILT, 3, 44, 2),
    Sized(47, F65, 13, 19, 13, 120000, 29000, 55000, 13647, 237, 2026000000, 64, 0, 3596, 16, 15, 948, 3276, TILT, 4, 44, 2),
    Sized(49, F65, 17, 25, 17, 127500, 30500, 55000, 15593, 238, 2304000000, 64, 0, 4710, 19, 20, 868, 2457, TILT, 5, 44, 4),
    Sized(50, F65, 17, 25, 25, 112500, 27000, 55000, 7899, 70, 1233000000, 64, 0, 2799, 14, 14, 998, 4681, TILT, 5, 44, 1),
    Sized(51, F87, 7, 10, 7, 95000, 23500, 50000, 4996, 116, 860000000, 64, 229, 950, 9, 2, 1016, 8192, NARROW, 0, 44, 1),
    Sized(52, F87, 13, 19, 13, 100000, 24500, 50000, 6936, 119, 1106000000, 64, 227, 1837, 11, 6, 1008, 5461, NARROW, 0, 44, 1),
    Sized(53, F87, 17, 17, 17, 97500, 24500, 45000, 5343, 69, 893000000, 64, 222, 1568, 10, 4, 1010, 4096, NARROW, 0, 44, 1),
    Sized(54, F87, 17, 25, 17, 107500, 25500, 60000, 7852, 119, 1228000000, 64, 226, 2395, 13, 10, 990, 4915, NARROW, 0, 44, 1),
    Sized(55, F87, 17, 25, 25, 100000, 24500, 45000, 3692, 39, 716000000, 64, 0, 1312, 10, 3, 1010, 5461, NARROW, 0, 44, 1),
    Sized(56, F87, 17, 25, 17, 102500, 26000, 50000, 8654, 132, 1336000000, 64, 225, 2639, 13, 12, 984, 5461, NARROW, 4, 44, 1),
    Sized(61, F87, 7, 10, 7, 95000, 23000, 45000, 3400, 79, 684000000, 128, 142, 645, 8, 2, 1018, 8192, LESS, 0, 44, 1),
    Sized(62, F87, 13, 19, 13, 97500, 23500, 50000, 4857, 83, 846000000, 128, 142, 1287, 9, 3, 1016, 5461, LESS, 0, 44, 1),
    Sized(63, F87, 17, 17, 17, 95000, 23000, 50000, 3769, 38, 715000000, 128, 138, 1106, 9, 3, 1018, 5461, LESS, 0, 44, 1),
    Sized(64, F87, 17, 25, 17, 100000, 24500, 55000, 5814, 88, 964000000, 64, 228, 1775, 11, 5, 1008, 3276, LESS, 0, 44, 1),
    Sized(65, F87, 17, 25, 25, 95000, 23000, 50000, 2685, 22, 620000000, 64, 0, 954, 8, 2, 1018, 8192, LESS, 0, 44, 1),
    Sized(66, F87, 13, 19, 13, 97500, 24000, 50000, 5688, 98, 946000000, 64, 228, 1506, 10, 4, 1014, 4096, LESS, 3, 44, 1),
    Sized(67, F87, 17, 25, 17, 102500, 25000, 55000, 6800, 103, 1090000000, 64, 227, 2076, 12, 7, 1002, 4681, LESS, 3, 44, 1),
    Sized(68, F87, 17, 25, 17, 102500, 25000, 50000, 6319, 96, 1028000000, 64, 227, 1929, 11, 6, 1002, 5461, LESS, 4, 44, 1),
    Sized(69, F87, 17, 25, 17, 102500, 25000, 50000, 5775, 87, 959000000, 128, 141, 1764, 11, 5, 1002, 3276, LESS, 5, 44, 1),
    Sized(72, F65, 13, 19, 13, 125000, 28500, 55000, 13399, 231, 1991000000, 64, 0, 3532, 16, 14, 954, 3510, WIDE, 0, 44, 2),
    Sized(74, F65, 17, 25, 17, 130000, 29500, 60000, 15498, 235, 2290000000, 64, 0, 4682, 19, 19, 902, 2586, WIDE, 0, 44, 4),
    Sized(57, F65, 17, 25, 18, 120000, 29000, 60000, 12078, 176, 1808000000, 64, 0, 3729, 16, 17, 946, 2891, TILT, 0, 44, 2),
    Sized(58, F65, 17, 25, 21, 117500, 28000, 60000, 9059, 119, 1391000000, 64, 0, 2975, 14, 18, 976, 3640, TILT, 0, 44, 1),
]
TOSSED, CUT_X = (13, 4, 7, 8, 13), -91  # entries of a row, layers, positions, tests and log2 of the leaves; log2 of the cut on honest totals
LISTS = [x for x in ((44, 57, 58, 45), (49, 50), (54, 55), (64, 65)) if {r.no for r in ROWS} >= set(x)]
