"""The rows of proofs/glaze-counted.md: the joined form of Glaze on a key on small groups, under a count for each signer set.
The programs for scores, slack, ripple, key check and pool are those of _glaze_joined.py, and the key is that of _set_counts.py."""
import _set_counts as sc
from _glaze_joined import *

LANES, ETA, CUT_B = 2, Fraction(9, 10), 18  # lanes of a pool, the share of a nonce that a slot may take, and the threshold 2^-18 of the event B
peak = lambda fmt: ceil(fmt.tau + fmt.spread * sqrt(128))
make_key = functools.cache(sc.Counted)
MORE = ("h", "form", "pools", "ledger", "alpha", "a", "many", "rho", "steer")


class Counted(namedtuple("Counted", Row._fields + MORE), Row):
    """A row with the class of its key (variances of the copies for each part, the integers a_d and the weights for several signers), its form,
    the pools of a set, the bound U of the ledger and log2 of the centrings with the moves. A pool has blocks * k attempts at most."""
    __slots__ = ()
    keys = property(lambda r: [make_key(r.t, r.n, r.h, x, r.a, r.many) for x in r.alpha])
    factors = property(lambda r: [x.variance(r.t) for x in r.keys])
    widths = property(lambda r: [w * sqrt(v) for w, v in zip(r.rho, r.factors)])  # of a rest, as the key check reads them
    rest = 1.0
    rule = property(lambda r: (2 ** r.steer[0], r.steer[1], 1 / 256))
    name = property(lambda r: "%s, %d of %d, h = %d, %s" % (r.fmt.name, r.t, r.n, r.h, r.form))
    marked = property(lambda r: float(r.pools * r.blocks * r.k * comb(r.n, r.t)))
    listed = property(lambda r: r.marked if r.form == "early" else QA)
    released = property(lambda r: float(r.pools * comb(r.n, r.t) * (r.ledger // r.fmt.tau)))


def releases(r, lives=1):
    """The precision of all releases and slots on each part, times rho^2."""
    return [lives * r.pools * r.keys[0].leak()[0] * (r.ledger + LANES * peak(r.fmt) / ETA) * Fraction(w, 1000) ** 2 / v for w, v in zip(r.rho, r.variances)]


copies = lambda r: [x.budget(w / 1000) for x, w in zip(r.keys, r.rho)]


class Level(Budget):
    """The budget for Z at a count of attempts."""

    def __init__(self, r, line=0.0, **k):
        self.count = r.listed
        line += (sqrt(2 * log(4 * self.count)) - 10.05) / (r.big_b * sqrt(r.signers))
        super().__init__(r.signers, r.big_b, r.wide, row_margin(r), r.comb, line=line, **k)

    def parts(self, level, n, h):
        return tuple(x * self.count / QA for x in super().parts(level, n, h))


def rippled(r, d0=None, points=None):
    """log2 of eps[2], and of the chance of the event B at the threshold 2^-18."""
    at = lambda s: log_eps(s, float(r.omega2), r.wide, r.big_b, (r.d0 if d0 is None else d0) / 1e4, points or r.comb) / LN2
    grid = np.geomspace(2, 200, 21)
    i = min(range(21), key=lambda j: grid[j] * (CUT_B + at(grid[j])))
    return at(2), min(s * (CUT_B + at(s)) for s in np.linspace(grid[max(i - 1, 0)], grid[min(i + 1, 20)], 21))


@functools.cache
def spectra(fmt, count=6000):
    """|c(zeta)|^2 at 128 roots for uniform admissible challenges, with the mean at each root set to tau, its value for such challenges.
    The pick of the steering rule reads c t0, which lifts the mean at some roots, and the model leaves that out."""
    rng, out = np.random.default_rng(5), []
    twist = np.exp(1j * np.pi * np.arange(256) / 256)
    while sum(map(len, out)) < count:
        c = np.zeros((8000, 256))
        np.put_along_axis(c, rng.random((8000, 256)).argsort(1)[:, :fmt.tau], rng.choice([-1.0, 1.0], (8000, fmt.tau)), 1)
        x = np.abs(np.fft.fft(c * twist, axis=1)[:, ::2]) ** 2
        out.append(x[((x - fmt.tau) ** 2).mean(1) <= fmt.spread ** 2])
    x = np.concatenate(out)[:count]
    assert abs(x.mean() / fmt.tau - 1) < 1e-6 and x.max() <= peak(fmt)
    return x - x.mean(0) + fmt.tau


@functools.cache
def served(fmt, blocks, called, ledger, runs=200):
    """The mean share of the blocks of a pool that are used before the ledger refuses. The refused call gives no release."""
    rng, x, used = np.random.default_rng(6), spectra(fmt), 0.0
    for _ in range(runs):
        at = np.flatnonzero(rng.random(blocks) < called)
        over = (np.cumsum(x[rng.integers(0, len(x), len(at))], 0) > ledger).any(1)
        used += (at[over.argmax()] + 1 - 1 / called) / blocks if over.any() else 1.0
    return used / runs


def price(r, k=None, proof=None, call=(0, 0), per_block=(0, 0), more=0, coins=None, whole=False, cells=None):
    """kB sent and received for each party and later signature, with the pool spread over the blocks that the ledger lets it use."""
    f, s, a, k = r.fmt, r.signers, exp(r.level / 1000) / (1 - exp(-W)), k or r.k
    passes, size = hints(f, r.rule, r.dev2, r.dev0, k, 1 / a) * math.prod(boxes(f, r.dev1)), r.blocks * r.k // k * k
    called = 1 - (1 - 1 / a) ** k
    used = 1.0 if whole else served(f, size // k, round(called, 3), r.ledger)
    calls, blocks, cells, depth = 1 / passes, 1 / passes / called, cells or 352 * f.k, max(1, ceil(log2(k)))
    coins = coins or pool(s, 4 * up(size, 4), r.chain, r.comb, "inside")
    ahead = [x + y * (KEY_PROOF + 70 + 48 * (size // k)) for x, y in zip(coins, (1, s))]
    signed, one = size // k * used * called * passes, (proof or block()[0]) + 48 * depth + 2
    sent = ahead[0] / signed + k * blocks * (cells + 5.5) + blocks * (96 + per_block[0]) + calls * (one + 20 + 640 * f.l + call[0])
    got = ahead[1] / signed + k * blocks * HASH[f.name] + blocks * (100 + per_block[1]) + calls * ((r.t - 1) * one + 59.5 * s + cells + 64 * depth + 26 + call[1])
    return dict(sent=sent / 1e3, got=got / 1e3, rounds=2 * blocks + (2 + more) * calls, attempts=k * blocks, passes=passes, calls=size // k * called,
                used=used, signed=signed, ahead=[x / 1e6 for x in ahead])


ROWS = [
    Counted(171, F65, 17, 25, 17, 120000, 27500, 55000, 10174, 120, 1469000000, 64, 0, 2519, 13, 13, 976, 630, 3, "early", 1, 22900, ("52.76 131.4 226.4", "50.76 126.4 217.9"), (282, 29, 18), (66813, 11148, 12269), WIDE, (5, 10)),
    Counted(172, F65, 17, 25, 17, 120000, 28500, 55000, 10049, 120, 1452000000, 64, 0, 2488, 13, 12, 974, 682, 3, "early", 1, 24000, ("52.73 132.9 228.1", "49.99 126.0 216.3"), (283, 29, 18), (66098, 11250, 12382), WIDE, (6, 12)),
    Counted(173, F65, 17, 25, 17, 125000, 28500, 55000, 8851, 186, 1518000000, 64, 197, 3418, 16, 31, 946, 264, 3, "late", 1, 9700, ("82.51 69.95 643.6", "78.23 66.32 610.2"), (251, 53, 6), (119302, 3652, 4020), WIDE, (5, 10)),
    Counted(174, F65, 17, 25, 17, 120000, 27500, 55000, 10899, 133, 1564000000, 64, 0, 2706, 13, 15, 976, 546, 2, "early", 1, 19400, ("56.39 110.7 969.8", "53.21 104.5 915.0"), (267, 40, 13), (90632,), WIDE, (5, 10)),
    Counted(175, F65, 17, 25, 17, 125000, 28000, 55000, 8976, 191, 1537000000, 64, 0, 3466, 16, 33, 958, 248, 2, "late", 1, 9100, ("141.9 60.67 11260.0", "133.3 56.98 10570.0"), (234, 65, 1), (148072,), WIDE, (5, 10)),
    Counted(176, F65, 13, 19, 13, 112500, 26000, 55000, 8408, 107, 1216000000, 64, 198, 1669, 11, 5, 1002, 3276, 2, "early", 1, 107600, ("50.16 34.22", "47.19 32.19"), (54, 16), (213969,), WIDE, (5, 10)),
    Counted(177, F65, 13, 19, 13, 112500, 26500, 40000, 6934, 169, 1231000000, 64, 198, 2339, 13, 11, 1000, 744, 2, "late", 1, 28400, ("15.4 119.0", "13.62 105.3"), (73, 4), (59170,), WIDE, (5, 10)),
    Counted(178, F65, 7, 10, 7, 110000, 25500, 50000, 8544, 149, 1223000000, 64, 198, 1182, 9, 3, 1006, 5461, 2, "early", 64, 183400, ("26.37 18.97", "21.35 15.36"), (3, 1), (641147,), WIDE, (5, 10)),
    Counted(181, F87, 17, 25, 17, 95000, 24000, 45000, 5521, 63, 888000000, 64, 198, 1393, 10, 4, 1008, 4096, 3, "early", 1, 172000, ("41.58 141.7 168.4", "51.43 175.3 208.3"), (290, 23, 21), (53332, 13073, 14388), NARROW, (5, 10)),
    Counted(182, F87, 17, 25, 17, 102500, 25500, 40000, 4736, 99, 922000000, 128, 122, 1836, 11, 6, 990, 2730, 3, "late", 1, 110300, ("45.12 102.1 198.9", "53.85 121.8 237.4"), (280, 31, 17), (71677, 10453, 11505), NARROW, (5, 10)),
    Counted(183, F87, 17, 25, 17, 95000, 24000, 45000, 5588, 66, 892000000, 64, 198, 1385, 10, 4, 1008, 2048, 2, "early", 1, 88100, ("45.07 80.4 801.0", "59.36 105.9 1055.0"), (265, 42, 12), (95026,), NARROW, (5, 10)),
    Counted(184, F87, 17, 25, 17, 100000, 24500, 45000, 4819, 99, 932000000, 128, 122, 1869, 11, 7, 1004, 1170, 2, "late", 1, 56500, ("81.02 47.95 2778.0", "120.2 71.12 4120.0"), (239, 61, 3), (138370,), NARROW, (5, 10)),
    Counted(185, F87, 13, 19, 13, 92500, 23000, 45000, 4237, 49, 726000000, 64, 198, 836, 8, 2, 1014, 8192, 2, "early", 1, 337500, ("27.64 29.33", "34.45 36.57"), (57, 14), (182864,), NARROW, (5, 10)),
    Counted(186, F87, 13, 19, 13, 95000, 21500, 70000, 3901, 95, 815000000, 128, 122, 1318, 10, 4, 1016, 4096, 2, "late", 1, 180000, ("17.1 37.46", "22.46 49.2"), (63, 10), (129950,), NARROW, (5, 10)),
]
