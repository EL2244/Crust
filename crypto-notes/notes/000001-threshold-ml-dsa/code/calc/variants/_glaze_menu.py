"""Rows of a menu for Glaze on the lasting key with samples and levers (proofs/glaze-menu.md): one key on chained groups, one row for each size of set.

A row is a Menu: the fields of Sized, the tuning of its class ("17" or "mix"; "" with h = 0 for replicated pieces) and an Opt, which holds the levers.
  rule    the steering rule, a key of RATES, whose value maps (row) to the pass of the hints, the shares of failures by quarter of the score, and the pass of the box
  cells   bytes of a commitment, or 0 for 11 bits;  noise  variance that a signer's rounding takes from the second part, or None for cells of 11 bits
  margin  a factor on the margin of a cheater's score;  omega  a factor on omega^2;  mu  the budget of the level;  fail  the chance that this row fails a key
  less    scores that leave the sum (a host);  rest  a factor on the variance of a rest;  more  bytes (sent, received) added to an attempt, to a call and to a session
The spread of the filter is a field of the format: F65._replace(spread=x). A comb is a key of COMBS, SUP and late.squares.
lift(r, **levers) turns a Sized row into a Menu, fit(r) searches widths and block and settles all columns, and cells_of(r) gives the prices.
"""
import itertools

import _earned_larger_groups as chained
import _glaze_sized as sized
import _sized_lasting as lasting
import _sized_samples as samples
from _glaze_sized import *
from _sized_samples import best, firsts, levered, often

Opt = namedtuple("Opt", "rule cells noise margin omega mu fail less rest more", defaults=(RULE, 0, None, 1.0, 1.0, MOST, 0.015, 0, 1.0, ((0, 0), (0, 0), (0, 0))))
stored = functools.cache(lambda h, tune: chained.Stored(h, tune))


def plain_rate(r):
    rule = r.opt.rule
    c, least_ = joined._quarters(r.fmt.name, *rule[:2])
    share = np.exp(joined._basis(max(r.dev2, least_), r.dev0)[:5] @ c)
    return hints(r.fmt, rule, r.dev2, r.dev0), share / share.mean(), boxes(r.fmt, r.dev1)


RATES = {RULE: plain_rate, (64, 12, 1 / 256): plain_rate}


class Menu(namedtuple("Menu", Sized._fields + ("tune", "opt")), Sized):
    __slots__ = ()
    key = property(lambda r: stored(r.h, r.tune) if r.tune else key_of(r.t, r.n, r.h))
    rest = property(lambda r: r.opt.rest * float(r.key.variance(r.signers) if r.h else Row.rest.fget(r)))
    name = property(lambda r: Sized.name.fget(r) + (" mix" if r.tune == "mix" else ""))
    omega2 = property(lambda r: Row.omega2.fget(r) * Fraction(r.opt.omega))
    margin = property(lambda r: r.opt.margin * joined.row_margin(r))
    scores = property(lambda r: r.signers - r.opt.less)
    cells = property(lambda r: r.opt.cells or 352 * r.fmt.k)
    rate = property(lambda r: RATES[r.opt.rule](r))

    @property
    def variances(r):
        cut = Fraction(4092 ** 2, 12) + 256 if r.opt.noise is None else Fraction(r.opt.noise)
        return Fraction(r.dev1 ** 2, r.signers) - 256, Fraction(r.dev2 ** 2, r.signers) - cut, Fraction(r.dev0 ** 2, r.signers) - cut


def lift(r, tune="", **levers):
    if isinstance(r, Menu):
        return r._replace(opt=r.opt._replace(**levers))
    return Menu(*r, tune, Opt(**{"fail": 0.005 if r.signers > r.t else 0.015, **levers}))


class Level(sized.Level):
    """The level of sized rows, on the scores and the margin of the row."""

    def __init__(self, r, line=0.0, **k):
        self.units, s = r.units, getattr(r, "scores", r.signers)
        line += (sqrt(2 * log(4 * r.most)) - 10.05) / (r.big_b * sqrt(s))
        Budget.__init__(self, s, r.big_b, r.wide, getattr(r, "margin", None) or joined.row_margin(r), r.comb, line=line, **k)


sized.Level = Level
_classes, _parts, _levered = lasting.classes, lasting.parts, samples.levered


@functools.cache
def classes(r, k, rule):
    if not isinstance(r, Menu):
        return _classes(r, k, rule)
    each, (pass_, share, box) = (1 - exp(-W)) / exp(r.level / 1000), r.rate
    over = lambda x: ((1 - each * x) ** k - (1 - each) ** k) / (1 - (1 - each) ** k)
    return 1 - (1 - each) ** k, [over(j / 4) - over((j + 1) / 4) for j in range(4)], [(1 - (1 - pass_) * s) * math.prod(box) for s in share]


def parts(r, k, toss, proof):
    (a, b), (c, d) = _parts(r, k, toss, proof)
    if not isinstance(r, Menu):
        return (a, b), (c, d)
    gap, (x, y, _) = r.cells - 352 * r.fmt.k, r.opt.more
    return (a + k * (gap + x[0]), b + k * x[1]), (c + y[0], d + gap + y[1])


def levered(r, *a, **k):
    x = _levered(r, *a, **k)
    return x if x is None or not isinstance(r, Menu) else (tuple(u + v for u, v in zip(x[0], r.opt.more[2])), *x[1:])


lasting.classes = samples.classes = classes
lasting.parts = samples.parts = parts
samples.levered = levered


def keyed(r, count=60000):
    """The least B at which the union bound on a failed key is the row's share."""
    for _ in range(4):
        fails, m0 = key_fails(r, count), r.derived[0]
        r = r._replace(b5=least(r.b5 * 8 // 10, r.b5 * 13 // 10, lambda b: fails(r._replace(b5=b).big_b)[0] <= r.opt.fail))
        if r.derived[0] == m0:
            break
    return r


def barred(r):
    rate = r.rate[0] * r.rate[2][0]
    return r._replace(bar=int(1024 * rate - 3 * sqrt(1024 * rate * (1 - rate))) // 2 * 2)


def settle(r):
    """B, D_0, slack, level, chain and bar for the widths, m_1, comb and block of a row."""
    for _ in range(3):
        was, r = r.d0, padded(keyed(r))
        if r.d0 == was:
            break
    return barred(levelled(slacked(keyed(r) if r.d0 else r), r.opt.mu))


def quick(r, k, j, rounds=7.5):
    """Bytes both ways for a set that signs often, on one large session: a fast stand-in for often()."""
    blocks = max(j, 12000 // (55 * k) // j * j)
    x, y = levered(r, k, blocks, 4, False, 1), levered(r, k, blocks, 12, False, 1)
    calls, out = lasting.stage(r, k, j, j, RULE)
    signs = 1 - sum(out.values())
    cost = [((1.5 * w - 0.5 * u) * 1.25 * j / blocks + j * e + calls * (c + (u - w) / 8)) / signs for w, e, c, u in zip(*x[:3], y[0])]
    return sum(cost) + 3e5 * max(0, (2 + 3 * calls) / signs - rounds)


mean_gamma = lambda r: sum(a * w for a, w in gamma_weights(r))


def fit(r, rounds=7.5, keep=2, combs=(64, 128), step=(2500, 500, 5000), span=(0.12, 0.12)):
    """A search near the widths of r, on a model of B and a table of levels; the best picks are settled by the programs of the row."""
    a = keyed(r._replace(d0=0, b5=round(1e5 * sqrt(1.6 * r.fmt.tau * mean_gamma(r)))), 20000)
    c1 = a.big_b ** 2 * (1 - float(a.omega2)) / (1 + a.wide) / mean_gamma(a)
    b = keyed(a._replace(d0=round(a.b5 / 25)), 20000)
    c2 = (b.big_b ** 2 - (b.d0 / 1e4) ** 2) / (1 + b.wide) / mean_gamma(b)
    z, grid, table, need = sqrt(2 * log(r.most / r.opt.mu)), a.big_b * np.array([0.85, 0.925, 1.0, 1.08, 1.17]), {}, {}
    for c in combs:
        tried = [[levelled(slacked(a._replace(b5=round(1e5 * x), comb=c, m1=max(4, round(f * x * z ** 1.6 / sqrt(r.scores) * 215)))), r.opt.mu) for f in ((0.75, 1.0, 1.3) if c == combs[0] else (1.0,))] for x in grid]
        table[c] = [min(t, key=lambda y: y.level + 12 * y.chain) for t in tried]
        need[c] = padded(a._replace(comb=c, m1=table[combs[0]][2].m1, k=max(2, round(exp(table[c][2].level / 1000) / 6)))).d0 / 1e4
    found = []
    for d1 in range(*(int(r.dev1 * (1 + s * span[0])) // step[0] * step[0] for s in (-1, 1)), step[0]):
        for d2 in range(*(int(r.dev2 * (1 + s * span[1])) // step[1] * step[1] for s in (-1, 1)), step[1]):
            for d0 in range(40000, 70001, step[2]):
                y = a._replace(dev1=d1, dev2=d2, dev0=d0)
                v, g, om = y.variances, mean_gamma(y), float(y.omega2)
                if not (0 < v[1] <= v[2] <= v[0] <= 38 * v[1] and v[0] < 51430 ** 2 and om < 0.096):
                    continue
                (p, _, box), c_ = y.rate, min(table, key=lambda c: need[c] + (c > 64) * 1e-9)
                for c in table:
                    big = sqrt(max(c1 * g / (1 - om), c2 * g + need[c] ** 2 if need[c] else 0))
                    if grid[0] <= big <= grid[-1]:
                        at = lambda f, t=table[c]: float(np.interp(big, grid, [f(u) for u in t]))
                        w = y._replace(b5=round(1e5 * big), comb=c, level=round(at(lambda u: u.level)), chain=round(at(lambda u: u.chain)), m1=round(at(lambda u: u.m1, table[combs[0]])))
                        ok = p * math.prod(box)
                        found.append((1.5 * exp(w.level / 1000) * (w.cells + 2 * (400 + 25 * w.chain + (c == 128) * 230)) / ok ** 0.9 + (8000 * r.t + 20000) / ok, w))
    ranked = []
    for _, y in sorted(found, key=lambda x: x[0])[:90:3]:
        mean = exp(y.level / 1000) / (1 - exp(-W))
        ways = {(max(2, round(mean * f / j)), j) for j in (1, 2, 3, 4) for f in (0.6, 0.75, 0.9, 1.1, 1.3) if j == 1 or mean * f / j >= 5}
        ranked.append(min(((quick(y, k, j, rounds), y._replace(k=k, side=j)) for k, j in ways), key=lambda x: x[0]))
    near, model = sorted((blocked(y, False) for _, y in sorted(ranked, key=lambda x: x[0])[:4]), key=both), {(y.dev1, y.dev2, y.dev0, y.comb): y for _, y in found}
    for _ in range(8):
        y = near[0]
        moves = [(a, b, c) for a, b, c in itertools.product((-1, 0, 1), repeat=3) if abs(a) + abs(b) + abs(c) == 1 or a == b != 0 == c]
        tried = [model.get((y.dev1 + a * step[0], y.dev2 + b * step[1], y.dev0 + c * step[2], y.comb)) for a, b, c in moves]
        tried = [w._replace(k=max(2, round(y.k * exp((w.level - y.level) / 1000))), side=y.side) for w in tried if w]
        near = sorted(set(near + tried), key=both)
        if near[0] == y:
            break
        near = sorted(set(near + [blocked(near[0], False)]), key=both)
    return min((blocked(settle(y)) for y in near[:keep]), key=both)


@functools.cache
def both(r):
    """Bytes both ways of a first signature within 22 rounds and of a later one within 7.5."""
    x = best(firsts(r, True, js=range(1, 9), aheads=(1,), lever=(1, True)), 22), often(r, 7.5, js=range(1, 6), lever=True)
    return sum(sum(y["cost"]) for y in x) if all(x) else 1e12


def blocked(r, ripple_=True):
    """The block size with the fewest bytes among those that keep the ripple."""
    ks = {max(2, round(r.k * f)) for f in (0.6, 0.7, 0.8, 0.9, 1, 1.12, 1.25)}
    return min((y for y in (r._replace(k=k) for k in ks) if y.k >= r.k or not ripple_ or padded(y).d0 <= r.d0), key=both)


def cells_of(r, first=(16, 18, 22, 26), later=(7.5, 10), sure=(20,)):
    """Prices: first signatures where pools repeat, at chance 0.99, and for a set that signs often, within these mean rounds."""
    again = firsts(r, True, js=range(1, 13), lever=(1, True))
    once = firsts(r, False, js=range(1, 13), aheads=(1, 2), lever=(1, True)) if sure else []
    return dict(again=[best(again, m) for m in first], sure=[best(once, m) for m in sure], often=[often(r, m, js=range(1, 6), lever=True) for m in later])


show = lambda x: "none" if x is None else "%.0f; %.0f (%.1f)" % (x["cost"][0] / 1e3, x["cost"][1] / 1e3, x["rounds"])
line = lambda r: "Menu(%d, F%s, %s, %s, %d, %g, %d, %r, Opt(fail=%g))" % (r.no, r.fmt.name, ", ".join(str(y) for y in r[2:18]), {TILT: "TILT", LESS: "LESS"}.get(r.rho, r.rho), r.h, r.lq, r.side, r.tune, r.opt.fail)
SHARES = {17: 0.014, **{s: 0.002 for s in range(18, 26)}}
START = {"65": {17: (127500, 30500), 18: (122500, 29500), 19: (120000, 28500), 20: (117500, 28500), 21: (117500, 28000), 22: (117500, 28000), 23: (115000, 27500), 24: (115000, 27500), 25: (115000, 27500)},
         "87": {17: (102500, 25000), 18: (100000, 24500), 19: (97500, 24000), **{s: (97500, 23500) for s in range(20, 26)}}}


def start(no, fmt, size, h, tune, **levers):
    return Menu(no, fmt, 17, 25, size, *START[fmt.name][size], 55000, 10000, 100, 10 ** 9, 64, 0, 0, 0, 8, 0, 0, TILT if fmt.name == "65" else LESS, h, 44, 1, tune, Opt(**{"fail": SHARES[size], **levers}))


MENU = [
    Menu(401, F65, 17, 25, 17, 127500, 30500, 60000, 14571, 221, 2159000000, 64, 0, 4410, 18, 15, 862, 0, TILT, 9, 44, 3, '17', Opt(fail=0.014)),
    Menu(402, F65, 17, 25, 18, 125000, 29500, 60000, 12049, 174, 1804000000, 64, 0, 3719, 16, 18, 918, 0, TILT, 9, 44, 2, '17', Opt(fail=0.002)),
    Menu(403, F65, 17, 25, 19, 122500, 30000, 55000, 10559, 148, 1597000000, 64, 0, 3327, 15, 7, 904, 0, TILT, 9, 44, 2, '17', Opt(fail=0.002)),
    Menu(404, F65, 17, 25, 20, 122500, 29500, 55000, 9724, 132, 1482000000, 64, 0, 3128, 15, 9, 926, 0, TILT, 9, 44, 1, '17', Opt(fail=0.002)),
    Menu(405, F65, 17, 25, 21, 122500, 29000, 55000, 9095, 119, 1396000000, 64, 0, 2987, 14, 8, 944, 0, TILT, 9, 44, 2, '17', Opt(fail=0.002)),
    Menu(406, F65, 17, 25, 22, 120000, 28500, 55000, 8634, 111, 1333000000, 64, 0, 2892, 14, 7, 964, 0, TILT, 9, 44, 2, '17', Opt(fail=0.002)),
    Menu(407, F65, 17, 25, 23, 120000, 28500, 55000, 8080, 88, 1258000000, 64, 0, 2761, 14, 7, 964, 0, TILT, 9, 44, 1, '17', Opt(fail=0.002)),
    Menu(408, F65, 17, 25, 24, 120000, 29000, 55000, 7506, 91, 1182000000, 64, 0, 2614, 13, 5, 948, 0, TILT, 9, 44, 2, '17', Opt(fail=0.002)),
    Menu(409, F65, 17, 25, 25, 117500, 28000, 55000, 7353, 81, 1161000000, 64, 0, 2607, 13, 5, 978, 0, TILT, 9, 44, 1, '17', Opt(fail=0.002)),
    Menu(411, F65, 17, 25, 17, 127500, 30500, 60000, 15072, 228, 2230000000, 64, 0, 4556, 19, 29, 862, 0, TILT, 6, 44, 3, '17', Opt(fail=0.014)),
    Menu(412, F65, 17, 25, 18, 127500, 30500, 60000, 11914, 173, 1785000000, 64, 0, 3676, 16, 7, 862, 0, TILT, 6, 44, 3, '17', Opt(fail=0.002)),
    Menu(413, F65, 17, 25, 19, 125000, 29500, 60000, 10782, 150, 1628000000, 64, 0, 3403, 15, 8, 918, 0, TILT, 6, 44, 3, '17', Opt(fail=0.002)),
    Menu(414, F65, 17, 25, 20, 120000, 29000, 55000, 10084, 136, 1531000000, 64, 0, 3243, 15, 10, 948, 0, TILT, 6, 44, 2, '17', Opt(fail=0.002)),
    Menu(415, F65, 17, 25, 21, 122500, 29000, 55000, 9250, 106, 1417000000, 64, 0, 3042, 14, 8, 944, 0, TILT, 6, 44, 1, '17', Opt(fail=0.002)),
    Menu(416, F65, 17, 25, 22, 120000, 28500, 55000, 8782, 113, 1353000000, 64, 0, 2942, 14, 7, 964, 0, TILT, 6, 44, 1, '17', Opt(fail=0.002)),
    Menu(417, F65, 17, 25, 23, 120000, 28500, 55000, 8218, 77, 1277000000, 64, 0, 2808, 14, 6, 964, 0, TILT, 6, 44, 2, '17', Opt(fail=0.002)),
    Menu(418, F65, 17, 25, 24, 120000, 28500, 55000, 7732, 82, 1212000000, 64, 0, 2697, 13, 10, 964, 0, TILT, 6, 44, 1, '17', Opt(fail=0.002)),
    Menu(419, F65, 17, 25, 25, 120000, 28000, 55000, 7423, 74, 1170000000, 64, 0, 2632, 13, 9, 974, 0, TILT, 6, 44, 1, '17', Opt(fail=0.002)),
    Menu(421, F65, 17, 25, 17, 127500, 31000, 60000, 14658, 223, 2171000000, 64, 0, 4438, 18, 16, 830, 0, TILT, 9, 44, 4, 'mix', Opt(fail=0.014)),
    Menu(422, F65, 17, 25, 18, 125000, 29500, 60000, 11646, 169, 1748000000, 64, 0, 3594, 16, 16, 918, 0, TILT, 9, 44, 2, 'mix', Opt(fail=0.002)),
    Menu(423, F65, 17, 25, 19, 125000, 29500, 55000, 10002, 140, 1520000000, 64, 0, 3153, 15, 10, 922, 0, TILT, 9, 44, 2, 'mix', Opt(fail=0.002)),
    Menu(424, F65, 17, 25, 20, 120000, 28500, 55000, 9327, 98, 1427000000, 64, 0, 3004, 14, 8, 964, 0, TILT, 9, 44, 2, 'mix', Opt(fail=0.002)),
    Menu(425, F65, 17, 25, 21, 122500, 29000, 55000, 8382, 97, 1299000000, 64, 0, 2755, 14, 7, 944, 0, TILT, 9, 44, 1, 'mix', Opt(fail=0.002)),
    Menu(426, F65, 17, 25, 22, 117500, 28500, 55000, 7979, 102, 1245000000, 64, 0, 2678, 13, 5, 966, 0, TILT, 9, 44, 1, 'mix', Opt(fail=0.002)),
    Menu(427, F65, 17, 25, 23, 117500, 28000, 55000, 7543, 88, 1187000000, 64, 0, 2579, 13, 5, 978, 0, TILT, 9, 44, 1, 'mix', Opt(fail=0.002)),
    Menu(428, F65, 17, 25, 24, 115000, 28000, 55000, 7139, 68, 1133000000, 64, 0, 2487, 13, 8, 980, 0, TILT, 9, 44, 1, 'mix', Opt(fail=0.002)),
    Menu(429, F65, 17, 25, 25, 120000, 28500, 55000, 6567, 78, 1059000000, 64, 0, 2332, 12, 4, 964, 0, TILT, 9, 44, 1, 'mix', Opt(fail=0.002)),
    Menu(431, F65, 17, 25, 17, 125000, 30500, 60000, 15457, 235, 2285000000, 64, 0, 4670, 19, 19, 868, 0, TILT, 6, 44, 4, 'mix', Opt(fail=0.014)),
    Menu(432, F65, 17, 25, 18, 122500, 29500, 60000, 11909, 172, 1785000000, 64, 0, 3675, 16, 10, 922, 0, TILT, 6, 44, 2, 'mix', Opt(fail=0.002)),
    Menu(433, F65, 17, 25, 19, 120000, 29000, 60000, 10370, 145, 1571000000, 64, 0, 3268, 15, 11, 946, 0, TILT, 6, 44, 1, 'mix', Opt(fail=0.002)),
    Menu(434, F65, 17, 25, 20, 122500, 29500, 55000, 9140, 124, 1402000000, 64, 0, 2943, 14, 8, 926, 0, TILT, 6, 44, 2, 'mix', Opt(fail=0.002)),
    Menu(435, F65, 17, 25, 21, 122500, 29000, 55000, 8481, 97, 1312000000, 64, 0, 2787, 14, 7, 944, 0, TILT, 6, 44, 2, 'mix', Opt(fail=0.002)),
    Menu(436, F65, 17, 25, 22, 117500, 28500, 60000, 8057, 103, 1255000000, 64, 0, 2710, 13, 6, 964, 0, TILT, 6, 44, 1, 'mix', Opt(fail=0.002)),
    Menu(437, F65, 17, 25, 23, 117500, 28000, 55000, 7631, 89, 1198000000, 64, 0, 2608, 13, 5, 978, 0, TILT, 6, 44, 1, 'mix', Opt(fail=0.002)),
    Menu(438, F65, 17, 25, 24, 115000, 28000, 55000, 7223, 85, 1145000000, 64, 0, 2516, 13, 8, 980, 0, TILT, 6, 44, 1, 'mix', Opt(fail=0.002)),
    Menu(439, F65, 17, 25, 25, 120000, 28500, 55000, 6643, 70, 1068000000, 64, 0, 2367, 12, 7, 964, 0, TILT, 6, 44, 1, 'mix', Opt(fail=0.002)),
    Menu(441, F87, 17, 25, 17, 102500, 25000, 50000, 5885, 89, 972000000, 64, 228, 1797, 11, 4, 1002, 0, LESS, 6, 44, 1, '17', Opt(fail=0.014)),
    Menu(442, F87, 17, 25, 18, 100000, 24500, 50000, 4659, 67, 823000000, 64, 160, 1446, 10, 3, 1008, 0, LESS, 6, 44, 1, '17', Opt(fail=0.002)),
    Menu(443, F87, 17, 25, 19, 100000, 24000, 50000, 4125, 47, 762000000, 64, 131, 1307, 9, 2, 1012, 0, LESS, 6, 44, 1, '17', Opt(fail=0.002)),
    Menu(444, F87, 17, 25, 20, 100000, 24000, 50000, 3729, 38, 720000000, 64, 113, 1204, 9, 2, 1012, 0, LESS, 6, 44, 1, '17', Opt(fail=0.002)),
    Menu(445, F87, 17, 25, 21, 97500, 24000, 50000, 3437, 34, 690000000, 64, 101, 1133, 9, 2, 1014, 0, LESS, 6, 44, 1, '17', Opt(fail=0.002)),
    Menu(446, F87, 17, 25, 22, 97500, 24000, 50000, 3190, 31, 666000000, 64, 92, 1072, 9, 2, 1014, 0, LESS, 6, 44, 1, '17', Opt(fail=0.002)),
    Menu(447, F87, 17, 25, 23, 102500, 24500, 60000, 2907, 27, 640000000, 64, 85, 996, 9, 2, 1006, 0, LESS, 6, 44, 1, '17', Opt(fail=0.002)),
    Menu(448, F87, 17, 25, 24, 97500, 24000, 50000, 2797, 33, 630000000, 64, 79, 976, 9, 2, 1014, 0, LESS, 6, 44, 1, '17', Opt(fail=0.002)),
    Menu(449, F87, 17, 25, 25, 97500, 24000, 50000, 2648, 24, 617000000, 64, 75, 941, 8, 2, 1014, 0, LESS, 6, 44, 1, '17', Opt(fail=0.002)),
]
MENUS = {"A": range(401, 410), "B": range(411, 420), "C": range(421, 430), "D": range(431, 440), "E": range(441, 450)}
BESIDE = [  # priced beside the menus, and listed in none
    Menu(491, F65, 17, 25, 17, 127500, 30500, 60000, 14788, 224, 2190000000, 64, 0, 4483, 18, 16, 862, 0, TILT, 7, 44, 4, '17', Opt(fail=0.014)),
    Menu(492, F65, 17, 25, 17, 127500, 30500, 60000, 14634, 220, 2168000000, 64, 0, 4430, 18, 16, 862, 0, TILT, 8, 44, 3, '17', Opt(fail=0.014)),
    Menu(493, F87, 17, 25, 17, 102500, 25000, 50000, 5433, 65, 916000000, 128, 142, 1660, 11, 3, 1002, 0, LESS, 9, 44, 1, '17', Opt(fail=0.014)),
    Menu(494, F87, 17, 25, 17, 102500, 25000, 55000, 5971, 91, 983000000, 64, 228, 1823, 11, 4, 1002, 0, LESS, 6, 44, 1, 'mix', Opt(fail=0.014)),
    Menu(495, F87, 17, 25, 18, 100000, 24500, 50000, 4508, 58, 806000000, 64, 160, 1399, 10, 3, 1008, 0, LESS, 6, 44, 1, 'mix', Opt(fail=0.002)),
    Menu(496, F87, 17, 25, 19, 100000, 24000, 55000, 3887, 41, 737000000, 64, 131, 1230, 9, 2, 1012, 0, LESS, 6, 44, 1, 'mix', Opt(fail=0.002)),
    Menu(497, F65, 17, 25, 17, 127500, 31000, 60000, 14883, 226, 2203000000, 64, 0, 4500, 19, 17, 830, 0, TILT, 7, 44, 4, 'mix', Opt(fail=0.014)),
    Menu(498, F65, 17, 25, 19, 125000, 29500, 55000, 10054, 123, 1527000000, 64, 0, 3170, 15, 6, 922, 0, TILT, 7, 44, 2, 'mix', Opt(fail=0.002)),
]

if __name__ == "__main__":  # python3 _glaze_menu.py 65:9:17:17,18 ...   (format, h, tuning, sizes)
    for word in sys.argv[1:]:
        f, h, tune, sizes = word.split(":")
        for s in map(int, sizes.split(",")):
            r = fit(start(0, F65 if f == "65" else F87, s, int(h), tune))
            x = cells_of(r)
            print("    %s,  # %s | %s | %s" % (line(r), "; ".join(map(show, x["again"])), show(x["sure"][0]), "; ".join(map(show, x["often"]))), flush=True)
