"""Finer constants for rows of the menu (proofs/glaze-menu.md, statements C): omega from the row's own shape, a finer relation, smaller combs, a larger budget.

fine(r, **con) turns a Sized or Menu row into a Fine row, on which fit, settle and cells_of of _glaze_menu.py run as they stand. The fields of Con are
  shape   True for the least multiple of 2^-12 at which the mean dual sum at omega^2 Sigma_0 is under 2^-334 (Lemma C1), or n for omega^2 = 1/n (priced only)
  a, rot, r1   bits of the direction, of the rotation and of the dither;  over  the room of the norm of a;  values  listed values that the relation adds
  floor   a floor on kappa^2, as a share of the mean of Gamma (priced only);  shells  a table of shells (priced only);  w  the window
  order, ripple   log2 of the order and the budget of the ripple;  FINER holds the fields of the finer relation (Lemma C3)
The comb is the field comb of the row: 128, 64, 60 for the new comb of 64 points on two and four bits (Lemma C2), or 32 and 16 (priced only). The budget is opt.mu.
The trial rows: lift(fine(r, shape=128, **FINER), mu=0.55)._replace(comb=60), then settle(r), or fit(r, combs=(60, 128)).
"""
import json

import _glaze_menu as menu
import lasting_samples_levers as levers
from _glaze_menu import *

sys.path.insert(0, os.path.join(HERE, "..", "rime"))
renyi = import_module("_renyi")
Con = namedtuple("Con", "shape a rot r1 over values floor shells w order ripple", defaults=(False, 12, 13, 14, 5, 0, 0.0, None, 3.5, 14, RIPPLE))
GOOD, FINER = -334, dict(a=13, rot=15, values=14)  # ten more limbs and rows, and 30 more bytes of z, weigh as 14 values


def dual(fmt, v, om, top=256):
    """log2 of the mean dual sum at om times the variances v, by the count of Rime's appendix on three widths."""
    s, terms = [Q / sqrt(2 * math.pi * om * float(x)) for x in v], []
    for j in range(top):
        r2 = (fmt.k - 1) * renyi.ln_ideal(s[1], j) + renyi.ln_ideal(s[2], j)
        terms.append(lb(256, j) * LN2 + fmt.l * (renyi.ln_ideal(s[0], j) - (256 - j) * log(Q)) + (r2 + log(-np.expm1(-r2)) if r2 > 0 else -np.inf))
    return float(logsumexp(terms) / LN2)


def dual_rest(fmt, v, om):
    """log2 of the mean dual sum at the variances v, narrowed by om on 256 directions: for each j the lesser of the bound at om v and om^-128 times the whole mass at v."""
    terms, at = [], lambda s, j: (fmt.l * renyi.ln_ideal(s[0], j), (fmt.k - 1) * renyi.ln_ideal(s[1], j) + renyi.ln_ideal(s[2], j))
    low, whole = ([Q / sqrt(2 * math.pi * y * float(x)) for x in v] for y in (om, 1))
    for j in range(256):
        a, b = at(low, j)
        terms.append(lb(256, j) * LN2 - fmt.l * (256 - j) * log(Q) + min(a + (b + log(-np.expm1(-b)) if b > 0 else -np.inf), sum(at(whole, j)) - 128 * log(om)))
    return float(logsumexp(terms) / LN2)


@functools.cache
def shaped(fmt, v):
    at_one = 128 * (fmt.l * log2(1 / (2 * math.pi * v[0])) + (fmt.k - 1) * log2(Q * Q / (2 * math.pi * v[1])) + log2(Q * Q / (2 * math.pi * v[2])))
    return Fraction(ceil(4096 * 2.0 ** ((at_one - GOOD + 0.01) / (128 * (fmt.k + fmt.l)))), 4096)


class Fine(namedtuple("Fine", Menu._fields + ("con",)), Menu):
    __slots__ = ()
    omega2 = property(lambda r: shaped(r.fmt, r.variances) if r.con.shape is True else Fraction(1, r.con.shape) if r.con.shape else Menu.omega2.fget(r))
    beta = property(lambda r: 1 + r.con.over / 2 ** r.con.a)
    margin = property(lambda r: r.slack * UNIT + (r.derived[0] * HIGH[-1] * (1024 if r.con.a > 12 else 512) + 1) * UNIT + HIGH[-1] * r.big_b * r.beta * 2.1e-5)


def fine(r, **con):
    return r._replace(con=r.con._replace(**con)) if isinstance(r, Fine) else Fine(*lift(r), Con(**con))


def gap_fails(r, slack=None):
    """log2 of the bound on a gap past the slack, as slack_fails, at the bits of the row."""
    (m0, s, _), b, t, c, (x, mass) = r.derived, r.big_b, r.wide, r.con, joined.BINS
    s, ys = s / 2 ** 64, joined.YS
    r2, bias, y = x + 2.0 ** -11, 2.0 ** -16.14, ys / (2 * sqrt(257))
    room = (slack or r.slack) * UNIT - m0 * HIGH[-1] * 1024 * UNIT / 2 - 2.0 ** -29 - 2 * UNIT - t * (x + 2.0 ** -12) * 2.0 ** -11
    se, sa = r2 * b * 2.0 ** -c.a * (1 + bias) / sqrt(12), (b * 2.0 ** -11 + x / s + bias * r2 * b) / sqrt(257)
    rest, lam = (r2 * b * (2 ** c.a + sqrt(257) / 2) * 2.0 ** -(c.a + c.rot)) ** 2 / 4 + 4.0 ** -c.r1, ys / ((se + sa) * sqrt(12))
    e = (se / (se + sa) * 257 * np.log(np.sinh(y) / y) + lam * lam * (sa * (se + sa) + rest) / 2 - lam * room).min(1)
    return (logsumexp(mass + np.minimum(e, 0)) + LN2) / LN2


class within:
    """The programs of _glaze_joined.py read these numbers as globals."""
    def __init__(s, r): s.new = dict(BETA=r.beta, R1=2.0 ** -r.con.r1, W=r.con.w, **(dict(zip(("CHANCE", "LOW", "HIGH"), r.con.shells)) if r.con.shells else {})) if isinstance(r, Fine) else {}
    def __enter__(s):
        s.old = {k: getattr(joined, k) for k in s.new}
        vars(joined).update(s.new)
    def __exit__(s, *a): vars(joined).update(s.old)


class Level(menu.Level):
    def __init__(self, r, line=0.0, **k):
        self.row = r
        with within(r):
            super().__init__(r, line, **({"bits": r.con.rot, **k} if isinstance(r, Fine) else k))

    def parts(self, *a):
        with within(self.row):
            return super().parts(*a)

    def tails(self, *a):
        with within(self.row):
            return super().tails(*a)


_slacked, _needs, _classes, _counts, _coin, _layout, _cost = sized.slacked, joined.needs, menu.classes, samples.counts, levers.coin, levers.layout, sized.ripple_cost


def slacked(r):
    return r._replace(slack=10 ** 6 * least(20, 4290, lambda x: gap_fails(r, x * 10 ** 6) <= goal_f(r) - (0.04 if r.con.a > 12 else 0.02))) if isinstance(r, Fine) else _slacked(r)


def needs(gamma, r):
    if isinstance(r, Fine) and r.con.floor:
        low = r.con.floor * mean_gamma(r)
        return np.maximum(_needs(np.maximum(gamma, low), r._replace(d0=0)), _needs(gamma, r) if r.d0 else 0)
    return _needs(gamma, r)


@functools.cache
def classes(r, k, rule):
    if isinstance(r, Fine) and r.con.w != W:
        r = r._replace(level=r.level - 1000 * log((1 - exp(-r.con.w)) / (1 - exp(-W))), con=r.con._replace(w=W))
    return _classes(r, k, rule)


counts = lambda r: (lambda x: (x[0], x[1], x[2] + r.con.values, x[3]))(_counts(r)) if isinstance(r, Fine) else _counts(r)


def coin(n, points, tree, cross):
    """Combs of 32 and 16: two low bits on three or two high bits, all pairs inside a unit from crosses."""
    if points >= 64:
        return _coin(n, points, tree, cross)
    s, q, pairs, rounds = _coin(n, 64, tree, True)
    return s - {60: 0, 32: 1, 16: 2}[points], q - {60: 1, 32: 5, 16: 6}[points], pairs, rounds


def layout(r, b, g, tree, cross, lanes):
    """On the small combs the low bits are a unit of two, which takes the place of a pair of the chain, and so are the high bits of the comb of 16."""
    if r.comb >= 64:
        return _layout(r, b, g, tree, cross, lanes)
    (s, q, pairs, _), c = coin(r.chain, r.comb, tree, True), b * r.k
    slots, full = c * (s + q + 1) + 4 * b + g * lanes * (s + q + 1), up(c, 256) * (r.comb != 16)
    more = up(max(up(c * (pairs + 1 + (r.comb == 16)), 2) - (256 * full - c * (r.comb != 16)), 0), 256)
    samples_ = max(up(slots, 256), 4 * (full + more))
    return slots, samples_, samples_ + (6 if r.comb == 60 else 4) * full + 2 * more, c * s, c * (q + 1) + g * lanes


WEIGHT = {128: 3, 64: 8, 60: 24, 32: 16, 16: 8}  # the factor of h 2^-77 for the cut of the radius


def ripple_cost(r, x, released=None):
    """Lambda_r at the order of the row, on the scale of the bound 0.005, so that padded() reads it as it stands."""
    if not isinstance(r, Fine):
        return _cost(r, x, released)
    q, order = released or r.released, 2 ** r.con.order
    grow = (1 + 1.01 * 2.0 ** -CUT_B) ** order
    return (q * (2.0 ** x[1] + grow * 0.501 * order * 4.0 ** x[0]) + grow * WEIGHT[r.comb] * r.units / r.k * 2.0 ** -77) * RIPPLE / r.con.ripple


def rippled(r, h=None):
    with within(r):
        return _rippled(r, h)


_rippled = sized.rippled
sized.ripple_cost, sized.rippled = ripple_cost, rippled
if os.path.exists(os.path.join(HERE, "_glaze_menu_combs.json")):
    for n, pts in json.load(open(os.path.join(HERE, "_glaze_menu_combs.json"))).items():
        e = np.sort(np.array(pts) * UNIT)
        COMBS[int(n)], SUP[int(n)] = pts, ceil(1e4 * max(exp(e[j]) * ((len(e) - j) / (2 * len(e)) + 0.5) for j in range(len(e)))) / 1e4

sized.Level = menu.Level = Level
sized.slacked = menu.slacked = slacked
joined.needs = needs
menu.classes = lasting.classes = samples.classes = classes
samples.counts, levers.coin, levers.layout = counts, coin, layout
