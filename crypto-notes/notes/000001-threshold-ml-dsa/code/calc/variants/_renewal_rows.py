"""Classes and rows of Glaze on small groups for a key that is renewed (proofs/glaze-renewal.md): variances times a factor w, a dithered rest, and up to T' honest signers.
The programs for level, slack, ripple, key check and tail are those of _glaze_joined.py and _groups_tail.py. Run as a script, it searches rows: python3 _renewal_rows.py NO ..."""
import json

import _glaze_joined as joined
import _groups_tail as tail
from _groups_tail import *
from glaze_joined_prices import both, full, mean_block, price

DITHER, GOAL = 8, 0.26
STORE = os.path.join(HERE, "_renewal_rows.json")


@functools.cache
def wide_key(t, n, h, w):
    key = Key(t, n, h)
    key.alpha = {z: a * Fraction(w, 100) for z, a in key_of(t, n, h).alpha.items()}
    return key


class Renewed(namedtuple("Renewed", Tail._fields + ("w",)), Tail):
    """A row with the factor w in hundredths. In the mode ahead m_0 is that of the joined form. Up to all signers may be honest."""
    __slots__ = ()
    key = property(lambda r: wide_key(r.t, r.n, r.h, r.w))
    scale = property(lambda r: 2520)
    honest = property(lambda r: range(r.signers - r.t + 1, r.signers + 1))
    honest_rests = property(lambda r: r.n * comb(r.n - 1, r.signers - 1))
    derived = property(lambda r: Row.derived.fget(r) if r.mode == "ahead" else Tail.derived.fget(r))
    name = property(lambda r: "%d of %d, %d sign, h = %d, w = %g, %s" % (r.t, r.n, r.signers, r.h, r.w / 100, r.mode))


def pi(key, read, rho=None):
    """The share of the budget that a generation takes if this many places are read; with rho, at the integer variances less four squared steps."""
    each = lambda z: key.alpha[z] if rho is None else Fraction(key.steps(z, rho) - 4, 4 ** GRID) / Fraction(str(rho)) ** 2
    return sum(comb(key.m, z) * key.omega[z] / each(z) * Fraction(comb(key.m, z), comb(key.n - read, z)) for z in key.alpha)


plain_parts, plain_weights = tail.parts, joined.gamma_weights


def parts(r):
    """The dither counts as one more copy, of variance 8 on the grid and weight 1 / D."""
    shape, unit, var, weights = plain_parts(r)
    more = isinstance(r, Renewed) / r.scale ** 2
    return shape, unit, var + DITHER * more, weights + more


def gamma_weights(r, more=1.0):
    extra = 256 * DITHER * isinstance(r, Renewed) / r.scale ** 2
    return [(a, w + extra / float(v)) for (a, w), v in zip(plain_weights(r, more), r.variances)]


tail.parts, joined.gamma_weights = parts, gamma_weights
calls = lambda r: sum(x[1] for x in r.key.terms(r.signers)[1]) + 1
lift = lambda r: max(0.0, log2(2 * 1.009 * exp(2 * 3840 * calls(r) * 2.001 * exp(-2 * math.pi ** 2 * 5000 / 5001)) / FACTOR))  # bits over the factor 2.1 where a rest reads many copies


# ---- the search
def least(lo, hi, holds):
    while hi - lo > 1:
        lo, hi = (lo, (lo + hi) // 2) if holds((lo + hi) // 2) else ((lo + hi) // 2, hi)
    return hi


def slacked(r):
    m0, s, _ = r.derived
    return r._replace(slack=10 ** 6 * least(100, 4290, lambda x: slack_fails(r.big_b, s / 2 ** 64, m0, r.wide, x * 1e6 * UNIT) <= -165.15))


def levelled(r, goal=GOAL):
    b, hs = row_budget(r), list(r.honest)
    spread = r.big_b * sqrt(r.signers)
    low = least(int(8000 * spread), int(11500 * spread), lambda x: b.total(x / 1000, 60, hs[:1]) <= goal)
    found = [(x + 12 * n, x, n) for n in range(4, 30) if b.total((low + 60) / 1000, n, hs) <= goal for x in [least(low - 1, low + 60, lambda y: b.total(y / 1000, n, hs) <= goal)]][:3]
    return r._replace(level=min(found)[1], chain=min(found)[2])


def padded(r):
    holds = lambda d: (lambda x: x[0] <= -40.5 and x[1] < -195)(row_ripple(r, d0=d))
    return r._replace(d0=0 if holds(0) else least(0, 400, holds))


def keyed(r, count=60000):
    """Ahead: the least B at which the union bound on a failed key is 1.5%, or 0.5% where more sign. Spared: the least m_0 and B that meet the tail."""
    for _ in range(4):
        if r.mode == "ahead":
            fails, m0 = key_fails(r, count), r.derived[0]
            r = r._replace(b5=least(r.b5 * 8 // 10, r.b5 * 13 // 10, lambda b: fails(r._replace(b5=b).big_b)[0] <= (0.005 if r.signers > r.t else 0.015)))
            r = r._replace(m1=widening(r))
        else:
            m0 = r.m0
            r = r._replace(m0=least(m0 - 6, m0 + 6, lambda x: cut(r._replace(m0=x)) <= -asked(r) - lift(r) - 0.3))
            r = r._replace(b5=least(r.b5 * 95 // 100, r.b5 * 106 // 100, lambda b: fail(r._replace(b5=b)) <= -asked(r) - lift(r) - 0.05))
        if r.derived[0] == m0:
            break
    return r


widening = lambda r: round(r.b5 * {13: 0.0247, 17: 0.0211, 21: 0.0186, 25: 0.0166}[r.signers])
mean_gamma = lambda r: sum(a * w for a, w in gamma_weights(r))


def finished(r):
    k = min({max(2, int(mean_block(r.level))), int(mean_block(r.level)) + 1}, key=lambda x: both(price(r, k=x)))
    rate = hints(r.fmt, RULE, r.dev2, r.dev0) * boxes(r.fmt, r.dev1)[0]
    return r._replace(k=k, blocks=full(r, k) // k, bar=int(1024 * rate - 3 * sqrt(1024 * rate * (1 - rate))) // 2 * 2)


def settle(r):
    r = r._replace(m1=widening(r))
    for _ in range(3):
        was, r = r.d0, padded(keyed(r, 20000))
        if r.d0 == was:
            break
    return finished(levelled(slacked(padded(keyed(r)))))


@functools.cache
def levels(t, n, s, mode):
    """Level and chain over a grid of B. They read the size of the set and B, and not the key."""
    base = Renewed(0, F87, t, n, s, 110000, 27000, 55000, 0, 0, 0, 128, 0, 0, 0, 8, 0, 0, 4, LESS, 0, mode, 100)
    grid = np.geomspace(0.025, 0.135, 9)
    rows = [levelled(slacked((lambda y: y._replace(m1=widening(y), m0=ceil(0.006 * y.b5)))(base._replace(b5=round(1e5 * x))))) for x in grid]
    return grid, [y.level for y in rows], [y.chain for y in rows]


# B^2 over the mean of Gamma, as the check on kappa and the check on Gamma ask it, read off settled rows; D_0 where it binds
RATIO = {("ahead", 13): (94.0, 93.0), ("ahead", 17): (95.8, 95.0), ("ahead", 21): (94.0, 93.0), ("ahead", 25): (88.2, 87.0),
         ("spared", 13): (140.0, 134.5), ("spared", 17): (141.5, 139.0), ("spared", 21): (139.0, 136.0), ("spared", 25): (132.0, 129.0)}


def search(no, keep=3):
    t, n, s, h, w, mode = CLASSES[no]
    base = Renewed(no, F87, t, n, s, 110000, 27000, 55000, 0, 0, 0, 128, 0, 0, 0, 8, 0, 0, h, LESS, 0, mode, w)
    (c1, c2), need, (grid, level, chain), found = RATIO[mode, s], 0.0162 / sqrt(s - t + 1), levels(t, n, s, mode), []
    for d1 in range(92500, 132501, 2500):
        for d2 in range(22500, 32001, 500):
            for d0 in range(45000, 70001, 5000):
                r = base._replace(dev1=d1, dev2=d2, dev0=d0)
                v, g, om = r.variances, mean_gamma(r), float(r.omega2)
                if v[1] <= v[2] <= v[0] <= 38 * v[1] and v[0] < 38800 ** 2 and om < 0.096:
                    first = c1 * g / (1 - om)
                    big = sqrt(first if om * first >= 1.04 * need ** 2 else max(first, c2 * g + need ** 2))
                    big *= sqrt(1 + STEP * widening(r._replace(b5=round(1e5 * big))))
                    if big <= grid[-1]:
                        y = r._replace(b5=round(1e5 * big), level=round(float(np.interp(big, grid, level))), chain=round(float(np.interp(big, grid, chain))))
                        found.append((both(price(y)), y._replace(m0=ceil(0.00595 * y.b5) * (mode != "ahead"))))
    done = [settle(y) for _, y in sorted(found, key=lambda x: x[0])[:keep]]
    return min(done, key=lambda y: both(price(y, k=y.k)))


CLASSES = {}
for _no, _row in zip(range(401, 500), [(17, 25, 17, h, w, "ahead") for h in (4, 5) for w in (100, 125, 150, 200, 300, 400)] + [(17, 25, 25, 4, w, "ahead") for w in (100, 200, 300, 400, 600, 800)]
                     + [(17, 25, 21, 4, w, "ahead") for w in (200, 300, 400)] + [(17, 25, 17, h, w, "spared") for h in (4, 5) for w in (100, 150, 200, 300)]
                     + [(17, 25, 25, 4, w, "spared") for w in (200, 400)] + [(13, 19, 13, 3, w, "ahead") for w in (100, 200, 300, 400)] + [(17, 25, 17, 5, 600, "ahead"), (13, 19, 13, 3, 200, "spared")]
                     + [(17, n, 17, 5, w, "spared") for n in (26, 28) for w in (100, 200)] + [(17, 25, 17, 5, 800, "ahead")]):
    CLASSES[_no] = _row
load = lambda: {int(k): Renewed(int(k), F87, *v[:17], LESS, *v[17:]) for k, v in json.load(open(STORE)).items()} if os.path.exists(STORE) else {}

if __name__ == "__main__":
    for word in sys.argv[1:]:
        r = search(int(word))
        x = price(r, k=r.k)
        print(json.dumps({word: list(r[2:19]) + list(r[20:])}), "#", r.name, "%.0f; %.0f (%.1f), %.1f attempts, ratio %.1f" % (x["sent"], x["got"], x["rounds"], x["attempts"], r.big_b ** 2 * (1 - float(r.omega2)) / (1 + r.wide) / mean_gamma(r)), flush=True)
