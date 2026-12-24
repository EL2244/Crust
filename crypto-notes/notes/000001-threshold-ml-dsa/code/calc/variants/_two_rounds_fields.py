"""A small world over a field with e = 2 for two_rounds_inputs.py (proofs/moulin-two-rounds.md, P5, the dealing with helpers and value 0).

An element is a pair of linear forms. The rank of the view decides how many sums on the honest lanes, or on the statistic values, show.
"""
from _inputs_kit import PRIME, H, Lin, Party, Refused, np, step

NON = next(a for a in range(2, 99) if pow(a, (PRIME - 1) // 2, PRIME) != 1)      # Z^2 = NON
LANES, COMBOS = 4, 2
point = lambda j: (j, j * j % PRIME) if j else (0, 0)
mul = lambda g, x: np.array([g[0] * x[0] + NON * g[1] % PRIME * x[1], g[0] * x[1] + g[1] * x[0]], object) % PRIME
sub = lambda a, b: ((a[0] - b[0]) % PRIME, (a[1] - b[1]) % PRIME)
inv = lambda a: tuple(x * pow(a[0] ** 2 - NON * a[1] ** 2, -1, PRIME) % PRIME for x in (a[0], -a[1]))
base = lambda x: np.array([x, Lin(0)], object)


def weight(j, among, where):
    out = (1, 0)
    for l in among:
        out = tuple(mul(out, mul(sub(point(where), point(l)), inv(sub(point(j), point(l)))))) if l != j else out
    return out


def value(pts, where): return sum(mul(weight(j, pts, where), x) for j, x in pts.items())
def fits(pts, degree): xs = list(pts); return all((value({j: pts[j] for j in xs[:degree + 1]}, l) == pts[l]).all() for l in xs[degree + 1:])


class Small(Party):
    def __init__(s, net, j, corrupt, who, S, f, slots, pair):
        super().__init__(net, j, corrupt)
        s.j, s.who, s.S, s.f, s.slots, s.pair, s.seed, s.builds, s.got, s.place = j, who, S, f, slots, pair, s.fresh(), net.builds, {}, 0

    def element(s):
        s.place += 1
        return s.net.stream(s.seed, 2, "draw", s.place)

    def level(s, c, masked=True):
        """The points of c + Z(X) r(X), where Z vanishes at the slots and r has degree f - 1."""
        r, out = [s.element() * masked for _ in range(s.f)], {}
        for l in s.who:
            z, y = (1, 0), base(Lin(0))
            for x in s.slots:
                z = tuple(mul(z, sub(point(l), point(x))))
            for co in reversed(r):
                y = mul(point(l), y) + co
            out[l] = c + mul(z, y)
        return out

    def mask(s, g, l, k, label, rule): return s.net.stream(s.pair[g + l - s.j], 2, label, (g, l) if s.builds(rule) else tuple(sorted((g, l))), k)

    @step("label")
    def deal(s, label):
        """The lanes of P5 or H1, and in H1 the blinds."""
        if s.j not in s.S:
            raise Refused("held")
        lanes = s.net.stream(s.seed, LANES, "lanes") if s.corrupt else s.net.secret(LANES)
        polys = [s.level(base(x)) for x in lanes]
        for _ in range(COMBOS if label == "H1" else 0):
            c = s.element() * (s.builds("blinds from all signers") or s.j == s.S[0])
            c = (c if s.builds("blinds are elements") else base(c[0])) * s.builds("blinds are uniform at the slots")
            polys.append(s.level(c, s.builds("blinds have the degree of a lane") and (s.builds("blinds from all signers") or s.j == s.S[0])))
        s.got[s.j] = [x[s.j] for x in polys]
        return dict(points={l: [x[l] + s.mask(s.j, l, k, label, "direction in " + label) for k, x in enumerate(polys)] for l in s.who if l != s.j})

    @step("label", "points")
    def take(s, label, points):
        if set(points) != set(s.S) - {s.j}:
            raise Refused("held")
        s.got |= {g: [y - s.mask(g, s.j, k, label, "direction in " + label) for k, y in enumerate(x)] for g, x in points.items()}
        return dict(done=True)

    @step("coin", "mask")
    def combine(s, coin, mask):
        """The lists of the test on slots. mask is the party's point of a polynomial of masks, from the ideal deal."""
        g = np.random.default_rng(list(coin[:8]))
        co = lambda: tuple(int(x) for x in g.integers(1, PRIME, 2))
        out = [sum(x[LANES + c] + sum(mul(co(), y) for y in x[:LANES]) for _, x in sorted(s.got.items())) for c in range(COMBOS)]
        return dict(entry=[y if s.builds("lanes alone") else y + mul(co(), mask) for y in out])

    @step("entries")
    def tested(s, entries):
        lists = [{l: x[c] for l, x in entries.items()} for c in range(COMBOS)]
        s.need(test_of_lanes=all(fits(x, s.f + len(s.slots) - 1) and all((value(x, z) == value(x, 0)).all() for z in s.slots) for x in lists))
        return dict(done=True)

    @step("o", "keys", "w")
    def body(s, o, keys, w):
        """The values of L v and L Delta v under pads. o and keys are the party's points from the batch and from P5, and one element holds two values."""
        v = o[0] + sum(mul((a, b * pow(NON, -1, PRIME) % PRIME), x) for (a, b), x in zip(w, o[1:]))
        v = mul(weight(s.j, s.who, 0), v)
        pad = sum((1 if l > s.j else -1) * s.net.stream(s.pair[l], 1 + len(keys), "body") for l in s.who if l != s.j)
        return dict(x=np.array([v[0]] + [mul(k, v)[0] for k in keys], object) + pad)


    @step("mask", "rho", "c")
    def link(s, mask, rho, c):
        """The party's point of one sum of the link. One element holds two masks, and c picks among them."""
        return dict(entry=mask + sum(mul((a, b * pow(NON, -1, PRIME) % PRIME), x) for (a, b), x in zip(c, rho)))


def world(W, m, S, f, slots, bad):
    who = tuple(range(1, m + 1))
    pair = {(i, j): W.rng.bytes(32) for i in who for j in who if i < j}
    W.tell(*[k for (i, j), k in pair.items() if i in bad or j in bad])
    return {j: Small(W, j, j in bad, who, S, f, slots, {l: pair[min(j, l), max(j, l)] for l in who if l != j}) for j in who}


def dealt(W, p, label):
    S = p[1].S
    got = {g: W.show(p[g].deal(label=label)) for g in S}
    return all(x.take(label=label, points={g: got[g]["points"][j] for g in S if g != j}) for j, x in p.items())


def shared(W, name, degree, who, const):
    co = [const] + [W.stream(b"ideal", 2, name, k) for k in range(degree)]
    return {j: sum(mul(power(point(j), k), c) for k, c in enumerate(co)) for j in who}


def power(a, k): return (1, 0) if k == 0 else tuple(mul(a, power(a, k - 1)))


def both(W, seed, label):
    """Two honest dealers and one corrupt receiver. All lanes of both show."""
    p = world(W, 3 + seed, (1, 2), 1, (0,), (3,)) if label == "P5" else world(W, 5 + seed, (1, 2), 1, (0, 9), (3,))
    return dealt(W, p, label) and W.fixes() == 2 * LANES


def slots(W, seed, bad, want=None):
    """The test on slots among five or six at f = 1. Gives True if it shows this many sums on the lanes of the honest signer, or, with no count, if it passes and shows none."""
    p = world(W, 5 + seed, (1, 2), 1, (0, 9), bad)
    rho, coin = shared(W, "rho", 2, p, W.stream(b"ideal", 2, "value")), W.rng.bytes(32)
    [W.show(rho[j]) for j in bad]
    got = dealt(W, p, "H1") and {j: W.show(x.combine(coin=coin, mask=rho[j]))["entry"] for j, x in p.items()}
    done = [x.tested(entries=got) for j, x in p.items() if j not in bad]
    return all(done) and W.fixes() == (want or 0)


def stalls(W, seed): return not slots(W, seed, ()) and {r for _, _, r in W.refused} == {"test of lanes"}


def spare(W, seed, want=1):
    """A corrupt speaker deals the lanes 1 and Z, and reads the second direction of the sum for v."""
    p = world(W, 3 + seed, (1, 2), 1, (0,), (2,))
    u, r = W.secret(6), W.stream(b"ideal", 2, "r")
    first = r if W.builds("spare directions of value 0") else base(r[0])
    o = [shared(W, k, 1, p, c) for k, c in enumerate([first] + list(u.reshape(3, 2)))]
    w = [tuple(int(y) for y in x) for x in W.rng.choice([1, PRIME - 1, 2], (3, 2))]
    W.show([x[2] for x in o])
    for j, x in p.items():
        W.show(x.body(o=[y[j] for y in o], keys=[(1, 0), (0, 1)], w=w))
    return W.fixes() == want


def linked(W, seed, want=12):
    """Forty lists of the link on twelve masks."""
    p = world(W, 3 + seed, (1, 2), 1, (0,), (2,))
    rho = [shared(W, ("rho", k), 1, p, x) for k, x in enumerate(W.secret(12).reshape(6, 2))]
    W.show([x[2] for x in rho])
    for t in range(40):
        y = W.stream(b"ideal", 2, "y", t)
        mask, c = shared(W, ("mask", t), 1, p, y if W.builds("spare directions of the masks of P3") else base(y[0])), [tuple(map(int, x)) for x in W.rng.integers(0, 2, (6, 2))]
        W.show(mask[2]), [W.show(x.link(mask=mask[j], rho=[z[j] for z in rho], c=c)) for j, x in p.items()]
    return W.fixes() == want


on = lambda f, *a: [lambda W, s=s: f(W, s, *a) for s in range(2)]
TABLE = (("direction in P5", "e = 2, the stream of P5 names dealer, then receiver: all lanes of two honest speakers", on(both, "P5")),
         ("direction in H1", "e = 2, so does the stream of H1: the same", on(both, "H1")),
         ("blinds are elements", "e = 2, a blind is a whole element: one sum on honest lanes for each combination", on(slots, (2,), COMBOS)),
         ("blinds are uniform at the slots", "e = 2, it is uniform at the slots: all honest lanes", on(slots, (2,), LANES)),
         ("blinds have the degree of a lane", "e = 2, it has the degree of a lane: the same", on(slots, (2,), LANES)),
         ("blinds from all signers", "e = 2, all signers deal blinds: the same", on(slots, (1,), LANES)),
         ("lanes alone", "e = 2, the test on slots reads lanes alone: an honest batch drops", on(stalls)),
         ("spare directions of value 0", "e = 2, the spare direction of value 0: a sum on the statistic values with no mask", on(spare)),
         ("spare directions of the masks of P3", "e = 2, the spare direction of a mask of P3: all 12 masks of the switch", on(linked)))
IDLE = ()
HONEST = [lambda W: slots(W, 0, ()), lambda W: slots(W, 1, (2,)), lambda W: slots(W, 0, (1,)), lambda W: spare(W, 0, 0), lambda W: linked(W, 0, 0), lambda W: dealt(W, world(W, 3, (1, 2), 1, (0,), (3,)), "P5") and W.fixes() == 0]
