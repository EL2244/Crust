"""The steps of proofs/glaze-lasting-setup-modules.md at full size. Tosses are drawn under fixed names and not always in their turn (toss 2 before the projections, the places with the factors), each matrix is formed at its proof and not at step 1, tags, echoes and covers are left out but for their bytes,
and pads, points and draws come from a fast generator under a hash of their names. A step reads the party's own values and the replies that it is given."""
import time
from collections import Counter
from contextlib import contextmanager
from functools import reduce
from math import ceil, log2

from _lasting_modules import Form, cap
from _lasting_modules_full import *

F = Form()
N, T, K, R1, TAU, BASE = F.parties, F.signers, F.key, F.aux + 1, F.digits, F.base
STEP1, STEP2 = 2**F.step, Q // PRIME
FIRST, SECOND = map(np.array, zip(*[(a, b) for a in range(K) for b in range(a, K)]))
B = forward(uniform(R1 * R1 * DEG, "the form").reshape(R1, R1, DEG, 3))
ZBITS = [ceil(log2(b) / 2) + 1 for b in F.bound]
holder = lambda j, h: min(j, h) if abs(h - j) % 2 else max(j, h)
join = lambda *x: np.concatenate([y.reshape(-1, y.shape[-1]) for y in x])
weight = lambda pts, x: [int(np.prod(np.array([(x - b) * pow(a - b, -1, Q) % Q for b in pts if b != a], object)) % Q) for a in pts]
LAM, BATCH = weight(range(1, N + 1), 0), -(-(F.n + F.tri) // (N - T + 1))
ROOM, WORK = Counter(), {}


@contextmanager
def meter(part, times=1 / N):
    """Counts and seconds of a part, for one party: a loop over all parties counts 1 / N, and a public value that each party forms counts whole."""
    now = lambda: np.array([C.count_of(k) for k in range(4)] + [HASHED[0], time.process_time()])
    start = now()
    yield
    WORK[part] = WORK.get(part, 0) + (now() - start) * times


def within(name, value, bound):
    ROOM[name] = max(ROOM[name], value / bound)
    return value <= bound


class Lists:
    """Samples on secrets, with the list of the secrets, the list of the phases and their two masks."""

    def __init__(s, kind, secrets, maps, noise, c, *name):
        s.kind, s.secrets, s.maps, s.c = kind, secrets, maps, c
        s.y = [chain(F.y[kind + e], 256, name, "y", e) for e in (0, 1)]
        s.send(add(maps, of(chain(noise, maps.size // 3, name, "noise").reshape(*maps.shape[:-1], 2))))

    def send(s, sample):
        s.sent = cut(sample, s.c)
        s.own = read(s.sent, s.c, 1)
        s.phase = centre(sub(s.own, s.maps))

    def project(s, pi, parts=3):
        s.z = [wadd(s.y[0], pi.on(s.secrets, 2)), wadd(s.y[1], pi.on(s.phase, parts))]
        return all([within("own length, list %d" % (s.kind + e + 1), square(z), F.bound[s.kind + e]) for e, z in enumerate(s.z)])

    def claim(s, toss): return (dot(toss.chi[0], of(s.y[0])) + dot(toss.g[0][:len(s.secrets)], of(s.secrets)) + dot(toss.chi[1], of(s.y[1])) - dot(toss.g[1][:s.maps.size // 3], join(s.maps))) % Q


def target(toss, z, samples): return (dot(toss.chi[0], of(z[0])) + dot(toss.chi[1], of(z[1])) - dot(toss.g[1][:samples.size // 3], join(samples))) % Q


def left(x): return backward(matvec(B, 1, x))


def right(y, first, step):
    out = backward(matvec(B, 0, y))
    out[:, 0] = sub(out[:, 0], times(step, first))
    return out


class Member:
    def __init__(s, i, run):
        s.i, s.name, s.sent = i, (run, i), Counter()
        s.grow, s.hold = [j for j in range(N) if j != i and holder(i, j) == i], [j for j in range(N) if j != i and holder(i, j) == j]      # partners that grow, and that hold
        s.s, u, v = (small(n, s.name, x).reshape(K, -1, DEG) for n, x in ((F.n, "s"), (F.n * F.aux, "u"), (F.n * F.aux, "v")))
        s.X, s.Y = forward(of64(np.concatenate([s.s, u], 1))), forward(of64(np.concatenate([s.s, v], 1)))
        s.main = Lists(0, widen(np.concatenate([x.reshape(-1) for x in (s.s, u, v)])), np.concatenate([left(s.X), right(s.Y, of64(s.s[:, 0]), STEP1)]), F.noise, F.cut, s.name, 1)
        s.pair, s.px = {}, {}
        for j in s.grow:
            x = join(chain(F.value, DEG, s.name, "a", j), widen(small(F.aux * DEG, s.name, "u", j)))
            s.px[j] = forward(of(x).reshape(1, R1, DEG, 3))
            s.pair[j] = Lists(2, x, left(s.px[j]), F.pair_noise, F.pair_cut, s.name, 3, j)
        s.D, v = chain(F.value, TAU, s.name, "D"), small(TAU * F.aux * DEG, s.name, "w")
        y = of64(np.concatenate([np.zeros((TAU, 1, DEG), np.int64), v.reshape(TAU, -1, DEG)], 1))
        y[:, 0, 0] = of(s.D)
        s.py = forward(y)
        s.keys = Lists(4, join(s.D, widen(v)), right(s.py, tight(y[:, 0]), STEP2), F.pair_noise, F.pair_cut, s.name, 5)
        s.Y1, s.Yt = ints(uniform(2, s.name, "Y"))
        s.count("square", s.main.sent, 132 - F.cut)
        for x in (*s.pair.values(), s.keys):
            s.count("pairs", x.sent, 132 - F.pair_cut)
        s.sent["proofs"] += 64 + 2 * 64 + 6 * 128 + 4 * (64 + 32 * (N - 1)) + 32 * (N - 1)
        s.sent["pairs"] += 3 * 32 * (N - 1)

    def count(s, part, x, bits, signed=False):
        """The bytes of a field. Each entry must fit its bits."""
        f = real(x)
        assert f.min() >= (-2.0 ** (bits - 1) if signed else 0) and f.max() < 2.0 ** (bits - signed)
        s.sent[part] += len(f.flat) * bits / 8

    def lists(s): return [s.main, *s.pair.values(), s.keys]

    def project(s, pi):
        ok = all([x.project(pi) for x in s.lists()])
        for x in s.lists():
            for e in (0, 1):
                s.count("proofs", x.z[e], ZBITS[x.kind + e], True)
        return ok

    def claims(s, toss):
        s.listed = [x.claim(toss) for x in s.lists()] + [(dot(toss.omega, of64(s.s).reshape(-1, 3)) + s.Y1) % Q]
        s.sent["proofs"] += 16.5 * len(s.listed)
        return s.listed

    def first(s): return join(*[of(x.secrets) for x in s.lists()], *[of(y) for x in s.lists() for y in x.y], fe([s.Y1]))
    def second(s): return join(of64(s.s), fe([s.Y1, s.Yt]))

    def product(s, L_, R_):
        own = forward(s.main.own)
        x = pairs(sub(L_, own[:K]), s.Y, s.X, sub(R_, own[K:]), FIRST, SECOND)
        x = backward(axpy(x, STEP1, mul(s.X[FIRST, 0], s.Y[SECOND, 0]))).reshape(-1, 3)
        s.mine = np.flatnonzero((s.i - np.arange(F.tri)) % N < T)
        s.w = chain(F.lift, len(s.mine), s.name, "lift")
        x[s.mine] = add(x[s.mine], axpy(of(chain(F.cover[0], len(s.mine), s.name, "g")), STEP1, of(s.w)))
        for j in range(N):
            if j != s.i:
                stream(x, 1 if j > s.i else -1, "pad", s.name[0], min(s.i, j), max(s.i, j))
        out = cut(x, F.open_cut)
        s.count("square", out, 132 - F.open_cut)
        return out

    def hand(s, j, sample):
        """The grower's message for the holder j, on the sample as read."""
        key = ints(uniform(TAU * BASE, s.name, "K", j)) % PRIME
        x = backward(pairs(forward(sample), s.py, None, None, [0] * TAU, range(TAU)))[:, :BASE].reshape(-1, 3)
        out = cut(add(add(x, fe(key * STEP2)), of(chain(F.cover[1], TAU * BASE, s.name, "g'", j))), F.hand_cut)
        s.count("pairs", out, 132 - F.hand_cut)
        return key.reshape(TAU, BASE), out

    def take(s, j, samples, handed):
        x = backward(pairs(None, None, s.px[j], forward(samples), [0] * TAU, range(TAU)))[:, :BASE].reshape(-1, 3)
        v = ints(add(add(x, read(handed, F.hand_cut, 1)), of(chain(F.cover[2], TAU * BASE, s.name, "dither", j)))).reshape(TAU, BASE)
        bits = small(BASE, s.name, "b", j) & 1
        s.sent["pairs"] += BASE * 23 / 8
        return v, (2 * v + STEP2) // (2 * STEP2) % PRIME, bits, (bits - wide(s.pair[j].secrets[:BASE])) % PRIME

    def draw(s, higher=0):
        """The values of the drawn polynomials at all points. A cheater adds a term of degree T."""
        after = [(s.i + a) % N for a in range(1, T)]
        known, out = [uniform(BATCH, s.name, "constant")] + [uniform(BATCH, "point", s.name, j) for j in after], []
        for j in range(N):
            x = known[1 + after.index(j)] if j in after else reduce(lambda o, y: axpy(o, *y), zip(weight([0] + [h + 1 for h in after], j + 1), known), zeros(BATCH))
            out.append(add(x, fe([higher * (j + 1) ** T] * BATCH)))
            s.sent["shares"] += 16.5 * len(x) * (j != s.i and j not in after)
        return out

    def move(s, r):
        part = join(of64(s.s), zeros(F.tri))
        part[F.n + s.mine] = sub(zeros(len(s.w)), of(s.w))
        x = axpy(part, -LAM[s.i], r)
        for j in range(N):
            if j != s.i:
                stream(x, 1 if j > s.i else -1, "second pad", s.name[0], min(s.i, j), max(s.i, j))
        s.sent["shares"] += 16.5 * len(x)
        return x


def gather(drawn, j):
    """The residues of party j: the values of dealer i under the powers of its point."""
    out = np.stack([reduce(lambda o, i: axpy(o, (i + 1) ** e, drawn[i][j]), range(N), zeros(BATCH)) for e in range(N - T + 1)], 1)
    return tight(out.reshape(-1, 3)[:F.n + F.tri])


class Toss:
    """Tosses 1 and 2, with the weights that the claims put on values."""

    def __init__(t, *name):
        t.name, t.pi, t.omega = name, Signs(F.sizes[1], name, "Pi"), uniform(F.n, name, "omega1")

    def blocks(t):
        s, a = F.sizes, F.aux * DEG
        one = t.pi.gram(0, s[0])
        grams = [one, one + t.pi.gram(s[0], s[1])] + [t.pi.gram(x, y) for x, y in ((0, DEG), (DEG, s[2]), (0, s[3]), (0, TAU), (TAU, s[4]), (0, s[5]))]
        return all([within("G1, block of %d" % n, np.linalg.eigvalsh(g.astype(float))[-1], cap(n)) for g, n in zip(grams, (s[0], s[1], DEG, a, s[3], TAU, TAU * a, s[5]))])

    def second(t):
        t.chi = [uniform(256, t.name, "chi", e) for e in (0, 1)]
        t.g = g = [t.pi.back(t.chi[e], F.sizes[e]) for e in (0, 1)]
        turn = lambda x, turned: flip(backward(matvec(B, turned, forward(flip(x)))))
        on = lambda first, count: g[1][first * R1 * DEG:(first + count) * R1 * DEG].reshape(count, R1, DEG, 3)
        a, b, h, d = turn(on(0, K), 0), turn(on(K, K), 1), turn(on(0, 1), 0), turn(on(0, TAU), 1)
        piece = sub(add(a[:, 0], b[:, 0]), times(STEP1, tight(on(K, K)[:, 0])))
        digit = sub(d[:, 0, 0], times(STEP2, tight(on(0, TAU)[:, 0, 0])))
        t.w = [sub(g[0], join(piece, a[:, 1:], b[:, 1:])), sub(g[0][:F.sizes[2]], join(h)), sub(g[0][:F.sizes[4]], join(digit, d[:, 1:]))]

    def weights(t, beta):
        """On the first matrix of a party with len(beta) - 3 partners that grow."""
        kinds = [0] + [1] * (len(beta) - 3) + [2]
        on = [times(c, t.w[k]) for c, k in zip(beta, kinds)]
        on[0][:F.n] = axpy(tight(on[0][:F.n]), beta[-1], t.omega)
        return join(*on, *[times(c, t.chi[e]) for c in beta[:-1] for e in (0, 1)], fe([beta[-1]]))


def test_sums(m, z, total, listed, toss):
    """G2 and G3 on the sums, at the party m. It gives the test that fails."""
    rest = [wsub(z[e], m.main.z[e]) for e in (0, 1)]
    if not all([within("G2, sum of list %d" % (e + 1), square(rest[e]), (N - 1) * F.bound[e]) for e in (0, 1)]):
        return "G2"
    return None if (sum(listed) - listed[m.i] - target(toss, rest, sub(total, m.main.own))) % Q == 0 else "G3"


def test_handed(x, z, value, toss):
    if any(square(z[e]) > F.bound[x.kind + e] for e in (0, 1)):
        return "G2"
    return None if target(toss, z, read(x.sent, x.c, 1)) == value else "G3"


def prove(m, code, values, w, claimed, name, lie=None):
    """Commit, answer and open, with the tests of one checker. It gives the test that fails."""
    with meter("prove"):
        x = Matrix(code, values, digest(64, name, m.i), digest(32, m.name, name))
        gamma, places = ints(uniform(len(x.f), name, "factors")), pick(8 * code.k, code.t, name, "places")
        answer = x.answer(gamma, w)
        answer = lie(x, answer) if lie else answer
        opening = x.open(places)
    m.sent["proofs"] += 16.5 * (len(answer[0]) + len(answer[1])) + code.t * (16.5 * len(x.v) + 32) + 64 * len(opening[2])
    with meter("check", (T - 1) / N):
        return places_fit(code, x.name, x.root, gamma, w, answer, places, opening) if sum_fits(code, answer, claimed) else "sum"
