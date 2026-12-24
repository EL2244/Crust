"""The dealt check on the integer programs of section 3.6 of proofs/pingo-wider-check.md, at true sizes, as messages between the parties of _wider_parties.py.

Run: python3 dealt_programs_toy.py   (about six minutes on two cores)

Part 1 runs the programs of one signer on many draws and tests all equations modulo p under the weights of a hash. Part 2 signs for a stock verifier among five
holders and among 25. Part 3 plays false proofs of a cheater beside a second one among five holders, each under all rules and with one rule dropped. Part 4 reads kappa off known row masks,
and part 5 runs the loop of Rows alone, on a random matrix in place of a hash.
Real: the programs, deals, trees, rows, folding, link and both locks. Ideal: keys are dealt, with integer pieces, and the engine for coins is one step. Only the prover
refuses a void rotation. In part 3 the coin is set inside the window, so that each attempt can be called, and one play gets a shift that a toss gives once in 2^16.
The relation lets a prover pick its radius up to the end of its shell. So a play counts only if the locks open on a score outside the range that Lemma W4 allows for its leaf,
whose ends are the extreme scores of proofs/pingo.md.
"""
import random
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate, combinations
from multiprocessing import Pool

import _pingo_small
import _wider_parties
from _dealt_present import *
from _dealt_present import B0, BK, CENTRE, P, ROWS
from _pingo_small import D, H, Refused, ints, num
from _pingo import PS, STEP, WINDOW, rime
from wider_check_inputs import ALL, FORMS, TEXT, World, agree, born, start

_steer, _mldsa, sampler = rime("_steer"), rime("_mldsa"), rime("sampler")
_steer.FILTER[65], Q = 1001, _mldsa.Q
FORMS["all"] = ((25, 25, 12, 25, "teams", "dealt"), tuple((i,) for i in ALL(25)))
_wider_parties.ROWS.add(FORMS["all"][0])
_wider_parties.combinations = lambda xs, k: combinations(xs if k < 12 else (), k)  # dealt masks read no list of all sets of twelve


class Exact:
    """One attempt on the integer programs. drop names relations that verifiers leave out."""
    bits, nk, early, short, later, rows, tests, b0, bk, width, depth, centre, q = 13, 128, EARLY, SHORT, ENTRIES - ROWS, ROWS, TESTS, B0, BK, 1280, 9, CENTRE, Q

    def __init__(s, T, hidden, first, second, b, level, chain, cell, seed):
        s.T, s.hidden, s.second, s.chain, s.cells, s.rng, s.drop, s.lucky, s.luck = T, hidden, second, chain, 2**cell, random.Random(seed), set(), False, {}
        s.var, s.consts = (Fraction(first**2 // T), Fraction(second**2 // T + (-4**(23 - cell) // 12))), row(b)
        s.window, s.step = (ceil(level / STEP), ceil((level + WINDOW) / STEP)), (Q - 1) >> cell
        s.tables = [(list(accumulate(sampler.weights(v.numerator, 1))), sampler.ladder(v.numerator, 1)) for v in s.var]

    def piece(s, rng, i):
        """Integer values with the variance of a hard key over the number of hidden pieces."""
        while True:
            small = 1.475**2 / s.hidden
            x = np.concatenate([np.rint(rng.normal(0, (7.2**2 / s.hidden - 1 / 12)**0.5, 1280)), rng.choice([-1, 0, 1], 1536, p=[small / 2, 1 - small, small / 2])]).astype(np.int64)
            if s.shape(x):
                return x

    def image(s, pk, y): return (_mldsa.mat_vec(pk["A"], y[:1280], _mldsa.ZETAS) + y[1280:]) % Q

    def public(s, key, rng):
        seed = rng.bytes(32)
        pk = dict(A=_mldsa.expand_a(PS, seed))
        t1, t0 = _mldsa.power2round(s.image(pk, key))
        return dict(pk, t1=t1, pk=_mldsa.pk_encode(seed, t1), key=_steer.Key(PS, pk["A"], t0, s.second, flips=6))

    def shape(s, share):
        x = obj(share).reshape(11, 256)
        key = F.shape(x, 1, s.var, s.consts[0])
        return key and dict(x=x, key=key, kappa=ints(key[0]))

    def coin(s, rng):
        e = int(rng.geometric(1 - 2**(-1 / 256))) - 1
        return s.window[0] + 700 if s.lucky else e if e < 256 * s.chain else 256 * round((sum(s.window) / 2 + 4096 - 128) / 256) + e % 256

    def draw(s, rng):
        hat = F.direction(s.rng)[0]
        return dict(hat=hat, x=ints(F.rounded(hat, s.rng)) + [s.rng.getrandbits(17), s.rng.getrandbits(17)])

    @lru_cache(64)
    def twist(s, *name):
        rot, words = F.expand(random.Random(H("twist", *name))), random.Random(H("twist", *name)).getrandbits(128)
        return dict(rot=rot, shift=obj([s.luck.get(name, words % LIMB), (words >> 64) % LIMB]), name=name)

    @lru_cache(32)
    def whole(s, name): return matrix(s.twist(*name)["rot"])

    def sample(s, var):
        out, bits = [], s.rng.getrandbits
        for (sums, m), count in zip(s.tables, (1280, 1536)):
            for _ in range(count):
                y = bisect_right(sums, bits(104)) * s.rng.choice((1, -1)) << len(m)
                out.append(y + sum(bits(k).bit_count() << e for e, k in enumerate(m)) - sum(k << e for e, k in enumerate(m)) // 2)
        return obj(out).reshape(11, 256)

    def latent(s, st, rot):
        st["rho"] = F.radius(shell((obj(st["x"][257:]) + rot["shift"]) % LIMB), s.rng)[0]
        st["g"] = st["rho"] * F.turn(rot["rot"], st["hat"]) >> 112

    def commit(s, pk, aux, st, rot, rng):
        s.latent(st, rot)
        st["y"] = F.nonce(aux["x"], 1, s.var, aux["key"], st["g"], s.sample, lambda y: s.image(pk, y), s.rng)
        return obj((s.image(pk, st["y"]) // s.step).tolist())

    def mu(s, pk, ctx, msg): return _mldsa.message_hash(pk["pk"], ctx, msg)

    def pick(s, pk, mu, cells, count):
        offset, w1, ct, _ = _steer.steer(pk["key"], mu, (s.step * np.array(ints(cells)) + s.step * count // 2) % Q)
        return ct, (offset, w1)

    def kc(s, aux, ct): return times(F.whole(obj(aux["kappa"])), _mldsa.sample_in_ball(PS, ct))
    def score(s, aux, st, rot, ct, rng): return int(F.score(F.plain(s.kc(aux, ct), st["g"], s.consts[0]), s.rng)[0])

    def entries(s, m, aux, st, rot, ct, n, carry, rng):
        a, u = obj(st["x"][:257]), st.get("u", obj(st["x"][257:]))
        out = None if rot["rot"][2] else entries(a, u, st["rho"], n, s.kc(aux, ct), s.whole(rot["name"]), rot["shift"], carry, s.consts, st.get("lie", {}))
        if out is None:
            raise Refused("base")
        return out

    def claim(s, K, x, kappa, bits, x0, pub, h, R, z):
        c = dict(c=_mldsa.sample_in_ball(PS, pub["ct"]), shift=pub["rot"]["shift"], O=s.whole(pub["rot"]["name"]), o=pub["o"], chi=pub["chi"], consts=s.consts)
        return claim(x, kappa, bits, x0, c, h, R, obj(z), s.drop)

    def respond(s, st, ct, share): return obj((st["y"][:1280] + _mldsa.times(_mldsa.sample_in_ball(PS, ct), share[:1280])).tolist())

    def combine(s, pk, pick, z):
        z = np.array(ints(z))
        s.opened = bool(abs((z + Q // 2) % Q - Q // 2).max() < 2**20)  # under a shut lock the sum is uniform modulo q
        return _steer.combine(PS, pk["A"], pk["t1"], pick[1][1], pick[0], _mldsa.sample_in_ball(PS, pick[0]), (pick[1][0] + z) % Q)

    def verify(s, pk, ctx, msg, sig): return _mldsa.stock_verify(PS, pk["pk"], ctx, msg, sig)


five = lambda seed: Exact(5, 3, 115000, 20500, Fraction(420, 10**4), 0.90, 12, 10, seed)


def holds(x, kappa, twin, pub):
    """True if the claim holds modulo p for these values, under weights of a hash, with true sums."""
    R = D.signs(b"r", ROWS, SHORT)
    X, Y, Z = claim(x % P, kappa % P, twin, D.lift([5]), pub, b"h", R, x[-ROWS:] + R.astype(object) @ (x[:SHORT] - CENTRE))
    return ints(D.dot(X, Y)) == ints(Z)


def draws(count):
    L, rng = Exact(5, 3, 115000, 20500, Fraction(56, 1000), 0.90, 12, 10, 1), np.random.default_rng(1)
    aux, out, worst = L.shape(L.piece(rng, 1)), [], dict(norm=0, gap=0, x1=[2**18, 0], shells=set(), false=0, refused=0)
    for k in range(count):
        rot, st, ct = L.twist("draws", k % 8), L.draw(rng), bytes(rng.bytes(48))
        while True:
            c = _mldsa.sample_in_ball(PS, ct)
            if sum(int(v)**2 for v in times(obj(c), star(c))[1:128]) <= 1001:
                break
            ct = bytes(rng.bytes(48))
        if k % 5 == 0:  # a rank in a chosen shell: its upper corner in odd shells, its lower corner in even ones (the inner corner in shell 12, which is L-shaped)
            l = k // 5 % 16
            r = [FIRST[l] - 1, SECOND[l] - 1] if k % 2 else [FIRST[min(l + 1, 15)] % FIRST[l], SECOND[min(l + 1, 15)] % SECOND[l]]
            st["x"][257:] = ints((obj(r) - rot["shift"]) % LIMB)
        L.latent(st, rot)
        n, mask, twin = L.score(aux, st, rot, ct, rng), rng.integers(2, size=13), rng.integers(2, size=13)
        held = sum(int(v) << l for l, v in enumerate(mask))
        o = (n + 2**12 - held) % 2**13
        late = L.entries(P, aux, st, rot, ct, n, (o + held - n - 2**12) >> 13, rng)
        x = obj(st["x"] + late + rng.integers(-24 * B0, 24 * B0 + 1, ROWS).tolist())
        pub = dict(c=c, shift=rot["shift"], O=L.whole(rot["name"]), o=o, chi=ints(mask ^ twin), consts=L.consts)
        out.append(holds(x, obj(aux["kappa"]), obj(twin), pub))
        worst["false"] += k < 20 and holds(x, obj(aux["kappa"]), obj(twin), dict(pub, o=(o + 1) % 2**13))
        a, short = x[:257], x[:SHORT] - CENTRE
        worst["norm"], worst["x1"] = max(worst["norm"], float(short @ short)**0.5), [min(worst["x1"][0], 8200**2 - a @ a), max(worst["x1"][1], 8200**2 - a @ a)]
        worst["gap"] = max(worst["gap"], abs(2**GAP * n + L.consts[1] + late[0] * late[2]) / L.consts[2])
        worst["shells"].add(shell((x[257:259] + rot["shift"]) % LIMB))
        try:
            L.entries(P, aux, st, rot, ct, n + 4, 0, rng)
        except Refused:
            worst["refused"] += 1
    return [(f"1. {sum(out)} of {count} draws at B = 0.056 pass line 4 and meet all equations, in {len(worst['shells'])} shells; norm of x at most 2^{log2(worst['norm']):.2f} (bound 2^19.1), "
             f"gap at most {worst['gap']:.2f} of its bound, x1 in [{worst['x1'][0]:,}, {worst['x1'][1]:,}]", all(out) and len(worst["shells"]) == 16 and worst["norm"] < 2**19.1),
            (f"   controls: with the sent score one unit off {worst['false']} of 20 hold; a score four units off is refused in line 4 in {worst['refused']} of {count}", worst["false"] == 0 and worst["refused"] == count),
            ("   the matrix in words of 64 bits equals that of the base's program", bool((matrix(rot["rot"], 24) == F.matrix(rot["rot"])).all()))]


def signs(L, form, V, sizes, a, seed):
    net = World(seed, (), L, L.window)
    r = start(net, form, (), sizes, a=a)
    agree(r, V)
    sig = r.sign(V, TEXT)
    return bool(sig) and bool(L.verify(r.K[1].store["pk"], *TEXT, sig)) and not L.verify(r.K[1].store["pk"], b"", b"other", sig)


def honest(_):
    got = [signs(five(seed), "dealt", (1, 2, 3), (3,) * 8, 1 + seed % 2, seed) for seed in range(6)]
    return [(f"2. five holders, three approvers and two helpers, keys of two and of three: the stock verifier accepts {sum(got)} of 6", all(got))]


def large(_):
    got = signs(Exact(25, 13, 120000, 21250, Fraction(430, 10**4), 2.06, 15, 11, 3), "all", ALL(13), (4,) * 10, 2, 3)
    return [(f"   25 holders, 13 approvers and 12 helpers, keys of three, on the row with cells of 11 bits in Table 3 of proofs/glaze-helpers-whole.md: the stock verifier accepts {int(got)} of 1", got)]


class Still:
    """Row masks of zero. A cheater has nothing to hide, and they leave its sums the most room. If mute, it sends zeros in place of the sums."""
    def __init__(s, mute): s.mute = mute
    def integers(s, low, high, n): return np.zeros(n, np.int64)


def short_rows(x, mask, first, b0, rng, rows):
    out = _pingo_small.short_rows(x, mask, first, b0, rng, rows)
    return (*out[:4], [0] * rows) if getattr(rng, "mute", False) else out


_wider_parties.short_rows = short_rows


class Leaf:
    """What the cheater knows of one attempt once it is picked, and the range of scores that Lemma W4 allows for its leaf."""

    def __init__(s, L, st, rot, kc, n):
        s.L, s.st, s.rot, s.kc, s.n, a = L, st, rot, kc, n, obj(st["x"][:257])
        s.rad, s.end, s.psi = st["rho"] + 2**99 >> 100, HIGH[shell((obj(st["x"][257:]) + rot["shift"]) % LIMB)], s.product()
        true = s.psi * min(8200, isqrt(a @ a)) // isqrt(a @ a)  # a direction counts at the length that (R1) allows
        ends = [y for rad in (0, s.end) for y in s.ends(rad, true, ceil(2**GAP * margin(float(L.consts[0] / UNIT)) / float(LAM)))]
        s.low, s.high = min(ends), max(ends)

    def product(s, sign=1, longer=0): return np.append(s.kc, sign * isqrt(s.L.consts[0]**2 - s.kc @ s.kc) + longer) @ (s.L.whole(s.rot["name"]) @ obj(s.st["x"][:257])) + 2**(CUT - 1) >> CUT
    def ends(s, rad, psi, room): return -(room + s.L.consts[1] + rad * psi >> GAP), room - s.L.consts[1] - rad * psi >> GAP  # the scores with a gap of at most room
    def beyond(s, n): return max(s.low - n, n - s.high, 0)
    def far(s, rad, psi=None, **lie): return max(s.ends(rad, s.psi if psi is None else psi, s.L.consts[2]), key=lambda n: (s.beyond(n), abs(n))), dict(lie, radius=rad)
    def free(s, split): return s.high + 40, dict(product=-((s.high + 40 << GAP) + s.L.consts[1]) // s.rad - s.psi, split=split)


def plays(_):
    L = five(7)
    L.lucky, net, inverse = True, World(7, (), L, L.window), pow(LIMB, -1, P)
    zero = lambda y: dict(wrap=[(u + v) * inverse % P for u, v in zip(y.st["x"][257:], y.rot["shift"])], roots=lambda j, x: [1, 0, 0] if j in (1, 2) else None)
    side = lambda y: 1400 if y.psi > 0 else -1400
    table = (("a direction three times too long", "norm", "(R1)", lambda y: y.far(y.end)),
             ("a radius of 32, by shell values that are no bits", "shell", "the shell bits in (R2)", lambda y: y.far(4096 * 32, flags=[-40] + [0] * 10 + [10, 0, 0, 0])),
             ("the top shell, by wraps that are no bits", "wrap", "the wraps in (R2)", lambda y: y.far(HIGH[15], shell=15, **zero(y))),
             ("a carry that is no bit", "carry", "the carry in (R2)", lambda y: (y.high + 40, dict(any=1))),
             ("shell 12, whatever the first limb", "first", "(R3) on the first limb", lambda y: y.far(HIGH[12], shell=12)),
             ("the top shell, once the toss brings the first limb to zero", "second", "(R3) on the second limb", lambda y: y.far(HIGH[15], shell=15)),
             ("a radius of 60", "radius", "(R4)", lambda y: y.far(4096 * 60)),
             ("a pad a million units too long", "pad1", "(R5)", lambda y: y.far(y.end, y.product(longer=10**6), longer=10**6)),
             ("the pad with the other sign", "pad2", "(R6)", lambda y: y.far(y.end, y.product(sign=-1), sign=-1)),
             ("a product that is free of the direction", "split", "the equation of (R7)", lambda y: y.free(lambda rest: (0, 0))),
             ("a product 1,400 of its units off, by a high part that passes the rows", "high", "the range in (R7)", lambda y: y.far(y.end, y.psi + side(y), product=side(y))),
             ("a score too high", "up", "(R8)", lambda y: (y.high + 40, dict(any=1))),
             ("a score too low", "down", "(R9)", lambda y: (y.low - 40, dict(any=1))),
             ("a free product, by a long low part under true sums", "bound", "the bound on the sums", lambda y: y.free(lambda rest: (0, rest))),
             ("squares that wrap modulo p, under short false sums", "rows", "(R11)", lambda y: (y.high + 40, dict(roots=lambda j, x: D.three_squares(int(4 * (x + P) + 1), net.rng) if j == 7 else None))))
    true = (("the honest proof", lambda y: (y.n, {})), ("a true proof at the end of its shell", lambda y: y.far(y.end)), ("a true proof at the radius 1", lambda y: y.far(1)))
    tries = dict(norm=2, shell=2, wrap=2, first=3, second=3, radius=2, pad1=2, pad2=5)  # these moves gain only where the product is large or has the right sign
    count = iter(range(99))
    stretch = lambda st: dict(st, x=[3 * v for v in st["x"][:257]] + st["x"][257:]) if next(count) < 4 else st  # the leaves of the first two blocks, before the toss
    r = start(net, "dealt", (4, 5), [tries.get(rule, 1) for _, rule, _, _ in table for _ in range(2)] + [1] * len(true), a=1, lies={5: dict(direction=stretch)})
    agree(r, (1,))
    x, o, out, plain = r.K[5], r.o(5), [], L.entries

    def call(b, rule, lie, drop):
        """One block. The coordinator calls the attempt on which the move gains most. Gives how it ended, the gain and the move from the honest score."""
        L.drop, net.drop, L.opened, t, before = {rule} if drop else set(), {"bound of rows"} if drop and rule == "bound" else set(), None, o["blocks"][b], len(net.refused)
        x.private = lambda *name: Still(rule == "rows")
        if rule == "second":
            L.luck.update({(o["toss"], b, k, 5): -st["x"][257] % LIMB for k, st in enumerate(t["tries"])})
        scores = r.scores(b, (1, 4, 5), TEXT)
        leaves = [Leaf(L, st, rot, L.kc(o["aux"][r.A], c), n) for st, rot, c, n in zip(t["tries"], t["rot"], t["picks"], t["n"])]
        k = max(range(len(leaves)), key=lambda k: leaves[k].beyond(lie(leaves[k])[0]))
        y, (n, t["tries"][k]["lie"]) = leaves[k], lie(leaves[k])
        sent, x.lie["n"] = (scores[k][5] + n - y.n) % 2**13, y.n if rule == "carry" else n
        if rule == "carry":  # the entries keep the honest score, and the carry takes the residue that fits the sent one
            odd = (sent + sum(v << l for l, v in enumerate(x.rho(o, b, k))) - y.n - 2**12) * pow(2**13, -1, P) % P
            L.entries = lambda m, aux, st, rot, ct, n_, carry, rng: plain(m, aux, st, rot, ct, n_, odd if "lie" in st else carry, rng)
        r.call(b, k, {**scores[k], 5: sent})
        L.entries = plain
        why = {rule for _, _, rule in net.refused[before:]}
        return "open" if L.opened else "stay shut" if L.opened is False else "are not reached, since the bound on the sums refuses" if why == {"bound of rows"} else "?", y.beyond(n), n - y.n

    for j, (text, rule, name, lie) in enumerate(table):
        kept, gone = call(2 * j, rule, lie, False), call(2 * j + 1, rule, lie, True)
        out.append((f"   {text}: under all rules the locks {kept[0]}; without {name} they {gone[0]}, on a score {gone[1]} units outside the range", kept[0] not in ("open", "?") and kept[1] > 0 and gone[0] == "open" and gone[1] > 0))
    for j, (text, lie) in enumerate(true):
        got = call(2 * len(table) + j, "", lie, False)
        out.append((f"   control, {text} in the same pool: the locks {got[0]}, on a score inside the range and {abs(got[2])} units from the honest one", got[:2] == ("open", 0)))
    return [("3. false proofs among five holders, scores in units of ln 2 / 256", True)] + out


def known(_):
    """The links of two pools. With the rule dropped, the honest holder 1 draws its row masks with no fresh bytes. The coordinator finds the draw that was kept and solves for kappa."""
    got = []
    for drop in (False, True):
        L = five(9)
        K, rows, sums = born(World(9, (), L, L.window), "dealt", (4, 5), a=1), [], []
        stream = lambda *name: np.random.default_rng(num(H("draw", 1, name)))
        if drop:
            K[1].private = stream
        for _ in range(2):
            r = start(K[1].net, "dealt", (4, 5), (1,), K=K)
            m, o = r.got["opened"][1], r.o(5)
            z, g = np.array(m["z"]), stream(9, o["pid"])
            rows.append(D.signs(H("rows", H("link", o["toss"], 1, m["parity"], m["halves"], m["root"]), m["rows"]), ROWS, 128))
            sums.append(next((z - y for y in (g.integers(-24 * BK, 24 * BK + 1, ROWS) for _ in range(2**13)) if abs(z - y).max() <= BK), z))
        guess = np.rint(np.linalg.lstsq(np.concatenate(rows).astype(float), np.concatenate(sums).astype(float), rcond=None)[0])
        got.append(sum(int(u) == v for u, v in zip(guess, r.o(1)["aux"][ALL(5)]["kappa"])))
    return [(f"4. row masks with no fresh bytes: the links of two pools give {got[1]} of the 128 coefficients of an honest kappa; under the rule {got[0]}", got == [0, 128])]


def kept(count):
    """The rows of the link on an honest kappa, with a fresh matrix for each draw. With the rule dropped only the masks of failed rows are drawn again."""
    L, g, got = five(11), np.random.default_rng(11), []
    kappa = np.array(L.shape(L.piece(g, 1))["kappa"], float)
    near = (2 * kappa @ kappa)**0.5  # the deviation of a row on kappa
    for keep in (False, True):
        same = seen = 0
        for _ in range(count):
            y, fails = np.zeros(ROWS), np.ones(ROWS, bool)
            while fails.any():
                y = np.where(fails | (not keep), g.integers(-24 * BK, 24 * BK + 1, ROWS), y)
                product = g.integers(-2, 3, (ROWS, 128), np.int8) @ kappa
                fails = abs(y + product) > 23 * BK
            edge = abs(y + product) > 23 * BK - near
            same, seen = same + ((y + product) * product > 0)[edge].sum(), seen + edge.sum()
        got.append((same, seen))
    return [(f"5. masks of passed rows are kept: of the sums within {near:,.0f} of the bound in {count:,} links, {got[1][0]} of {got[1][1]} have the sign of their row on kappa; under the rule {got[0][0]} of {got[0][1]}",
             got[1][0] > 0.6 * got[1][1] and abs(got[0][0] / got[0][1] - 0.5) < 0.06)]


def run(f): return f[0](f[1])


if __name__ == "__main__":
    bad = 0
    with Pool(2) as pool:
        found = pool.map(run, [(large, 0), (plays, 0), (draws, 400), (honest, 0), (known, 0), (kept, 4000)], 1)
    for text, ok in found[2] + found[3] + found[0] + found[1] + found[4] + found[5]:
        print("ok    " if ok else "FAILED", text)
        bad += not ok
    raise SystemExit(bad > 0)
