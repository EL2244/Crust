"""What faults, repeats, copies and dropped tests in a tied renewal show of the key, at full size (proofs/glaze-renewal.md, section 10).

Run: python3 renewal_tied_faults.py   (from code/calc/variants; needs numpy, scipy and numba; about three minutes)
Real: ML-DSA-87's matrix and modulus, shares of both parts, screens with their points, covers and strings, the matrix P from hashed coins, the values y and z, and the tests (T3).
Ideal: parcels, so the new shares lie on uniform polynomials with the weighted old shares at zero, the same in each pass; pair roots, commitments and tags. The key and the screens are rounded normal values.
There is no probe, second forming or guard: each fault stands for one that these do not see, and the reader knows its kind. The reader holds rho, t, all messages and the values of its own places.
It solves linear equations modulo q and nothing else. With t they have 1,792 unknowns. A count of passes says when they fix the key, and no bound for other methods is claimed.
"""
from hashlib import shake_256

import numpy as np
from numba import njit

from _few import rime

_mldsa = rime("_mldsa")
Q, ZETAS, ps, rng = _mldsa.Q, _mldsa.ZETAS, _mldsa.SETS[87], np.random.default_rng(5)
L, K, SCREEN, BAR, ok = 1792, 2048, 2500, 23500, True
H = lambda *parts, size=64: shake_256(repr(parts).encode()).digest(size)
below = lambda size, *parts: np.random.default_rng(list(H(*parts, size=32))).integers(0, Q, size)
normal = lambda size, width, *parts: np.rint(np.random.default_rng(list(H(*parts, size=32))).standard_normal(size) * width).astype(np.int64)


def check(what, holds):
    global ok
    ok = ok and bool(holds)
    print("ok  " if holds else "FAIL", what, flush=True)


def times(a, b):
    """The product of two matrices with entries below q, modulo q. Each sum stays under 2^53."""
    a = a.astype(float)
    return ((a @ (b >> 12).astype(float) % Q).astype(np.int64) * 4096 + (a @ (b & 4095).astype(float) % Q).astype(np.int64)) % Q


def weights(points, at):
    out = []
    for x in points:
        num = den = 1
        for y in points:
            if y != x:
                num, den = num * (at - y) % Q, den * (x - y) % Q
        out.append(num * pow(den, -1, Q) % Q)
    return np.array(out, np.int64)


def through(points, at): return weights(list(points), at) @ np.array(list(points.values())) % Q
def image(a, f): return (_mldsa.mat_vec(a, f[:L] % Q, ZETAS) + f[L:]) % Q
def dense(a): return np.array([_mldsa.mat_vec(a, u, ZETAS) for u in np.eye(L, dtype=np.int64)]).T


def project(*parts):
    bits = np.unpackbits(np.frombuffer(H("project", *parts, size=256 * (L + K) // 4), np.uint8), bitorder="little").astype(np.int64)
    return (bits[0::2] - bits[1::2]).reshape(256, L + K)


@njit(cache=False)
def echelon(m):
    """Rows of m in reduced form, in place. The last column is the right side. It gives the column of each row, or -1 for a row with no unknown."""
    q, lead = 8380417, np.full(m.shape[0], -1)
    for r in range(m.shape[0]):
        c = 0
        while c < m.shape[1] - 1 and m[r, c] == 0:
            c += 1
        if c == m.shape[1] - 1:
            continue
        lead[r] = c
        inv, x, e = 1, m[r, c], q - 2
        while e:
            if e & 1:
                inv = inv * x % q
            x, e = x * x % q, e >> 1
        for j in range(c, m.shape[1]):
            m[r, j] = m[r, j] * inv % q
        for s in range(m.shape[0]):
            f = m[s, c]
            if s != r and f:
                for j in range(c, m.shape[1]):
                    m[s, j] = (m[s, j] + (q - f) * m[r, j]) % q
    return lead


class Reader:
    """Equations M s = b on the key. The second part is t less A times the first."""

    def __init__(r, key): r.key, r.rows, r.lead, r.clash = key, np.zeros((0, L + 1), np.int64), [], False

    def add(r, m, b):
        for a in range(0, len(b), 256):
            x, y = m[a:a + 256] % Q, b[a:a + 256]
            new = np.c_[x[:, :L] - times(x[:, L:], r.key.dense), y - times(x[:, L:], r.key.t[:, None])[:, 0]] % Q
            new = (new - times(new[:, r.lead], r.rows)) % Q
            lead = echelon(new)
            r.clash |= bool(new[lead < 0, L].any())
            new, lead = new[lead >= 0], lead[lead >= 0]
            r.rows, r.lead = np.r_[(r.rows - times(r.rows[:, lead], new)) % Q, new], r.lead + list(lead)

    def guess(r):
        if len(r.lead) == L and not r.clash:
            first = r.rows[np.argsort(r.lead), L]
            return np.r_[first, r.key.t - _mldsa.mat_vec(r.key.a, first, ZETAS)] % Q


class Public:
    def __init__(k, s):
        k.rho = rng.bytes(32)
        k.a = _mldsa.expand_a(ps, k.rho)
        k.t, k.dense = image(k.a, s), dense(k.a)


class Target:
    """The new places of a renewal, with the cheaters in bad. at_zero is the weighted sum of what the dealers hold, and last is the term of the last dealer in it."""

    def __init__(g, key, at_zero, last, t, n, bad=()):
        g.key, g.t, g.n, g.bad, g.salt, g.own = key, t, n, list(bad), rng.bytes(64), [rng.bytes(32) for _ in range(n)]
        dealt = lambda x: (lambda f: [through(f, j + 1) for j in range(n)])({0: x % Q, **{j + 1: rng.integers(0, Q, L + K) for j in range(t - 1)}})
        g.last = dealt(last)
        g.share = [(a + b) % Q for a, b in zip(dealt(at_zero - last), g.last)]
        g.root, g.run = {(j, l): rng.bytes(64) for j in range(n) for l in range(j + 1, n)}, {}

    def four(g, how):
        """Round 4. With "copied" each honest place goes on from its state after round 4 of the first pass."""
        degree = g.t - 1 - ("degree" in how)
        for j in range(g.n):
            if j in g.run and "copied" in how and j not in g.bad:
                continue
            run = rng.bytes(64)
            cm = H("later", j, H("coin", run))
            chi = normal(256, SCREEN, "screen", g.salt, j, g.salt if "public screens" in how else g.own[j] if "one screen" in how else run)
            veil = lambda kind, l: below(256, kind, g.salt, j, l, 0 if "one stream" in how else cm, g.root[min(j, l), max(j, l)])
            f = {0: chi * (j not in how.get("zero screen", ())) % Q, **{l + 1: veil("point", l) for l in range(g.n) if 0 < (l - j) % g.n <= degree}}
            point = {l: through(f, l + 1) for l in range(g.n)}
            g.run[j] = dict(coin=H("coin", run), cm=cm, point=point, sent={l: (point[l] + (0 if "no covers" in how else veil("cover", l))) % Q for l in range(g.n) if l != j and l + 1 not in f})

    def go(g, **how):
        """One pass. It gives the messages, the values of the cheaters and the verdict of (T3)."""
        g.four(how)
        cms, coins, y, z, shown = [g.run[j]["cm"] for j in range(g.n)], [g.run[j]["coin"] for j in range(g.n)], {}, {}, {}
        for j in range(g.n):
            has = lambda fault: j in how.get(fault, ())
            shown[j] = coins[:-1] + [H("another", j, coins[-1])] if "coins open" in how and j not in g.bad else coins
            p, f, x = project(cms, shown[j]), g.share[j].copy(), sum(g.run[l]["point"][j] for l in range(g.n)) % Q
            f = (f * (2 if has("share twice") else 1) - g.last[j] * has("no last point")) % Q
            f[:L] *= not has("no first part")
            f[L:] = 0 if has("no second part") else np.roll(f[L:], 256) if has("second part turned") else f[L:]
            y[j] = image(_mldsa.expand_a(ps, g.key.rho[::-1]) if has("another A") else g.key.a, f)
            z[j] = ((-p if has("bits swapped") else p) @ f + (0 if has("no X") else x)) % Q
        both = {j + 1: np.r_[y[j], z[j]] for j in range(g.n)}
        first = dict(list(both.items())[:g.t])
        zero = through(first, 0)
        passed = all((through(first, a) == v).all() for a, v in both.items()) and (zero[:K] == g.key.t).all() and (_mldsa.centred(zero[K:]).astype(float) ** 2).mean() <= BAR ** 2
        seen = dict(n=g.n, t=g.t, salt=g.salt, cms=cms, coins=shown, y=y, z=z, sent={j: dict(g.run[j]["sent"]) for j in range(g.n)})
        return {**seen, "mine": {c: dict(share=g.share[c], last=g.last[c], points={l: g.run[l]["point"][c] for l in range(g.n)}, chi=through({l + 1: v for l, v in g.run[c]["point"].items()}, 0)) for c in g.bad}}, passed


# What the reader forms from a view v. An honest place j holds V'(x_j) times the value at zero, plus a sum of the cheaters' values.
def scaled(v, j, value, theirs):
    w = weights([0] + [c + 1 for c in v["mine"]], j + 1)
    return (value - w[1:] @ np.array([theirs(x) % Q for x in v["mine"].values()])) % Q * pow(int(w[0]), -1, Q) % Q


matrix = lambda v, j: project(v["cms"], v["coins"][j])
X = lambda x: sum(x["points"].values())
at_zero = lambda v, what, who: through({j + 1: v[what][j] for j in who}, 0)
SECOND = np.eye(L + K, dtype=np.int64)[L:]  # the rows that read the second part


def beside(form):
    """Place 0 applies form(P) and place 1 applies P, on one sum of screens."""
    def read(key, v, past):
        p = matrix(v, 0)
        return form(p) - p, scaled(v, 0, v["z"][0], lambda x: form(p) @ x["share"] + X(x)) - scaled(v, 1, v["z"][1], lambda x: p @ x["share"] + X(x))
    return read


def bare(key, v, past): p = matrix(v, 0); return p, scaled(v, 0, v["z"][0], lambda x: p @ x["share"])


def point(theirs):
    """Place 0 leaves out the point of the last dealer. theirs is the weighted sum of the other old shares, which are read."""
    def read(key, v, past):
        p = matrix(v, 0)
        return p, p @ theirs + scaled(v, 1, v["z"][1], lambda x: p @ x["share"] + X(x)) - scaled(v, 0, v["z"][0], lambda x: p @ (x["share"] - x["last"]) + X(x))
    return read


def false_image(kind):
    if kind == "another A":
        return lambda key: np.c_[dense(_mldsa.expand_a(ps, key.rho[::-1])), np.eye(K, dtype=np.int64)]
    return lambda key: {"no second part": np.c_[key.dense, 0 * SECOND[:, L:]], "no first part": SECOND, "second part turned": np.c_[key.dense, np.roll(SECOND[:, L:], 256, 0)]}[kind]


def one_image(kind):
    def read(key, v, past):
        m = false_image(kind)(key)
        return m, scaled(v, 0, v["y"][0], lambda x: times(m, x["share"][:, None])[:, 0])
    return read


def images(kind): return lambda key, v, past: (false_image(kind)(key), at_zero(v, "y", range(v["t"])))
def unscreened(key, v, past): return matrix(v, 0), at_zero(v, "z", range(v["t"]))
def public(key, v, past): return matrix(v, 0), at_zero(v, "z", range(v["t"])) - sum(normal(256, SCREEN, "screen", v["salt"], j, v["salt"]) for j in range(v["n"]))


def repeated(key, v, past):
    """The values at zero of two passes differ by the matrices and by the screens of the cheaters."""
    own = lambda u: at_zero(u, "z", range(u["t"])) - sum(x["chi"] for x in u["mine"].values())
    return past and (matrix(v, 0) - matrix(past[0], 0), own(v) - own(past[0]))


def streams(key, v, past):
    """The polynomials of a place in two passes differ by zero at derived points and by the difference of the strings at the others."""
    if past:
        gap = sum(through(dict(list({**{l + 1: (x - past[0]["sent"][j][l]) % Q for l, x in v["sent"][j].items()},
                                     **{l + 1: np.zeros(256, np.int64) for l in range(v["n"]) if l != j and l not in v["sent"][j]}}.items())[:v["t"]]), 0) for j in range(v["n"]))
        return matrix(v, 0) - matrix(past[0], 0), at_zero(v, "z", range(v["t"])) - at_zero(past[0], "z", range(v["t"])) - gap


def screens(clear, count):
    """Each screen follows from count points: those of the cheaters and, if clear, the strings."""
    def read(key, v, past):
        points = lambda j: {**{c + 1: x["points"][j] for c, x in v["mine"].items()}, **({l + 1: e for l, e in v["sent"][j].items()} if clear else {})}
        chi = [v["mine"][j]["chi"] if j in v["mine"] else through(dict(list(points(j).items())[:count(v)]), 0) for j in range(v["n"]) if j in v["mine"] or len(points(j)) >= count(v)]
        return matrix(v, 0), at_zero(v, "z", range(v["t"])) - sum(chi)
    return read


def matrices(key, v, past):
    """Each honest place applies a matrix of its own to its share, on one sum of screens."""
    honest = [j for j in range(v["n"]) if j not in v["mine"]]
    each = {j: (matrix(v, j), scaled(v, j, v["z"][j], lambda x: matrix(v, j) @ x["share"] + X(x))) for j in honest}
    return np.concatenate([each[j][0] - each[0][0] for j in honest[1:]]), np.concatenate([each[j][1] - each[0][1] for j in honest[1:]])


def play(what, passes, read, how, bad=range(9, 25), size=(17, 25)):
    """The reader takes so many passes and solves its equations. The judge compares the solution with the key, and asks that one pass less leaves the rank short.
    The control gives the same reader as many passes of sound places."""
    out = []
    for fault in (how, {}):
        g, r, past, ranks = Target(key, secret, w[16] * old[16], *size, bad), Reader(key), [], []
        for _ in range(passes):
            v, passed = g.go(**fault)
            (found := read(key, v, past)) and r.add(found[0], found[1] % Q)
            past.append(v), ranks.append(len(r.lead))
        got = r.guess()
        out.append((ranks, got is not None and (got == secret % Q).all(), passed, "no solution" if r.clash else "rank %d" % ranks[-1] if got is None else "another key"))
    (ranks, won, passed, _), (_, lost, sound, why) = out
    check("%s: the key after %d pass%s, at the ranks %s; (T3) %s; control: %s" % (what, passes, "es" * (passes > 1), ", ".join(map(str, ranks)), "passes" if passed else "refuses", why),
          won and (passes == 1 or ranks[-2] < L) and not lost and sound)


secret = normal(L + K, 15, "key")
key = Public(secret)
some, everyone, f = range(17), range(25), {0: secret % Q, **{i + 1: rng.integers(0, Q, L + K) for i in range(16)}}
old, w = np.array([through(f, i + 1) for i in some]), weights(range(1, 18), 0)  # the shares of 17 dealers
print("1. One faulty place among 25, beside T' - 1 = 16 cheaters")
play("the bits of P are swapped", 7, beside(lambda p: -p), {"bits swapped": (0,)})
play("the share is added twice", 7, beside(lambda p: 2 * p), {"share twice": (0,)})
play("the point of one dealer is left out, and the other 16 dealers are read", 7, point(w[:16] @ old[:16] % Q), {"no last point": (0,)})
play("X is left out of z", 7, bare, {"no X": (0,)})
for kind, what in (("another A", "A grows from another seed"), ("no second part", "the second part is left out"), ("second part turned", "its polynomials are turned by one"), ("no first part", "the first part is left out")):
    play(what, 1, one_image(kind), {kind: (0,)})
g, r = Target(key, secret, w[16] * old[16], 17, 25, range(9, 25)), Reader(key)
for _ in range(7):
    v, passed = g.go(**{"zero screen": (0,)})
    r.add(*(x % Q for x in unscreened(key, v, [])))
check("control, a screen of zero at one place alone: its pass ends, and the values at zero of 7 passes give another key", passed and (r.guess() != secret % Q).any())
print("2. Faults at all places, or at T' of them, with no cheater")
play("all screens are zero", 7, unscreened, {"zero screen": everyone}, ())
play("all screens come from public values", 7, public, {"public screens": 1}, ())
play("T' places leave X out", 7, unscreened, {"no X": some}, ())
play("all places expand another A", 1, images("another A"), {"another A": everyone}, ())
play("T' places leave the second part out", 1, images("no second part"), {"no second part": some}, ())
play("all screens repeat", 8, repeated, {"one screen": 1}, ())
play("all streams under veil repeat", 8, streams, {"one stream": 1}, ())
print("3. Copies of all honest places after round 4, beside one cheater, whose new coin gives a new P")
play("a first pass and seven replays", 8, repeated, {"copied": 1}, (24,))
print("4. Dropped rules of Table T, beside T' - 1 cheaters")
play("coins are not opened, at 17 of 25", 1, matrices, {"coins open": 1})
play("coins are not opened, at 13 of 19", 2, matrices, {"coins open": 1}, range(7, 19), (13, 19))
play("points go with no cover, and each third place is honest", 7, screens(True, lambda v: v["t"]), {"no covers": 1}, [j for j in everyone if j % 3])
play("screens have the degree T' - 2", 7, screens(False, lambda v: v["t"] - 1), {"degree": 1})
print("5. An old share whose second part is zero deals beside T - 1 = 16 old shares that are read")
for wiped in (True, False):
    dealt, r = old.copy(), Reader(key)
    dealt[16, L:] *= not wiped
    v, passed = Target(key, w @ dealt % Q, w[16] * dealt[16], 17, 25).go()
    r.add(SECOND, (w[:16] @ old[:16, L:] + key.t - at_zero(v, "y", some)) % Q)
    got = r.guess()
    check("the key after 1 pass, with no new cheater; (T3) refuses" if wiped else "control, on true shares: no solution, and (T3) passes", (got == secret % Q).all() and not passed if wiped else r.clash and passed)
print("all checks and controls hold" if ok else "FAILED")
