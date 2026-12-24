"""Parts of gyre_variants_inputs.py: fields, tests, the ideal parts, key generation and a user."""
from _adders_rows import FULL, G2, Q, SMALL, fips, gen, inv, lag, mix, sized, vals
from _inputs_kit import *

Y0, V0, I8, ROWS = 523776, G2 - 8, inv(8), ((15, 13, 120), (15, 12, 90), (14, 13, 105))
TAIL = {11: 2, 12: 7, 18: 7}      # each field is F_q[Z]/(Z^d - TAIL[d])
SHAPE = ("M", "h", "k", "N", "T", "A", "levels", "form", "e", "row")


def fold(m):
    d, out = m.shape[-1], np.zeros(m.shape[:-1], np.int64)
    for i in range(d):
        out[..., i:] += m[..., i, :d - i]
        out[..., :i] += TAIL[d] * m[..., i, d - i:]
    return out % Q


def fmul(a, b): return fold(a[..., :, None] * b[..., None, :] % Q)
def inner(k, x): return fold(k.T @ (x % Q) % Q)
def finv(a): return solve(np.stack([fmul(a, u) for u in np.eye(len(a), dtype=np.int64)], 1), np.eye(len(a), dtype=np.int64)[0])
def even(x): return np.stack([x, 0 * x], -1).reshape(x.shape[:-1] + (2 * x.shape[-1],))
def slots(k): return tuple(-s for s in range(k))
def at(js): return tuple(j + 1 for j in js)
def read(rows, js, z): return mix(lag(at(js), z), rows)
def lanes(rows, js, k): return np.stack([read(rows, js, -s) for s in range(k)])
def fits(rows, js, d): return all((read(rows[:d + 1], js[:d + 1], j + 1) == rows[i]).all() for i, j in enumerate(js) if i > d)
def point(pub, j): return mix(lag(slots(len(pub)), j + 1), pub)
def wide(rec): return 2 * rec["e"] if rec["form"] == "band" else 11
def party(c, i): return i if c["A"] else c["M"] + i


def xor_all(xs):
    out = bytes(32)
    for x in xs:
        out = xor(out, x)
    return out


def solve(A, b):
    """One solution of A x = b modulo q if the columns of A are independent and the system holds, else None."""
    m, n = np.concatenate([A % Q, np.reshape(b, (len(A), 1)) % Q], 1), A.shape[1]
    for i in range(n):
        p = np.flatnonzero(m[i:, i])
        if not len(p):
            return None
        m[[i, i + p[0]]] = m[[i + p[0], i]]
        m[i] = m[i] * inv(m[i, i]) % Q
        f = m[:, i].copy()
        f[i] = 0
        m = (m - f[:, None] * m[i]) % Q
    return None if m[n:, n].any() else m[:n, n]


def forms(p, rule):
    """A rule on how a value is formed. Corrupt parties follow it too, unless a play says otherwise."""
    p.net.met.add(rule)
    return rule not in p.net.drop


def nE(r): return -(-r.nw // 5)
def keylen(r): return r.n + -(-nE(r) // 11)
def pack5(E): return (np.pad(E, (0, -len(E) % 5)).reshape(-1, 5) * 16 ** np.arange(5)).sum(1) % Q
def digits(r, E): return (E[:, None] >> 4 * np.arange(5) & 15).ravel()[:r.nw]
def offset(D): return (D - Q + 511) % 1024 - 511
def unpack(m): return (lambda c, lo: np.stack([lo, (c - lo) // 1024], 1).ravel())(fips.centre(m), (fips.centre(m) + 512) % 1024 - 512)


def vec(r, E, psi, low):
    """(E, psi, psi') as a vector over the field of q^11 elements."""
    v = r.slots(psi, low).T
    return np.concatenate([np.pad(v, ((0, 0), (0, 11 - v.shape[1]))), np.pad(E % Q, (0, -len(E) % 11)).reshape(-1, 11)])


def sigma(r, rho, s1): return vec(r, np.zeros(0, np.int64), 8 * s1 % Q, 16 * r.times(rho, s1) % Q)
def public(r, t, c): return vec(r, np.zeros(nE(r), np.int64), np.zeros(r.ny, np.int64), -16 * r.by(c, t) % Q)


def low_test(r, low, o, w1, e):
    v = (low + w1) // 16 - G2
    return bool(((o + 16 * r.beta <= low) & (low < o + Q - 16 * r.beta)).all() and ((r.beta + 9 - G2 <= v) & (v <= G2 - r.beta - 10)).all() and ((v + 9 + e > G2) | (v - 8 + e <= -G2)).sum() <= r.omega)


def high_test(r, psi): return bool(((8 * r.beta <= psi) & (psi < Q - 8 * r.beta)).all())


def bounds(r, o, w1, e):
    B = G2 - r.beta - 1
    lo, hi = np.maximum(o + 16 * r.beta, 16 * (V0 - B) - w1), np.minimum(o + Q - 16 * r.beta, 16 * (V0 + B + 1) - w1)
    cut = np.where(e > 0, 16 * (G2 - e + 1 + V0), 16 * (-G2 - e - (w1 == 0) + 1 + V0)) - w1
    return lo, hi, cut, (e != 0) & (lo < cut) & (cut < hi)


def band(r, row, o, w1, e, psi, low):
    """The places of the band among those of psi and then psi'."""
    (lo, hi, cut, live), W, W2 = bounds(r, o, w1, e), 8 * ((1 << row[0]) - 1), 16 * ((1 << row[1]) - 1)
    return np.concatenate([(psi < 8 * r.beta + W) | (psi >= Q - 8 * r.beta), (low - W2 < lo) | (low >= hi) | live & (low - W2 < cut) & (cut <= low)])


def band_test(r, o, w1, e, psi, low, on, nu):
    """Step 5 of band opening, with the masks nu on the places on. It also gives the places that fail."""
    x = np.concatenate([psi, low])
    x[on] = (x[on] - nu) % Q
    (lo, hi, cut, live), a, b = bounds(r, o, w1, e), x[:r.ny], x[r.ny:]
    bad = on & np.concatenate([(a < 8 * r.beta) | (a >= Q - 8 * r.beta), (b < lo) | (b >= hi)])
    return not bad.any() and (live & np.where(e > 0, b >= cut, b < cut)).sum() <= r.omega, bad


class World(Net):
    """Ideal parts: links, the key, its products and shares, the coin of the test of form, the draws and the digit E of a batch, and its check."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.ring, n.root, n.box, n.logs, n.tasks = SMALL, n.rng.bytes(32), {}, {}, 0

    def link(n, kind, name, a, b): return H(n.root, kind, name, min(a, b), max(a, b))

    def once(n, key, make):
        if key not in n.box:
            n.box[key] = make()
        return n.box[key]

    def shared(n, key, values, extra, j, make=None):
        """The point of j on a polynomial with these slots and extra random points."""
        make = lambda: np.concatenate([values(), n.rng.integers(0, Q, (extra,) + values().shape[1:])])
        rows = n.once(key, make)
        k = len(rows) - extra
        return mix(lag(slots(k) + tuple(range(200, 200 + extra)), j + 1), rows)

    def key(n, name):
        def make():
            rho, s1, s2 = n.rng.bytes(32), n.rng.integers(-4, 5, n.ring.ny), n.rng.integers(-4, 5, n.ring.nw)
            return dict(rho=rho, s1=s1 % Q, t=(n.ring.times(rho, s1) + s2) % Q)
        return n.once(("key", name), make)

    def shares(n, name, c, i):
        """What holder i takes in steps 3 to 5, from the points of the honest helpers that ended this run."""
        got, k = n.logs.get(name, {}), n.key(name)
        if len(got) <= c["h"]:
            raise Refused("links")
        js = sorted(got)[:c["h"] + 1]
        K = {x: read([got[j][x] for j in js], js, 0) for x in got[js[0]]}
        out = {x: n.shared((name, "sigma", x), lambda: fmul(v[:n.ring.n], sigma(n.ring, k["rho"], k["s1"]))[None], c["T"] - 1, i) for x, v in K.items()}
        more = dict(Kshare=n.shared((name, "K"), lambda: K["one"][None], c["T"] - 1, i)) if "one" in K and not c["A"] else {}
        return dict(sigma=out, share=n.shared((name, "s1"), lambda: k["s1"][None], c["T"] - 1, i), **more)

    def draw(n, rid, g, rec, j):
        """Points of the sums of bits and trits of one group, before the public factor f of each slot."""
        r, k, R = n.ring, rec["k"], n.rng.integers
        def make():
            xi = R(0, Q, (k, r.ny))
            if rec["form"] == "band":
                m, m2 = R(0, 1 << rec["row"][0], (k, r.ny)), R(0, 1 << rec["row"][1], (k, r.nw))
            else:
                m, m2 = R(-4, 5, (k, r.ny)) + 9 * R(-32, 32, (k, r.ny)), R(-4, 5, (k, r.nw)) + 9 * R(0, 2, (k, r.nw)) - 5
            return dict(xi=xi, l=xi % 8, m=m % Q, m2=m2 % Q, u=R(0, 16, (k, r.nw)), R=R(0, Q, (k, r.nw)))
        f = n.once((rid, g, "f"), lambda: R(1, Q, k))
        return f, {x: n.shared((rid, g, x), lambda: v * np.array([inv(y) for y in f])[:, None] % Q, rec["h"], j) for x, v in n.once((rid, g), make).items()}

    def digit(n, rid, g, rec, D, live, drawn, j):
        R, u = n.box[rid, g]["R"] * drawn[:, None], n.box[rid, g]["u"] * live[:, None]
        E = (R % 16 - u - (R // 1024 >= (Q - D + 512) // 1024)) % 16
        return n.shared((rid, g, "E", H(D, live)), lambda: E, rec["h"], j)

    def check(n, rid, rec):
        """True if no void was false, all factors and results fit on the honest points, and each relation holds in each slot."""
        def run():
            got, D = n.logs[rid], rec["h"] + rec["k"] - 1
            js = sorted(got)
            ok = not any(got[j]["lie"] for j in js) and len({len(got[j]["log"]) for j in js}) == 1
            def true(rows):
                nonlocal ok
                ok = ok and fits(rows, js, D)
                return lanes(rows[:D + 1], js[:D + 1], rec["k"])
            for shows in zip(*(got[j]["log"] for j in js)) if ok else ():
                if len({len(x[0]) for x in shows}) > 1:
                    return False
                mul = fmul if shows[0][3] else lambda a, b: a.reshape(a.shape + (1,) * (b.ndim - a.ndim)) * b % Q
                left = sum(mul(true([x[0][i][0] for x in shows]), true([x[0][i][1] for x in shows])) for i in range(len(shows[0][0])))
                holds = bool(((left + true([x[1] for x in shows]) - true([x[2] for x in shows])) % Q == 0).all())
                ok = ok and holds
            return ok
        return n.once(("check", rid), run)


class Stops(Party):
    """A party that stops at its first refusal and takes its steps once, in order."""
    at = 0

    def need(s, **tests):
        try:
            Party.need(s, **tests)
        except Refused:
            s.at = -1
            raise

    def form(s, ok):
        if not ok:
            s.at = -1
            raise Refused("form")

    def turn(s, k):
        s.form(s.at == k)
        s.at = k + 1


class Member(Stops):
    """A party of key generation. A corrupt dealer may shift the values in the slots of a level, or add a term of higher degree."""

    def __init__(s, net, me, com, task, corrupt):
        Party.__init__(s, net, ("member", me), corrupt)
        s.me, s.com, s.M, s.h, s.lie, s.pt = me, com, com["M"], com["h"], {}, {}
        s.holder, s.kinds = me if com["A"] else me - s.M if me >= s.M else None, (0,) + tuple(com["levels"])
        s.run = H("keygen", task, {x: com[x] for x in SHAPE if x not in ("form", "e", "row") or forms(s, "form in name") if x != "levels" or forms(s, "levels in name")})

    def follow(s, i): return tuple((i + 1 + t) % s.M for t in range(s.h))
    def gives(s, i): return [x for x, yes in (("K", s.com["form"] != "one" and (s.com["A"] or i >= s.M)), ("part", s.com["form"] == "one" and i < s.M), ("blind", i < s.M)) if yes]
    def shape(s, x): return (2,) if x == "blind" else (keylen(s.net.ring), 11)

    def stream(s, i, j, use, x, kind):
        named = kind if forms(s, "level in " + use) else kind > 0
        named = named if use == "stream" or forms(s, "names apart") else kind or s.h
        return vals(int(np.prod(s.shape(x))), s.net.link("run", s.run, i, j), use, x, named, i, j).reshape(s.shape(x))

    @step()
    def start(s):
        s.turn(0)
        c, seed, fo = s.com, s.fresh(), s.follow(s.me)
        s.form(c["M"] >= 2 * (c["h"] + c["k"]) - 1 and c["k"] <= c["h"] + 1 and c["T"] <= c["N"] and (not c["A"] or c["T"] == c["h"] + 1 and c["N"] == c["M"]) and c["levels"])
        s.need(levels_rise=rising(c["levels"]), levels_in_range=all(c["k"] <= x <= c["M"] - 2 * c["h"] - c["k"] + 1 for x in c["levels"]), has_row=c["form"] != "band" or c["row"] in ROWS and c["e"] in (6, 9))
        s.own, s.told = {x: vals(int(np.prod(s.shape(x))), seed, x).reshape(s.shape(x)) for x in s.gives(s.me)}, {}
        out = {j: {} for j in range(s.M) if j not in fo}
        for x, v in s.own.items():
            for kind in s.kinds:
                xs = slots(max(kind, 1)) + at(fo)
                rows = [(v + y) % Q for y in s.lie.get((x, kind), [0] * max(kind, 1))] + [s.stream(s.me, j, "stream", x, kind) for j in fo]
                for j in range(s.M):
                    more = s.lie.get((x, kind, "more"), 0 * v) * (functools.reduce(lambda a, z: a * (j + 1 - z) % Q, xs, 1))
                    s.told[x, kind, j] = (mix(lag(xs, j + 1), rows) + more) % Q
                    if j in out:
                        out[j][x, kind] = (s.told[x, kind, j] + s.stream(s.me, j, "pad", x, kind)) % Q
        return out

    @step("part", "dealers?")
    def take(s, part, dealers=None):
        s.turn(1)
        c = s.com
        for i in range(s.M if c["A"] else s.M + c["N"]):
            for x in s.gives(i):
                for kind in s.kinds:
                    told = s.me not in s.follow(i)
                    s.form(not told or sized(part.get(i, {}).get((x, kind)), s.shape(x), Q))
                    s.pt[x, i, kind] = (part[i][x, kind] - s.stream(i, s.me, "pad", x, kind)) % Q if told else s.stream(i, s.me, "stream", x, kind)
        dealers = range(s.M) if dealers is None or forms(s, "parts of all") else dealers
        if c["form"] == "one":
            s.K = {kind: {"one": sum(s.pt["part", i, kind] for i in dealers) % Q} for kind in s.kinds}
        else:
            s.K = {kind: {i: s.pt["K", party(c, i), kind] for i in range(c["N"])} for kind in s.kinds}
        return True

    @step()
    def combine(s):
        s.turn(2)
        def w(i, v):
            x = vals(2 * v.size, s.net.link("coin", s.run, 0, 0), i if forms(s, "power each key") else "all").reshape(2, -1)
            if i == 0 and not forms(s, "powers from one"):
                x[:, 0] = 1, 0
            return x
        one = {kind: (sum((w(i, v) * v.ravel() % Q).sum(1) for i, v in K.items()) + sum(s.pt["blind", i, kind] for i in range(s.M))) % Q for kind, K in s.K.items()}
        s.mine = [one[kind] for kind in s.kinds] if forms(s, "opening each") else [one[0], sum(one[x] for x in s.kinds[1:]) % Q]
        return s.mine

    @step("lists")
    def end(s, lists):
        s.turn(3)
        js, L = range(s.M), s.kinds[1:]
        s.form(len(lists) == s.M and all(len(x) == len(s.mine) and all(sized(y, 2, Q) for y in x) for x in lists) and all((a == b).all() for a, b in zip(lists[s.me], s.mine)))
        col = lambda n: [x[n] for x in lists]
        s.form(fits(col(0), js, s.h))
        zero = read(col(0), js, 0)
        tests = [(n + 1, x, x, 1) for n, x in enumerate(L)] if forms(s, "opening each") else [(1, max(L), min(L), len(L))]
        for n, degree, count, times in tests if forms(s, "each level") else tests[:1]:
            s.form(fits(col(n), js, (degree if forms(s, "level degree") else max(L)) + s.h - 1))
            s.form(all((read(col(n), js, -z) == times * zero % Q).all() for z in range(count if forms(s, "level slots") else 1)))
        s.dg = H(s.run, lists)
        if not s.corrupt:
            s.net.logs.setdefault(s.run, {})[s.me] = s.K[0]
        return s.dg

    def kid(s, digest): return H("kid", s.run, digest, s.net.key(s.run)["t"])

    def mac(s, a, b, digest):
        """The kid of step 3 is this hash with the party's own committee. Later steps run only after the MACs hold, and name the key by the first part."""
        return H("last", s.net.link("pair", s.run, a, b), a, b, s.run, s.kid(digest), {x: s.com[x] for x in SHAPE if x not in ("form", "e", "row") or forms(s, "form in kid")})

    @step()
    def seal(s):
        """The last message of a helper: a MAC on the run's name and its own kid for each other party."""
        s.turn(4)
        return {p: s.mac(s.me, p, s.dg) for p in range(s.M + (0 if s.com["A"] else s.com["N"])) if p != s.me}

    @step("digest", "macs")
    def store(s, digest, macs):
        """A helper reads its own digest. Each party tests the MACs of all other helpers on its own name and kid."""
        s.turn(5 if s.me < s.M else 1)
        c, k, digest = s.com, s.net.key(s.run), s.dg if s.me < s.M else digest
        s.form(s.corrupt or all(macs.get(a) == s.mac(a, s.me, digest) for a in range(s.M) if a != s.me))
        s.rec = dict(c, me=s.me, holder=s.holder, kid=s.kid(digest), rho=k["rho"], t=k["t"],
                     keys={p: s.net.link("pair", s.run, s.me, p) for p in range(s.M + (0 if c["A"] else c["N"]))})
        if s.me < s.M:
            s.rec["points"] = {x: s.K[x] for x in s.kinds[1:]}
        if s.holder is not None:
            s.rec |= s.net.shares(s.run, c, s.holder) | (dict(Kown=s.own["K"]) if "K" in s.own else dict(Kshare=s.K[0]["one"]) if c["A"] else {})
        return True


class User(Party):
    def __init__(s, net, com):
        Party.__init__(s, net, "user")
        s.com = com

    @step("reports")
    def accept(s, reports):
        if len(reports) < s.com["T"] or any(r[x] != s.com[x] for r in reports for x in SHAPE[:6]):
            raise Refused("form")
        s.need(report_form=all(r[x] == s.com[x] for r in reports for x in SHAPE[6:]))
        return True

    @step("signed", "passed")
    def trial(s, signed, passed):
        """One test attempt under band opening, where passed is the verdict of the test, from a coordinator that the user trusts. A refusal fails the key."""
        s.need(trial=signed or not passed)
        return True
