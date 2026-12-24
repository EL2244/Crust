"""Plays on the seedless form, for stateless_dealing_inputs.py. Each gives True if the move worked."""
from _dealing_lead import *

INV8 = pow(8, -1, Q)


def signed(n, msg=None, a=0):
    """A run to the end on a message whose first attempt passes."""
    r = Run(n, msg or n.pick()[0], a)
    r.sig = r.end()
    return r


def upto(n, msg, k, **kw):
    r = Run(n, msg, **kw)
    return r if r.to(k) else None


def row(c, i): return [c[0], -c[1]] if i == 0 else [c[1], c[0]]      # coefficient i of c s


def from_rows(n, rows):
    """s1 from equations on its two coefficients."""
    got = solved(np.array([x for x, _ in rows], np.int64).reshape(-1, 2), np.array([y for _, y in rows], np.int64).reshape(-1, 1)) if rows else {}
    return len(got) == 2 and n.falls(np.array([got[0][0], got[1][0]]))


def rank(A):
    A, r = A % Q, 0
    for k in range(A.shape[1]):
        if len(hit := r + np.flatnonzero(A[r:, k])):
            A[[r, hit[0]]] = A[[hit[0], r]]
            A[r + 1:] = (A[r + 1:] - A[r + 1:, k:k + 1] * pow(int(A[r, k]), -1, Q) % Q * A[r]) % Q
            r += 1
    return r


def full_rank(rows): return rank(np.array([x for x, _ in rows], np.int64).reshape(-1, 2)) == 2
def with_zeta(r, z, at_=(0, 1)): return [(row(r.ball(), i), (r.z[i] - (P8 * (int(z[i]) % Q) // Q - P8 // 2)) % Q) for i in at_]
def dealt(r, j, k=1, **more): return number(r.P[j].values(dict(r.P[j].names(r.n.rec(j), r.say, r.ctx, r.msg, r.a), **more), st := r.state(r.n.C[0], k - 1), st["V"]).reshape(-1, 23))
def theirs(r, k=1): return sum(dealt(r, c, k) for c in r.n.C)      # the cheaters stand in both lists
def g_(r): return vectors(r.n.label(r.msg, r.a)["label"], 2 * 2 * r.n.p.rank).reshape(2, -1)


def seeds(n, how):
    """The seed of an honest dealer is a pair key, or a fault has wiped it."""
    n.born("rounded")
    if how == "wiped":
        [n.rec(1).update(seed=bytes(32))]
    rows = []
    for m in n.pick(count=2):
        r = signed(n, m)
        if r.sig in (None, "rejected"):
            return False
        rows += with_zeta(r, r.plain(4) + 1 + theirs(r) + dealt(r, 1, seed=bytes(32) if how == "wiped" else n.key["pairs"][1, 2])[0], (0,))
    return from_rows(n, rows)


def twice(n, how):
    """Two signatures on one nonce."""
    while not n.born("rounded").clear(b"")["ok"]:      # where labels omit the message, one nonce passes for most messages or for none
        pass
    code = lambda x: [setattr(p, "code", x) for p in n.P.values()]
    both_ = lambda n, m: n.clear(m)["ok"] and [code(TWO), n.clear(m)["ok"], code(ONE)][1]
    m = n.pick(both_ if how == "ver" else lambda n, m: n.clear(m)["ok"], 2)
    r = signed(n, m[0])
    if how == "ver":
        code(TWO)
    if how == "kid":      # a second record on the same keys
        n.born("rounded", like=n.key).approve(m[0])
    s = signed(n, m[how == "mu"])
    return s.sig != "rejected" and n.valid(s.msg, s.sig) and from_rows(n, [(row(r.ball() - s.ball(), i), (r.z[i] - s.z[i] + TWO[1] * (how == "ver")) % Q) for i in (0, 1)])


def never(n):
    """A first attempt fails, and four more repeat its w1."""
    sig, _, runs = sign(n, n.born("rounded").pick(lambda n, m: not n.clear(m)["ok"])[0], upto=5)
    return sig is None and not n.refused and all(np.array_equal(w1_of(r), w1_of(runs[0])) for r in runs)


def lists(n):
    """Three lists of dealers under one history."""
    r = signed(n.born("rounded"))
    d = [upto(n, r.msg, 4, say=dict(lists={0: L, 1: L})) for L in ((1, 2, 3), (2, 3, 4), (1, 2, 4))]
    return all(d) and from_rows(n, with_zeta(r, d[0].plain(4) + d[1].plain(4) - d[2].plain(4) + 1 + dealt(d[0], 2) + 2 * dealt(d[0], 3)))


def same(n, how):
    """An honest dealer takes one value in all histories, or at all places. Differences of D are equations on k."""
    r = signed(n.born("rounded", (2, 3) if how == "V" else (1, 4)))
    rs, A, y = [r] + [upto(n, m, 4) for m in n.pick(lambda n, m: m != r.msg, 5)], [], []
    for s in rs:
        if how == "V":
            A, y = A + list(g_(s) - g_(r)), y + list(s.plain(4) + theirs(s) - r.plain(4) - theirs(r))
        else:
            A, y = A + [g_(s)[0] - g_(s)[1]], y + [s.plain(4)[0] + dealt(s, 1)[0] - s.plain(4)[1] - dealt(s, 4)[0]]
    got = solved(np.array(A) % Q, np.array(y)[:, None] % Q)
    return len(got) == 4 and from_rows(n, with_zeta(r, g_(r) @ np.array([got[i][0] for i in range(4)]) % Q))


def exact(n, how):
    """psi shows, bare or beside a known value under the same slot. It gives exact equations on k and s1."""
    p, A, y = n.born("rounded").p, [], []
    for m in n.pick(count=4):
        r = signed(n, m) if how == "place" else upto(n, m, 81)
        o, ch = r.plain(81), p.ball(challenge(n.label(m)["mu"], w1_of(r)))
        if how == "one":
            return n.falls(p.undo(ch, (o[2:] - r.plain(4) - 1) * INV8 % Q))
        known = ((Q - 1) // 2 - 16 * (p.A(n.key["rho"], r.z % Q) - p.turn(ch, n.key["t"])) - w1_of(r) - o[:2]) % Q if how == "place" else 0
        A, y = A + [list(g_(r)[i]) + [8 * x for x in row(ch, i)] for i in (0, 1)], y + list(o[2:] + known)
    got = solved(np.array(A) % Q, np.array(y)[:, None] % Q)
    return len(got) == 6 and n.falls(np.array([got[4][0], got[5][0]]))


def E_of(r, k): return digits(at(dict(list(r.pts[k]["E"].items())[:F + 1]), 0), 16, 5)[:r.n.p.nk]
def w1_of(r): return (r.plain(42) + E_of(r, 77)) % 16


def roles(n):
    """The zero of a test of bits takes the streams of the bits."""
    r, out = upto(n.born("rounded"), n.approve(b"m"), 1), []
    for i in (1, 4):
        cor = lambda j, k: r.back[j][0]["corr"].get(i, (0, 0, {}))[2].get(k, zeros(2))[:2]
        out.append(np.array_equal(-at({j: (cor(j, "bzero") - cor(j, "bit")) % Q for j in cycle(i + 1, 5)}, 0) % Q, dealt(r, i)[0] >> np.arange(2) & 1))
    return all(out)


def second(n, r, lie, tries=8, at_=(1,)):
    """Runs on false values that end in a release. Each gives equations from the coefficients of the nonce that did not move."""
    rows = []
    for t in range(tries):
        f = lie(t)
        n.P[2].lie, n.P[3].lie = {}, {}
        if f is None:
            return False
        if f.end() != "rejected" and hasattr(f, "z") and (f.ball() != r.ball()).any():
            rows += [(row(r.ball() - f.ball(), i), (r.z[i] - f.z[i]) % Q) for i in at_]
            if len(rows) > 1 and from_rows(n, rows):
                return True
    return False


def fork(r, k):
    f = r.fork(k)
    [f.__dict__.pop(x, None) for x in ("z", "ct")]
    return f


def nonbit(n, how):
    """A cheater deals a value that is no bit, and passes the test of bits."""
    r, e = signed(n.born("rounded")), np.eye(n.p.e, dtype=np.int64)[0]

    def lie(t):
        x = t + 2
        first = lambda v: np.append(x, v[1:])
        n.P[2].lie = {(0, "bit", 0): first}
        if how == "apart":      # or a residue that differs from its bits
            n.P[2].lie = {(0, "bit", 0): lambda v: v + (t + 1) * (np.arange(len(v)) == 23)}
        if how in ("late", "theta"):
            probe = fork(r, 0)
            probe.to(2)
            th, gam = probe.state(3, 1)["coins U"]
            if how == "late":
                n.P[2].lie[0, "bzero", 0] = lambda v: -gam[2] * (x * x - x)
            else:      # the second cheater cancels the first
                A = np.array([kmul(th[2], u) for u in np.eye(n.p.e, dtype=np.int64)]).T
                got = solved(A, (-kmul(th[1], gam[2] * (x * x - x) % Q) % Q)[:, None])
                n.P[3].lie = {(0, "bzero", 0): lambda v: np.array([got[i][0] for i in range(n.p.e)])}
        if how == "first":
            n.P[2].lie[0, "bzero", 0] = lambda v: -e * (x * x - x)
        f = fork(r, 0)

        def bend(ans):      # the value at 0 through all points becomes 0
            U = {j: a["T"]["body"][n.p.e:] for j, a in ans.items()}
            f.retag(ans, 2, "T", np.append(ans[2]["T"]["body"][:n.p.e], (U[2] - at(U, 0) * pow(lag(ALL, 0)[1], -1, Q)) % Q))
        return f if f.to(3, {2: dict(answers=bend)} if how == "bend" else {}) else None
    return second(n, r, lie)


def candidates(r, i, j):
    """For each row of the honest dealer i, the square less the point at j, if the bit is 0 or 1."""
    held = [r.state(c, 1)["pts"][i]["bit"] for c in r.n.C]
    return [(x * x - x) % Q for b in (0, 1) for x in [at({0: b + 0 * held[0], 2: held[0], 3: held[1]}, j)]]


def unmasked(n, how):
    """The test of bits shows honest bits, with no zero or under many challenges."""
    r, e = signed(n.born("rounded")), n.p.e
    V, eye, rows = r.state(2, 0)["V"], np.eye(e, dtype=np.int64), {j: [] for j in (6, 7)}
    for t in range(34 if how == "joint" else 3):
        n.P[2].lie = {(0, "bit", 0): lambda v: vals(b"", len(v), t) % 2}
        f = fork(r, 0)
        f.to(1), f.step()
        th, gam = f.state(3, 1)["coins U"]
        for j in rows:
            y = f.ans[2][j]["T"]["body"][e:]
            for c in n.C:      # the cheaters know all points of their own polynomials
                pt = lambda k, m: n.P[c].draw(n.rec(c), c, j, V, k, m) + f.back[j][0]["corr"][c][2].get(k, 0)
                x = pt("bit", 46) % Q
                y = (y - kmul(th[c - 1], (comb(gam[c], (x * x - x) % Q) + pt("bzero", e) * (how == "joint")) % Q)) % Q
            if how == "joint":
                co = [kmul(th[i - 1], powers(gam[i], 23)) for i in (1, 4)] + [kmul(th[i - 1], eye) for i in n.good]
            else:
                co = [kmul(th[i - 1], eye) for i in (1, 4)]
            rows[j].append((cat(co).T, y))
    n.P[2].lie = {}
    got = {j: solved(cat([a for a, _ in x]), cat([y for _, y in x])[:, None]) for j, x in rows.items()}
    R = []
    for q, i in enumerate((1, 4)):
        c0, c1 = candidates(r, i, 7)
        if how == "joint":
            if not all(23 * q + k in got[7] for k in range(23)):
                return False
            R.append(number(np.array([got[7][23 * q + k][0] == c1[k] for k in range(23)], np.int64)))
            continue
        if len(got[7]) < 2 * e:
            return False
        pw = powers(gam[i], 23)
        d, y = pw * (c1 - c0)[:, None] % Q, (np.array([got[7][e * q + k][0] for k in range(e)]) - comb(gam[i], c0)) % Q
        sums = lambda lo, hi: ((np.arange(2 ** (hi - lo))[:, None] >> np.arange(hi - lo) & 1) @ d[lo:hi]) % Q
        table = {tuple(x): k for k, x in enumerate(sums(0, 12).tolist())}
        hit = [table[x] + (k << 12) for k, x in enumerate(map(tuple, ((y - sums(12, 23)) % Q).tolist())) if x in table]
        if len(hit) != 1:
            return False
        R.append(hit[0])
    return from_rows(n, with_zeta(r, r.plain(4) + 1 + theirs(r) + np.array(R)))


def equations(n):
    """A count: the rank modulo q of the map from the 23 bits of an honest dealer to the honest points of its test, less the zero."""
    r = upto(n.born("rounded"), n.approve(b"m"), 2)
    pw = powers(r.state(3, 1)["coins U"][1][1], 23)
    return rank(cat([pw * (c1 - c0)[:, None] % Q for j in n.good for c0, c1 in [candidates(r, 1, j)]], 1))


def flips(n):
    """Masks that precede the headers of the bits. A cheater flips its bits, and the first products show the honest ones."""
    r = signed(n.born("rounded"))
    n.P[2].lie = {(0, "bit", 0): lambda v: 1 - v}
    f = fork(r, 0)
    if not f.to(6):
        return False
    a, b = (dealt(r, c)[:, None] >> np.arange(23) & 1 for c in n.C)
    one, four = (r.vals[4][:23] - f.vals[4][:23]) * (2 * a[0] - 1) % Q, (r.vals[6][23:] - f.vals[6][23:]) * (2 * (a[1] ^ b[1]) - 1) % Q
    return from_rows(n, with_zeta(r, r.plain(4) + 1 + theirs(r) + np.array([number(one), number(four)])))


def ones(n, high=(0,)):
    """The cheaters deal the largest values for a slot of the rounding, beside an honest value just under q."""
    n.high = high
    r = signed(n.born("rounded"))

    def lie(t):
        for c in n.C:
            n.P[c].lie = {(38, "bit", 0): lambda v: np.where(np.arange(len(v)) < 23, 1, vals(b"", len(v), t) % 2)}
        f = fork(r, 38)
        return f if f.to(42) else None
    return second(n, r, lie, 3, (0, 1))


def search(ask, lo, hi):
    """For each coefficient the least value in (lo, hi] at which ask gives True."""
    while (hi - lo > 1).any():
        mid = (lo + hi) // 2
        got = ask(mid)
        if got is None:
            return None
        lo, hi = np.where(got, lo, mid), np.where(got, mid, hi)
    return hi


def told(r, k, v, to):
    """A branch on which the plain values of round k end in v."""
    f = fork(r, k - 1)
    return f if f.to(to, {k: dict(values=lambda x: np.append(x[:-len(v)], v % Q))}) else None


def timing(n):
    """Slots of the rounding that precede a false D, with no check between. Their openings show how the low bits moved."""
    r = signed(n.born("rounded"))
    Dv, a = r.plain(4), vals(n.key["rho"], 2)

    def moved(v):
        f = told(r, 4, v, 42)
        return f and centre(8 * n.p.undo(a, (f.plain(42) - r.plain(42)) * pow(16, -1, Q) % Q))
    if (base_ := moved(Dv % 8)) is None:
        return False
    carry = (base_ != 0) * 1
    low = 8 - search(lambda d: moved(Dv + d) != d, zeros(2), zeros(2) + 8)
    t = search(lambda t: moved(8 * t + Dv % 8) == np.where(carry, 0, (low - 1) % 8 - low), zeros(2), zeros(2) + Q // 8)
    first = Q - 8 * t - Dv % 8
    return from_rows(n, with_zeta(r, Dv + 1 + first + (low + carry - Dv - first) % 8))


def redeal(n):
    """A cheater deals other valid bits in round 1 and for the slots of the rounding. If honest values stay while the challenges move, the tests of degree are equations on the honest bits."""
    r, e, A, y = signed(n.born("rounded")), n.p.e, [], []
    names = {c: n.P[c].names(n.rec(c), {}, b"", r.msg, 0) for c in n.C}
    bits = lambda c, st, t: vals(b"", 46, t) % 2 if c == 2 and t is not None else n.P[c].values(names[c], st, n.P[c].when(st))
    for t in range(34):
        n.P[2].lie = {(k, "bit", 0): lambda v: vals(b"", len(v), t) % 2 for k in (0, 38)}
        f = fork(r, 0)
        if not f.to(40):
            return False
        (th, gam), T = f.state(3, 39)["coins"], at({j: x[:e] for j, x in f.pts[40]["T"].items()}, 0)
        for c in n.C:      # the terms of the cheaters
            x, st = n.P[c], f.state(c, 38)
            T = (T - kmul(th[c - 1], (comb(gam[c], bits(c, st, t)) + at({j: x.draw(names[c], c, j, x.when(st), "mask", e) for j in x.fixers(names[c], c, "mask")}, 0)) % Q)) % Q
        A.append(cat([kmul(th[i - 1], powers(gam[i], 23)) for i in (1, 4)] + [kmul(th[i - 1], np.eye(e, dtype=np.int64)) for i in n.good]).T)
        y.append(T)
    got = solved(cat(A), cat(y)[:, None])
    if not all(k in got for k in range(46)):
        return False
    R = number(np.array([got[k][0] for k in range(46)]).reshape(2, 23)) + sum(number(bits(c, r.state(2, 38), None).reshape(-1, 23)) for c in n.C)
    y = n.p.undo(vals(n.key["rho"], 2), ((Q - 1) // 2 - r.plain(42) - R) * pow(16, -1, Q) % Q)
    return from_rows(n, [(row(r.ball(), i), (r.z[i] - y[i]) % Q) for i in (0, 1)])


def digits_(n):
    """E opens on false values of the second D, with no check before it. A search gives the slot."""
    r = signed(n.born("rounded"))
    E = lambda v: (f := told(r, 42, v, 77)) and E_of(f, 77)
    if (low := E(zeros(2))) is None:
        return False
    R = Q - search(lambda v: E(v) != low, zeros(2), zeros(2) + Q)
    y = n.p.undo(vals(n.key["rho"], 2), ((Q - 1) // 2 - r.plain(42) - R) * pow(16, -1, Q) % Q)
    return from_rows(n, [(row(r.ball(), i), (r.z[i] - y[i]) % Q) for i in (0, 1)])


def arcs(n):
    """Verdicts open on false values under the slots of the arcs, with no check before them. A search gives psi."""
    r = signed(n.born("rounded"))
    o, end = r.plain(81)[2:], 8 * (P8 // 2 + n.p.arc) + 9
    out = lambda d: (f := told(r, 81, o + d, 114)) and digits(f.vals[114][1:], 2, 22)[:2] == 0
    if out(zeros(2) + 1) is None:
        return False
    grid = np.array([out(zeros(2) + k * (Q // 6)) for k in range(1, 6)])
    hi = (grid.argmax(0) + 1) * (Q // 6)
    psi, x = end - search(out, hi - Q // 6, hi), n.clear(r.msg)
    return np.array_equal(psi, (x["zeta"] + 8 * (x["z"] - x["y"])) % Q)


def further(n, r, f):
    """The passing attempt counts as rejected on the branch f, and a later one releases."""
    rej = {j: {**r.rej.get(j, {}), r.a: (f.ask(j) or {}).get("rejected")} for j in ALL}
    if not all(x[r.a] for j, x in rej.items()):
        return False
    sig = sign(n, r.msg, rej=rej, first=r.a + 1)[0]
    return sig != r.sig and n.valid(r.msg, r.sig) and n.valid(r.msg, sig)


def verdicts(n, how):
    if how == "fail":
        r = signed(n.born("rounded"))
        f = told(r, 114, zeros(1), 116)
        return f is not None and further(n, r, f)
    want = dict(hints=lambda n, m: (x := n.clear(m))["norms"] and not x["ok"], zero=lambda n, m: True).get(how, lambda n, m: not n.clear(m)["norms"])
    n.zero = (0,) if how == "zero" else ()
    r = Run(n, n.born("rounded").pick(want)[0])
    r.end({114: dict(values=lambda v: np.array([4, 3]))} if how == "pass" else {})
    return hasattr(r, "z") and np.array_equal(r.z, n.clear(r.msg)["z"]) and not n.clear(r.msg)["ok"]


def bent(n):
    """A cheater bends its point of E."""
    r = signed(n.born("rounded"))

    def lie(t):
        f = fork(r, 76)
        return f if f.to(78, {77: dict(answers=lambda a: f.retag(a, 2, "E", (a[2]["E"]["body"] + (t + 1) * pow(lag((1, 2, 3), 0)[1], -1, Q)) % Q))}) else None
    return second(n, r, lie, 4, (0, 1))


def tiny(s): return s is not None and np.abs(centre(s)).max() <= 4


def retake(n):
    """A party takes one record twice. Bits that differ show in its corrections. Where they leave one of the 393 values of a coefficient of c s1, a signature gives an exact equation."""
    rec, x, rows = n.born("rounded").rec(1), Dealer(n, 1), []
    x.expect(b"dealer", ALL, "rounded")
    x.take(link=b"dealer", pub={k: rec[k] for k in ("parties", "form", "rho", "t", "salt")}, share=rec["s1"], k=rec["k"], pairs=rec["pairs"], seed=rec["seed"])
    for t in range(30000):
        m = n.approve(b"message %d" % t)
        x.approve(n.key["kid"], b"", m)
        one, other = (y.ask(kid=n.key["kid"], ctx=b"", msg=m, a=0, start=None, rounds=[], cookie=None, rejections={})["corr"][7]["bit"] for y in (n.P[1], x))
        d = (one - other) * pow(lag((0, 2, 3), 7)[0], -1, Q) % Q
        if not d.any():
            return False
        if not d[3:12].all() or not n.clear(m)["ok"]:
            continue
        r = signed(n, m)
        fit, rest = lambda R: all((R >> i & 1) == (y == 1) for i, y in enumerate(d) if y), int(r.plain(4)[0] + theirs(r)[0])
        left = {u for u in range(-BETA, BETA + 1) for low in range(8) if fit((8 * (int(r.z[0]) - u + P8 // 2) + low - rest) % Q)}
        rows += [(row(r.ball(), 0), u % Q) for u in left if len(left) == 1]
        if full_rank(rows):
            return from_rows(n, rows)


def offcode(n):
    """Two cheaters at one adder move a point each, by e and -e. Squares less points stay, and the points of check 1 show a share of the honest bit."""
    n.born("rounded", (1, 3))
    rows, j, e_, H = [], 7, n.p.e, (2, 4, 5, 6, 7)
    for m in n.pick(count=2):
        r = signed(n, m)
        V, bits = r.state(1, 0)["V"], []
        pt = lambda c, w: (n.P[c].draw(n.rec(c), c, j, V, "bit", w) + r.back[j][0]["corr"][c][2]["bit"]) % Q      # a dealer knows its own points
        a, c = pt(1, 23), pt(3, 46)
        for pos in range(23):
            d, e = int(1 - c[pos] - a[pos]) * pow(j * (j - 2), -1, Q) % Q, int(2 * c[pos] - 1) % Q
            u1, u3 = (np.arange(23) == pos) * 1, (np.arange(46) == pos) * 1
            n.P[1].lie = {(0, "bit"): lambda x: u1 * ((d * x * (x - 2) + e * (x == j)) % Q)}
            n.P[3].lie = {(0, "bit"): lambda x: u3 * (-e * (x == j) % Q), (0, "bit", "from", 1): u1 * (d * 3 % Q)}
            f = fork(r, 0)
            if not f.to(37):
                return False
            L = len(f.state(1, 3)["res"])
            f.step()
            n.P[1].lie, n.P[3].lie, pw = {}, {}, powers(f.state(1)["gamma"], 100)
            lam = lambda g: lag(g, 0)[g.index(j)] if j in g else 0
            gap = lambda lev: (lam(H) - lam(next(g for g, idx in windows(lev, 46, 5) if pos in idx))) % Q
            got = solved(np.stack([pw[pos] * gap(L) % Q, pw[48 + pos] * gap(L + 1) % Q], 1), at({x: f.ans[38][x]["C"]["body"][e_:] for x in H}, 0)[:, None])
            if 0 not in got:
                return False
            bits.append(int(at({j: got[0] * pow(e, -1, Q) % Q, **{x: r.state(x, 1)["pts"][2]["bit"][pos:pos + 1] for x in n.C}}, 0)[0]))
        rows += with_zeta(r, [r.plain(4)[0] + 1 + dealt(r, 1)[0] + dealt(r, 3)[0] + number(np.array(bits))], (0,))
    return from_rows(n, rows)


def lifted(n):
    """A cheater deals again so that D is small, and the coordinator returns D + q."""
    for m in n.born("rounded").pick(count=6):
        r = signed(n, m)
        w = int(dealt(r, 2)[0] + r.plain(4)[0] - 5) % Q
        n.P[2].lie = {(0, "bit", 0): lambda x: np.append(w >> np.arange(23) & 1, x[23:])}
        f = fork(r, 0)
        out = f.end({4: dict(values=lambda x: x + Q * (np.arange(len(x)) == len(x) - 2))})
        n.P[2].lie = {}
        if n.refused:
            return False
        if out != "rejected" and (f.ball() != r.ball()).any():
            hit = [s for sh in (1, -7) if tiny(s := n.p.undo(r.ball() - f.ball(), (r.z - f.z - np.array([sh * INV8, 0])) % Q))]
            return len(hit) == 1 and n.falls(hit[0])


def turned(n):
    """Thresholds for v + R on openings of v - R. Some history releases the response of a failed attempt."""
    r = upto(n, n.born("rounded").pick(lambda n, m: not n.clear(m)["norms"])[0], 38)
    for t in range(5):
        n.P[3].lie = {(38, "bit", 0): lambda v: vals(b"", len(v), t) % 2}
        f = fork(r, 38)
        f.end()
        if hasattr(f, "z"):
            return np.array_equal(f.z, n.clear(r.msg)["z"])


def counted(n):
    """In the clear: one value under the slots of 2^22 histories. On 23 uniform bits the small residues have double weight."""
    s = int(n.rng.integers(Q))
    h = np.bincount((s - n.rng.integers(0, 2 ** 23 if "below q" in n.drop else Q, 2 ** 22)) % Q, minlength=Q)
    c = np.cumsum(cat([h, h[:8191]]))
    e = (int((c[8190:8190 + Q] - cat([[0], c[:Q - 1]])).argmax()) + 8190 - s) % Q
    return min(e, Q - e) < 16


def versions(n):
    """Two versions start from one history, so an honest value covers two nonces. Differences of D are equations on k."""
    r, A, y = signed(n.born("rounded")), [], []
    g = g_(r)
    for m in n.pick(lambda n, m: True, 3):
        got = []
        for code in (ONE, TWO):
            [setattr(x, "code", code) for x in n.P.values()]
            s = upto(n, m, 4)
            got.append((g_(s), s.plain(4) + theirs(s)))
        A, y = A + list(got[0][0] - got[1][0]), y + list(got[0][1] - got[1][1])
    k = solved(np.array(A) % Q, np.array(y)[:, None] % Q)
    return len(k) == 4 and from_rows(n, with_zeta(r, g @ np.array([k[i][0] for i in range(4)]) % Q))
