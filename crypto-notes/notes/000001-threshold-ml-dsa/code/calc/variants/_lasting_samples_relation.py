"""The relation of a score at degree 4 (proofs/glaze-lasting-samples.md, section 6) and QuickSilver's check on ideal keys over the field with P^5 elements."""
import _lasting_late as late
from _glaze_groups import *
import _glaze_joined as joined

ALL = ROWS + joined.NARROWER + joined.ROWS
LO, HI = table("LOW"), table("HIGH")
ROWS_G, S_G, G_G, BIG, REACH, DMAX, RX = 59, 32, 14, 2, 1.1, 9, 7651
SIGMA, NA, NA_TOP, DEGREE, LANES = G_G * S_G * RX, 1200000, 450475, 4, 5
plain = lambda n: [4 ** i for i in range(n)]


def free(top):
    """Weights of the digits and of the free bit for the range [0, top]."""
    n = next(n for n in range(1, 40) if 2 * 4 ** n > top)
    w = min(4 ** (n - 1), (top - 4 ** (n - 1) + 1) // 3)
    return plain(n - 1) + [w], top - 4 ** (n - 1) + 1 - 3 * w


def ranges(r):
    """name: weights of digits, offset, weight of a free bit or None."""
    return dict(gap=(plain(3), 0, None), kgap=(free(31)[0], 0, free(31)[1]), low=(plain(7), 0, None), high=(plain(4), 0, None), x=(plain(8), 0, None), xx=(plain(8), 0, None),
                na=(plain(10) + [NA_TOP], -NA, None), ea=(plain(8), -2 ** 15, None), nb=(plain(8), -2 ** 15, None), n0=(plain(10), -2 ** 19, None), slack=(free(2 * r.slack)[0], -r.slack, free(2 * r.slack)[1]))


def counts(r):
    """Listed values in the leaf, before the matrix and after it, and handed masks."""
    return 257 + 128 + 10 + 5, ROWS_G + 1 + 6, 6 + sum(len(w) for w, _, _ in ranges(r).values()), LANES + LANES * (DEGREE - 1)


def spell(v, spec):
    """Digits by the greedy rule. A value outside the range leaves its rest in the lowest digit."""
    w, off, bit = spec
    v -= off
    if bit and v > 3 * sum(w):
        v -= bit
    out = [0] * len(w)
    for i in range(len(w) - 1, 0, -1):
        out[i] = min(3, max(0, -(-(v - 3 * sum(w[:i])) // w[i])))
        v -= out[i] * w[i]
    out[0] = v
    return out


def greedy(v, n):
    out = []
    for _ in range(n):
        out.append(math.isqrt(max(v, 0)))
        v -= out[-1] ** 2
    return out, v


# ---- the field: arrays whose last axis holds five residues, with X^5 = 2
def pile(parts):
    out = np.empty(np.shape(parts[0]) + (5,), object)
    for i, x in enumerate(parts):
        out[..., i] = x
    return out


def kmul(a, b):
    c = [0] * 9
    for i in range(5):
        for j in range(5):
            c[i + j] = c[i + j] + a[..., i] * b[..., j]
    return pile([(c[i] + (2 * c[i + 5] if i < 4 else 0)) % P for i in range(5)])


def embed(x):
    x = np.vectorize(lambda t: int(t) % P, otypes=[object])(np.array(x, object))
    return pile([x, 0, 0, 0, 0])


def apply(m, v):
    """A small integer matrix on a vector of field elements."""
    lo, hi = (v & (2 ** 22 - 1)).astype(np.int64), (v >> 22).astype(np.int64)
    return ((m @ lo).astype(object) + ((m @ hi).astype(object) << 22)) % P


class Term:
    """A value of keys with its degree. Sums are made homogeneous by powers of the digit."""
    power = None

    def __init__(a, v, d=1): a.v, a.d = v, d
    def lift(a, d): return a.v if d == a.d else kmul(a.v, Term.power[d - a.d])
    def __add__(a, b):
        b = b if isinstance(b, Term) else Term(embed(b), 0)
        return Term((a.lift(max(a.d, b.d)) + b.lift(max(a.d, b.d))) % P, max(a.d, b.d))
    def __mul__(a, b): return Term(kmul(a.v, b.v), a.d + b.d) if isinstance(b, Term) else Term(a.v * (b % P) % P, a.d)
    def __sub__(a, b): return a + (b * -1 if isinstance(b, Term) else -np.array(b, object))
    def __getitem__(a, i): return Term(a.v[i], a.d)
    def total(a): return Term(a.v.sum(0) % P, a.d)
    def by(a, m): return Term(apply(m, a.v), a.d)


def lookup(values, b, joins):
    """The polynomial in five bits with these 32 values. joins holds committed products of bits 0, 1 and of bits 2, 3."""
    c = list(values)
    for i in range(5):
        c = [c[t] - c[t ^ 1 << i] if t >> i & 1 else c[t] for t in range(32)]
    out = Term(embed(0), 0)
    for t in range(32):
        m, left = Term(embed(c[t]), 0), t
        for n, p in enumerate(joins):
            if left >> 2 * n & 3 == 3:
                m, left = m * p, left & ~(3 << 2 * n)
        for i in range(5):
            m = m * b[i] if left >> i & 1 else m
        out = out + m
    return out


def tables(s1, s2, ends):
    return [0 if (j + s1) % 32 == 31 else ends[(j + s1) % 32] for j in range(32)], [ends[31 + (j + s2) % 32] for j in range(32)]


def turn(c):
    """The matrix that takes the 128 free coefficients of kappa to kappa c."""
    full = np.zeros((256, 128), np.int64)
    full[np.arange(128), np.arange(128)] = 1
    full[256 - np.arange(1, 128), np.arange(1, 128)] = -1
    i, j = np.indices((256, 256))
    return np.where(i >= j, c[(i - j) % 256], -c[(i - j) % 256]) @ full


def constraints(k, st, drop=()):
    """All constraints as named terms. k maps names of values to terms, and st holds the public values."""
    r, spec, out = st["row"], st["spec"], []
    add = lambda name, t: out.append(t) if name not in drop else None
    val = lambda n: Term((k[n].v * np.array(spec[n][0], object)[:, None]).sum(0) % P, 1) + spec[n][1]
    fit = lambda n, t: t * (t - spec[n][2]) if spec[n][2] is not None else t
    m0, _, b = r.derived
    for n in spec:
        add("digits of " + n, k[n] * (k[n] - 1) * (k[n] - 2) * (k[n] - 3))
    for n in ("bits", "beta"):
        add(n, k[n] * (k[n] - 1))
    add("sign", k["e"] * k["e"] - 1)
    a, kap, g, j, jj = k["a"], k["kappa"], k["g"], k["bits"][:5], k["bits"][5:]
    add("joins", k["joins"] - Term(np.stack([(x * y).v for x, y in ((j[0], j[1]), (jj[0], jj[1]), (jj[2], jj[3]))]), 2))
    add("top", k["top"][0] - lookup([int((t + st["shift"][0]) % 32 == 31) for t in range(32)], j, [k["joins"][0]]))
    end = lambda e: (lambda t: lookup(t[0], j, [k["joins"][0]]) + k["top"][0] * lookup(t[1], jj, [k["joins"][1], k["joins"][2]]))(tables(*st["shift"], e))
    rad = k["r"][0]
    add("low", rad - end(LO) - val("low"))
    add("high", end(HI) - rad - g[5] * g[5] - val("high"))
    add("norm of a", (a * a).total() + (g[:2] * g[:2]).total() + val("gap") - NORM ** 2)
    add("norm of kappa", fit("kgap", ((kap * kap).total() * 2 - kap[0] * kap[0] + (g[2:5] * g[2:5]).total() + val("kgap") - b * b // r.fmt.tau) * -1))
    u, pad = kap.by(st["turn"]), val("x") + val("xx") + k["beta"][0]
    add("pad", (u * u).total() + pad * pad + val("x") * 2 + k["beta"][0] - b * b)
    key = Term(np.concatenate([u.v, pad.v[None]]), 1)
    add("first cut", (key * a.by(st["o1"])).total() - val("na") * 2 ** 16 - val("ea"))
    add("second cut", (key * a.by(st["o2"])).total() - val("nb") * 2 ** 20 - val("n0") + val("ea") * 16)
    add("score", fit("slack", rad * (val("na") + val("nb")) * m0 + rad * rad * r.m1 - k["E"][0] - val("slack") + (st["o"] - st["c_t"])))
    add("link", k["mu"] + Term(k["E"].v * np.array(st["lam"], object)[:, None] % P, 1) - st["l"])
    x = Term(np.concatenate([a.v, kap.v, g.v]), 1).by(st["G"])
    add("test", k["y"] + Term(kmul(x.v, k["e"].v), 2) - st["z"])
    return out


def weigh(keys, digit, st, chi, drop):
    Term.power = [embed(1)]
    for _ in range(DEGREE):
        Term.power.append(kmul(Term.power[-1], digit))
    terms = np.concatenate([t.lift(DEGREE).reshape(-1, 5) for t in constraints({n: Term(v) for n, v in keys.items()}, st, drop)])
    return kmul(terms, chi[:len(terms)]).sum(0) % P


def prove(w, tags, st, chi, mm, mu, drop=()):
    """The coefficients U_0 to U_3. tags maps names to joined tags, and (mm, mu) are the tags and values of three masks in the field. The top coefficient is dropped."""
    at = lambda x: {n: (tags[n] + kmul(embed(w[n]), x)) % P for n in w}
    coef = [0] * (DEGREE + 1)
    for i in range(DEGREE + 1):
        y, poly, den = weigh(at(embed(i)), embed(i), st, chi, drop), [1], 1
        for t in set(range(DEGREE + 1)) - {i}:
            poly, den = [(p - t * q) % P for p, q in zip([0] + poly, poly + [0])], den * (i - t)
        coef = [(c + y * p * pow(den, -1, P)) % P for c, p in zip(coef, poly)]
    return [(coef[e] + (mm[e] if e < 3 else 0) + (mu[e - 1] if e else 0)) % P for e in range(DEGREE)]


def solve(keys, digit, st, chi, masks, sent, drop=()):
    """The value of U_0 that the verifier solves from its keys, the keys of the three masks and U_1 to U_3."""
    left, pw = weigh(keys, digit, st, chi, drop), Term.power
    return (left + sum(kmul(masks[s], pw[s]) - kmul(sent[s], pw[s + 1]) for s in range(3))) % P


short = lambda z: sum(int(t) ** 2 for t in z) <= REACH ** 2 * SIGMA ** 2 * ROWS_G
Z_BITS = int(4 * SIGMA).bit_length() + 1  # an honest entry is at most 4 sigma
in_width = lambda z: all(-2 ** (Z_BITS - 1) <= int(t) < 2 ** (Z_BITS - 1) for t in z)


def accepted(w, st, rng, drop=()):
    """One run of the check on dealt tags, with the tests on the width and on the length of z."""
    draw = lambda *s: rng.integers(0, P, s + (5,)).astype(object)
    tags, chi, digit, mm, mu = {n: draw(len(v)) for n, v in w.items()}, draw(400), draw(), draw(3), draw(3)
    u = prove(w, tags, st, chi, mm, mu, drop)
    keys = {n: (tags[n] + kmul(embed(w[n]), digit)) % P for n in w}
    return bool(("width of z" in drop or in_width(st["z"])) and ("bound on z" in drop or short(st["z"])) and (solve(keys, digit, st, chi, (mm + kmul(mu, digit)) % P, u[1:], drop) == u[0]).all())


# ---- witnesses
COS = np.cos(np.pi * np.outer(4 * np.arange(128) + 1, np.arange(128)) / 256)
centred = lambda x: [(int(t) + P // 2) % P - P // 2 for t in x]
over = lambda x, d: [int(t) * pow(d, -1, P) % P for t in x]


def scene(r, rng):
    """A key's kappa that meets (K3), a challenge, a direction, a rotation with its coins and a radius."""
    m0, s, b = r.derived
    while True:
        shape = r.fmt.l + r.fmt.k
        values = np.sqrt(rng.gamma(shape, 1 / shape, 128))
        square = values ** 2
        values *= 0.995 * b / sqrt(r.fmt.tau * square.mean() + r.fmt.spread * square.std())
        kappa = np.rint(values @ COS / 128).astype(np.int64)
        c = np.zeros(256, np.int64)
        c[rng.choice(256, r.fmt.tau, replace=False)] = rng.choice([-1, 1], r.fmt.tau)
        a = rng.standard_normal(257)
        a = np.rint(4096 * a / np.linalg.norm(a)).astype(np.int64)
        if ((turn(c) @ kappa) ** 2).sum() <= b * b and (a * a).sum() <= NORM ** 2:
            break
    q, t = np.linalg.qr(rng.standard_normal((257, 257)))
    o = np.floor(q * np.sign(np.diag(t)) * 2 ** 13 + rng.random((257, 257))).astype(np.int64)
    o1 = (o + rng.integers(0, 16, o.shape)) // 16
    j, shift = rng.integers(0, 32, 2), rng.integers(0, 32, 2)
    return dict(row=r, spec=ranges(r), kappa=kappa, c=c, turn=turn(c), a=a, o1=o1, o2=o - 16 * o1, j=[int(x) for x in j], shift=[int(x) for x in shift],
                c_t=round(constant(r.big_b, r.wide) / UNIT), lam=[int(x) for x in rng.integers(0, P, 4)])


def shell(st):
    s = (st["j"][0] + st["shift"][0]) % 32
    return s if s < 31 else 31 + (st["j"][1] + st["shift"][1]) % 32


def witness(st, rng, d=1, granted=False, **set_):
    """The witness for a and kappa over the denominator d. set_ overrides values before they are spelled. With granted, rows of the matrix are drawn until they are short on the vector."""
    r, (m0, _, b), get = st["row"], st["row"].derived, lambda n, v: set_.get(n, v)
    a, kappa, dd = [int(x) for x in st["a"]], [int(x) for x in st["kappa"]], d * d
    u = [int(x) for x in st["turn"].astype(object) @ np.array(kappa, object)]
    red = lambda x: centred([x * pow(dd, -1, P)])[0]
    room = red(dd * b * b - sum(t * t for t in u))
    pad = get("pad", math.isqrt(max(room, 0)))
    x = room - pad * pad
    beta = get("beta", lambda x, pad: x % 2)(x, pad)
    key, ao = np.array(u + [d * pad], object), np.array(a, object)
    first, second = red(key @ (st["o1"].astype(object) @ ao)), red(key @ (st["o2"].astype(object) @ ao))
    na = (first + 2 ** 15) >> 16
    n1 = get("n1", lambda t: t)((16 * first + second + 2 ** 19) >> 20)
    na = n1 if get("onto", False) else na
    s = shell(st)
    rad = get("r", int(rng.integers(LO[s], HI[s] + 1)))
    g1, gap = get("gap", greedy(NORM ** 2 - sum(t * t for t in a), 2) if d == 1 else None)
    g2, kgap = get("kgap", greedy(b * b // r.fmt.tau - 2 * sum(t * t for t in kappa) + kappa[0] ** 2, 3) if d == 1 else None)
    g3, high = get("last", greedy(get("hi", HI[s]) - rad, 1))
    bits = get("bits", [j >> i & 1 for j in st["j"] for i in range(5)])
    slack = get("slack", int(rng.integers(-r.slack // 4, r.slack // 4)))
    vals = dict(gap=gap, kgap=kgap, low=rad - get("lo", LO[s]), high=high, x=(x - beta) // 2, xx=pad - (x - beta) // 2 - beta, na=na, ea=first - (na << 16), nb=n1 - na, n0=16 * first + second - (n1 << 20), slack=slack)
    w = {n: spell(v, st["spec"][n]) for n, v in vals.items()}
    w.update(a=over(a, d), kappa=over(kappa, d), g=over(g1 + g2 + [d * g3[0]], d), bits=bits, beta=[beta], r=[rad], top=[get("top", int(s >= 31))],
             joins=get("joins", [bits[0] * bits[1], bits[5] * bits[6], bits[7] * bits[8]]), E=[int(rng.integers(0, P))], mu=[int(t) for t in rng.integers(0, P, 4)])
    w.update({n: set_[n] for n in ("E", "mu") if n in set_})
    slack = centred([set_["o"] - w["E"][0] - st["c_t"] + m0 * rad * n1 + r.m1 * rad * rad])[0] if "o" in set_ else slack
    w["slack"] = spell(slack, st["spec"]["slack"])
    st["o"] = (w["E"][0] + st["c_t"] - m0 * rad * n1 - r.m1 * rad * rad + slack) % P
    st["l"] = [(t + l * w["E"][0] + get("link", 0)) % P for t, l in zip(w["mu"], st["lam"])]
    vec = np.array(w["a"] + w["kappa"] + w["g"], object)
    draw = lambda n: np.rint(S_G * rng.standard_normal((n, 391))).astype(np.int64)
    matrix = set_.get("matrix")  # a function of y and the sign that gives the matrix, for runs that hash it
    trials = 0
    while True:
        trials += 1
        y = np.array([int(t) for t in np.rint(SIGMA * (0.5 if granted or set_.get("cheat") else 1) * rng.standard_normal(ROWS_G))], object)
        w["e"] = [get("e", int(rng.choice([-1, 1])))]
        st["G"] = matrix(y, w) if matrix else draw(ROWS_G)
        st["G"][:, st.get("untested", [])] = 0
        v = np.array(centred(st["G"].astype(object) @ vec), object)
        while granted and (abs(v) > SIGMA // 2).any():
            bad = np.flatnonzero(abs(v) > SIGMA // 2)
            st["G"][bad] = draw(len(bad))
            v[bad] = centred(st["G"][bad].astype(object) @ vec)
        z = np.array(centred(y + w["e"][0] * v), object)
        zf, vf = z.astype(float) / SIGMA, v.astype(float) / SIGMA
        fits = zf @ zf <= REACH ** 2 * ROWS_G and abs(zf).max() <= 4
        if set_.get("cheat") or granted or fits and rng.random() < exp(vf @ vf / 2) / math.cosh(zf @ vf) / BIG:
            break
    st["z"], w["y"] = list(z), list(y)
    return w, dict(n1=n1, first=first, second=second, trials=trials, length=sqrt(sum(t * t for t in u)) / d)
