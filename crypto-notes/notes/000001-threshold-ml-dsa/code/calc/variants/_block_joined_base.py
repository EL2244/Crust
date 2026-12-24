"""Arithmetic, lines at a small grid, the three programs and the ideal engine of block_joined_inputs.py (proofs/block-sessions.md, Tables A and B)."""
from _block_centred import FILTER, H, Key, LENGTH, LINES, Net, P, Party, Q, ROOM, ROWS, Refused, centre, controls, copy, cover, ext, flow, framed, functools, gen, made, make, np, rd, rising, step, words
from _inputs_kit import wire, xor
from _moulin_pick import Matrix, expand_a, hashlib, pack, power2round, rotations

NA, SMALL, LARGE, Q1 = 4, 3, 5, 2**60 - 93                                      # 4 attempts stand for 238, 3 and 5 signers for 40 and 128, and Q1 for the modulus of products
PRIME, LEVELS, WAYS, NL, OWN, WT = 53, 8, 5, 11280, (40, 290), (290, 290, 290, 292)
DIM, NK = 2816, 5895


def mul(a, b):
    a, b = np.asarray(a, np.int64) % P, np.asarray(b, np.int64) % P
    r = a * b - (a * (b * (1. / P))).astype(np.int64) * P
    return r + P * (r < 0) - P * (r >= P)


def power(a, e):
    out = np.ones_like(a)
    for bit in bin(e)[2:]:
        out = mul(out, out)
        out = mul(out, a) if bit == "1" else out
    return out


def fmul(x, y):
    m = lambda i, j: mul(np.asarray(x)[..., i], np.asarray(y)[..., j])
    return np.stack([m(0, 0) + 7 * (m(1, 2) + m(2, 1)), m(0, 1) + m(1, 0) + 7 * m(2, 2), m(0, 2) + m(1, 1) + m(2, 0)], -1) % P


dot = lambda a, b: int(mul(a, b).astype(object).sum() % P)
limbs = lambda x: [(x >> s & 32767).astype(float) for s in (0, 15, 30)]
join = lambda parts: sum(mul(np.rint(x).astype(np.int64), 2**(15 * k)) for k, x in parts) % P
RT, Y = pow(7, (P - 1) // 512, P), np.eye(3, dtype=np.int64)
FORE = limbs(np.array([[pow(RT, (2 * k + 1) * i, P) for k in range(256)] for i in range(256)], np.int64))
BACK = limbs(np.array([[pow(RT, -(2 * k + 1) * i % 512, P) * pow(256, -1, P) % P for i in range(256)] for k in range(256)], np.int64))
turn = lambda x, M: join((i + j, a @ m) for i, a in enumerate(limbs(np.reshape(x % P, (-1, 256)))) for j, m in enumerate(M)).reshape(np.shape(x))
ntt, intt = (lambda x: turn(x, FORE)), (lambda x: turn(x, BACK))
flip = lambda x: np.reshape(x, (-1, 256))[:, ::-1].ravel()

ODD, GEN = (P - 1) >> 17, pow(7, (P - 1) >> 17, P)
TABLE = np.ones(2**17, np.int64)
for _k in range(17):
    TABLE[2**_k:2**(_k + 1)] = mul(TABLE[:2**_k], pow(GEN, 2**_k, P))
ORDER = np.argsort(TABLE)


@functools.lru_cache(4)
def roots(raw):
    """One over the root below P/2, and 0 for a value that is zero or no square."""
    a = np.frombuffer(raw, np.int64)
    w = power(a, ODD // 2)
    e = ORDER[np.minimum(np.searchsorted(TABLE[ORDER], mul(a, mul(w, w))), 2**17 - 1)]
    y = mul(w, TABLE[-(e // 2) % 2**17])
    return np.where((a == 0) | (e % 2 == 1), 0, np.where(mul(a, y) > P // 2, P - y, y))


CHI = -np.ones(NL - 1)
CHI[np.arange(NL - 1) ** 2 % (NL - 1)], CHI[0] = 1, 0
KERNEL = np.zeros(2**15)
KERNEL[np.arange(2 - NL, NL - 1)] = CHI[-np.arange(2 - NL, NL - 1) % (NL - 1)]
KERNEL = np.fft.rfft(KERNEL)


def mix(en):
    """Paley's matrix of order NL times en, modulo P."""
    rest = join((k, np.fft.irfft(np.fft.rfft(x, 2**15) * KERNEL)[:NL - 1]) for k, x in enumerate(limbs(en[1:])))
    return np.r_[en.sum(), rest + en[1:] - en[0]] % P


_l, _m = np.arange(NL), np.arange(LEVELS)[:, None]
WAY, I0, J0 = _l // PRIME**2, _l // PRIME % PRIME, _l % PRIME
POINT = (PRIME * _m + (I0 + WAY * _m) % PRIME) * PRIME + (J0 + WAY**2 * _m) % PRIME
NP, WIDE = LEVELS * PRIME**2, -(-PRIME // 8)
VAR = NL * (OWN[0]**2 + 4) * (OWN[1]**2 + sum(w * w for w in WT)) // 16


@functools.lru_cache(8)
def signs(sid, total, ways=True):
    """The public signs, by level and line, from the streams (64 + a, 0) of toss 1."""
    raw = np.array([np.frombuffer(flow(LEVELS * PRIME * WIDE, "toss", sid, 1, total, 64 + a * ways, 0), np.uint8) for a in range(WAYS)])
    return 1 - 2 * (raw[WAY, WIDE * (PRIME * _m + I0) + J0 // 8] >> J0 % 8 & 1).astype(np.int64)


def nonce(pt, l1, l2, out, pub):
    """The definition, over the integers."""
    x = pub * pt[POINT]
    en = (OWN[0] * l1 + x[:4].sum(0)) * (OWN[1] * l2 + np.array(WT) @ x[4:]) // 4
    return out * centre(mix(en % P), P)[:len(out)]


class Pub(Key):
    """A public key. The judge alone sets s1."""

    def __init__(K, rho, t):
        K.a, K.rho, K.t = expand_a(rho), rho, t
        K.A, K.t1 = Matrix(K.a), power2round(t)[0]
        K.pk = rho + pack(K.t1, 10)
        K.column = np.concatenate([rotations(centre(K.a[r, 0], Q)) for r in range(6)])
        K.second = np.concatenate([rotations(K.a[r, 1]) for r in range(6)]).T[:16]
        K.plain = np.eye(256, dtype=np.int64)[0], np.zeros(256, np.int64)

    def bare(K, x, row):
        """Step 2 of Lift with no dither, and its rounded image."""
        y = centre(-mul(Q, mul((P - 1) // (2 * Q * K.scales(row)), x)), P) % Q
        return y[:1280], rd((K.A.times(y[:1280]) + y[1280:]) % Q)

    def pick(K, mu, W, pub, file, **how):
        w = (K.unpack(W) + pub) % 2**14
        return K.chosen(mu, (w[0::2] + (w[1::2] << 21)).tobytes(), file, **how)


public = functools.lru_cache(8)(lambda rho, t: Pub(rho, np.frombuffer(t, np.int64)))


def factors(K, x, row, d):
    """The public factors of v on the masks of a test row, and its constant."""
    c, g = mul(flip(ntt(x["c"])), -12 * pow(256, -1, P)), mul(x["form"][256:], row["g1"] ** 2)
    return np.r_[mul(np.tile(c, 11), mul(K.scales(row), flip(ntt(d[:DIM])))), c, g, 1], dot(g, d[DIM:DIM + 128])


@functools.lru_cache(None)
def layout(kind, sets):
    """Places of random values, and of hidden values after them. Row 0 has two sets of copies, and the other rows one."""
    keys = (("m", (982, 3)), ("mk", (3,)), ("mm", (982, 3)), ("kD", (982, 3)), ("km", (982, 6)))
    made = (("Pm", (982, 3, 3)), ("Pk", (982, 9, 3)))
    if kind == 1:
        cells, made = (("chi", (3,)), ("R", (NK,)), ("sd", (4,))), (("s", (982, 3)), ("cs", (982, 3)))
    elif kind == 3:
        cells = keys + (("cv", (1280,)),)
    else:
        cells = keys + (("copy", (sets, DIM)), ("tD", (NA, 3)), ("tm", (NA, 3201)), ("wD", (NA, 256, 3)), ("mw", (NA, 768)), ("rD", (NA, 429, 3)), ("rm", (NA, 429)), ("cD", (NA, 3)),
                        ("cm", (NA, 120)), ("left", (NL,)), ("right", (NL,)), ("by", (NA * DIM,)), ("src", (NP + 2 * NL + NA * DIM,)))
        made += (("lr", (NL,)), ("ob", (NA * DIM,)), ("ct", (NA, DIM)), ("Pt", (NA, 3201, 3)), ("Pw", (NA, 768, 3)), ("Pr", (NA, 429, 3)), ("Pc", (NA, 120, 3)),
                 ("er", (NA, 2)), ("bit", (NA, 2)), ("cell", (NA, 2, 120)), ("sq", (NP + 2 * NL + NA * DIM,)))
    return cells, made, (NP + 2 * NL + NA * DIM) * (kind == 5)


def cut(x, names):
    out, at = {}, 0
    for k, shape in names:
        out[k], at = x[at:at + int(np.prod(shape))].reshape(shape), at + int(np.prod(shape))
    return out


size = lambda names: sum(int(np.prod(s)) for _, s in names)
serves = lambda sets: np.arange(NA) * sets // NA
OUT = slice(NP + 2 * NL, None)


def hidden(kind, sets, x, g, voids):
    """What the ideal engine makes from the totals x: products of fixed pairs, and the values of the gadgets that the toy does not play."""
    c, rows = cut(x, layout(kind, sets)[0]), lambda m, D: mul(m[..., None], D)
    if kind == 1:
        s = g.integers(-4, 5, DIM)
        auto = [rotations(a).T @ a for a in s.reshape(11, 256)]
        s = np.r_[s, (sum(auto[:5]) + 16 * sum(auto[5:]))[:128], 0, 0].reshape(982, 3) % P
        return np.r_[s.ravel(), fmul(c["chi"], s).ravel()], dict(s=s.ravel())
    out = [rows(c["m"], c["mk"]), rows(np.c_[c["m"], c["km"]], c["kD"][:, None])]
    if kind == 3:
        return np.concatenate([v.ravel() for v in out]), {}
    E = np.array([Key.noise(None, g, ROWS[0]) for _ in range(NA)])
    r = np.where(g.random((NA, 2)) < voids, g.integers(P, 120 << 37, (NA, 2)), g.integers(0, 2**44, (NA, 2)))
    out += [mul(c["left"], c["right"]), mul(c["src"][OUT], c["by"]), mul(c["copy"][serves(sets)], c["tm"][:, :DIM]), rows(c["tm"], c["tD"][:, None]), rows(c["mw"], np.repeat(c["wD"], 3, 1)),
            rows(c["rm"], c["rD"]), rows(c["cm"], c["cD"][:, None]), (E[:, None] + r) % P, r < P, (r >> 37)[..., None] == np.arange(120), mul(c["src"], c["src"])]
    return np.concatenate([np.ravel(v).astype(np.int64) for v in out]), dict(E=E, r=r)


class Program:
    """The formulas of one session on one list of shares. pub holds what is public, and got the opened sums by entry of the engine's Table 6. one marks the party that adds constants."""
    ROUNDS = {1: [(27,)], 3: [(6, 9), (17,)], 5: [(9, 11, 12, 13), (17, 18), (19,), (20, 23), (25,)]}

    def __init__(p, kind, sets, cells, made, one): p.sets, p.one, p.v = sets, one, cut(cells, layout(kind, sets)[0]) | cut(made, layout(kind, sets)[1])
    def sign(p, pub, at): return mul(p.v["src"][at], pub["inv"][at])
    def times(p, z, a, b, ta, tb): return (z + mul(a, tb) + mul(b, ta) + p.one * mul(ta, tb)) % P

    def entry(p, e, pub, got):
        v = p.v
        if e == 27:
            x = np.r_[v["s"].ravel(), v["chi"], v["cs"].ravel()] - v["R"]
        elif e == 6:
            x = v["m"].ravel()[:1280] - v["cv"]
        elif e == 9:
            x = v["mk"] - v["km"][:, :3]
        elif e == 17:
            x = sum(fmul(Y[l], v["Pm"][:, l]) for l in range(3)) - v["mm"] - v["km"][:, 3:]
        elif e == 11:
            x = flip(ntt(v["m"].ravel()[:DIM])) - v["copy"]
        elif e == 12:
            t = mul(p.sign(pub, slice(NP))[POINT], pub["signs"])
            short = mul(OWN[0] * p.sign(pub, slice(NP, NP + NL)) + t[:4].sum(0), pow(4, -1, P))
            x = np.c_[short - v["left"], OWN[1] * p.sign(pub, slice(NP + NL, NP + 2 * NL)) + np.array(WT) @ t[4:] - v["right"]]
        elif e == 13:
            x = np.r_[(v["m"].ravel()[DIM:DIM + 128] - v["tm"][:, 3072:3200]).ravel(), np.ravel([ext(r[:3])[3:] - r[3:] for r in v["rm"]])]
        elif e == 18:
            x = mix(p.times(v["lr"], v["left"], v["right"], got[12][0::2], got[12][1::2]))[:NA * DIM] - v["by"]
        elif e == 19:
            x = ntt(p.nonces(pub, got)) - v["tm"][:, :DIM]
        elif e == 20:
            z = p.times(v["ct"], v["copy"][serves(p.sets)], v["tm"][:, :DIM], got[11].reshape(-1, DIM)[serves(p.sets)], got[19].reshape(NA, DIM))
            x = mul(z, Key.scales(None, pub["row"])).reshape(NA, 11, 256).sum(1) - v["tm"][:, DIM:3072]
        elif e == 23:
            x = v["bit"]
        else:
            x = np.r_[[v["er"][a, k] - v["tm"][a, 3200] for a, k in pub["use"].items()], np.ravel([v["cell"][a, k] - v["cm"][a] for a, k in pub["use"].items()])]
        return np.ravel(x).astype(np.int64) % P

    def nonces(p, pub, got): return mul(mul(p.v["src"][OUT], got[18]) + p.v["ob"], pub["inv"][OUT]).reshape(NA, DIM)[pub["slices"]]

    def kept(p, kind, pub, got):
        """What a party keeps at the pass: masks, and for each row its key and the products with what the masks carry."""
        v, row = p.v, lambda M, t, D: (M + mul(t[..., None], D)) % P
        if kind == 1:
            return dict(s1=v["s"].ravel()[:1280].copy(), sd=v["sd"].copy())
        out = dict(M=np.r_[v["m"].ravel(), v["mk"], v["mm"].ravel()], kD=v["kD"].copy(), Mk=row(v["Pk"], np.c_[np.zeros((982, 3), np.int64), got[9].reshape(982, 3), got[17].reshape(982, 3)], v["kD"][:, None]), A={})
        if kind == 3:
            out["s1"] = (v["cv"] + p.one * got[6]) % P                          # one tied mask stands for the first conversion row
        for n, a in enumerate(pub.get("use", ())):
            tie = np.r_[got[19].reshape(NA, DIM)[a], got[20].reshape(NA, 256)[a], got[13][128 * a:128 * a + 128], got[25][n]]
            tr, tc = np.r_[0, 0, 0, got[13][128 * NA + 426 * a:][:426]], got[25][len(pub["use"]) + 120 * n:][:120]
            out["A"][a] = dict(x=intt(v["tm"][a, :DIM]), xpub=intt(tie[:DIM]), test=(v["tm"][a] + p.one * tie) % P, Mt=row(v["Pt"][a], tie, v["tD"][a]), D=v["tD"][a].copy(), mw=v["mw"][a].copy(), Mw=v["Pw"][a].copy(),
                               Dw=v["wD"][a].copy(), phi=v["rm"][a, :3].copy(), Mr=row(v["Pr"][a], tr, v["rD"][a]), Dr=v["rD"][a].copy(), Mc=row(v["Pc"][a], tc, v["cD"][a]), Dc=v["cD"][a].copy())
        return out


class Met(set):
    """The rules that a run met, but for those whose rows stand in the other script."""

    def __init__(m, aside): m.aside = aside
    def add(m, rule): rule in m.aside or super().add(rule)


class World(Net):
    """The ideal engine and the judge's notes. An upload is a name for a party's random values. The adversary may read one, and each check on it then fails.
    An honest upload serves its own session only, since a term on it needs its secret. form is the form of Multiply where a play names none."""
    ASIDE = ()

    def __init__(n, seed=0, drop=(), form="u"):
        super().__init__(seed, drop)
        n.met, n.form, n.loose = Met(n.ASIDE), form, False
        n.uploads, n.read, n.ready, n.made, n.checked, n.truth, n.voids = {}, set(), set(), {}, {}, {}, 0.

    def upload(n, cells, mask, honest, sid=None):
        name = H("upload", cells, mask)
        n.uploads[name] = cells.copy(), mask.copy(), honest, sid
        return name

    def spoil(n, name): n.read.add(name); return n.uploads[name][0].copy()

    def run(n, kind, sets, ct):
        """Totals, hidden values, and hidden values less all masks."""
        if (kind, sets, ct) not in n.made:
            x, mask = (sum(n.uploads[h][k] for h in ct) % P for k in (0, 1))
            z, note = hidden(kind, sets, x, gen("engine", ct, x), n.voids)
            n.made = dict(list(n.made.items())[-5:]) | {(kind, sets, ct): (x, z, (z - mask) % P, note)}
        return n.made[kind, sets, ct]

    def fits(n, kind, sets, ct, sid):
        return all(h in n.uploads and len(n.uploads[h][0]) == size(layout(kind, sets)[0]) and (n.loose or not n.uploads[h][2] or n.uploads[h][3] == sid) for h in ct) and len(ct) > 0

    def decode(n, kind, sets, ct):
        """Multiply without carries: what the coordinator reads once each honest party in ct has multiplied on ct."""
        return n.run(kind, sets, ct)[2] if all(not n.uploads[h][2] or (h, ct) in n.ready for h in ct) else None

    def term(n, kind, sets, ct, rank, T):
        """Multiply by carries: terms below Q1 that add up to the hidden values less all masks, modulo Q1."""
        sp = n.run(kind, sets, ct)[2]
        X = lambda r: gen("term", ct, r, sp).integers(0, Q1, len(sp))
        return X(rank) if rank else (sp - sum(X(r) for r in range(1, T)) + Q1 // (2 * T)) % Q1 - Q1 // (2 * T)

    def check(n, B, weights, skip):
        """The final check of one party: its upload is in the sum once, no upload in the sum was read, and one lane weighs each opened value less the party's formula on the totals."""
        ct, kind = B["ct"], B["kind"]
        if ct.count(B["own"]) != 1 or n.read & set(ct):
            return False
        if (B["dg"], skip) not in n.checked:
            x, z, _, note = n.run(kind, B["sets"], ct)
            p = Program(kind, B["sets"], x, z, 1)
            true = {e: p.v["sq"] if e == 1 else p.entry(e, B["pub"], B["got"]) for e in B["got"]}
            n.checked[B["dg"], skip] = sum(dot(weights[e], true[e] - B["got"][e]) for e in true if e not in skip) % P == 0
            n.truth[B["sid"]] = note | (dict(x=centre(p.nonces(B["pub"], B["got"]), P), src=mul(p.v["src"], B["pub"]["inv"]), use=B["pub"]["use"]) if kind == 5 else {})
        return n.checked[B["dg"], skip]
