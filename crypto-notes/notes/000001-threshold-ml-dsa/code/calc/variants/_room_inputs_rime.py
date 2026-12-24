"""Parties for more_room_inputs.py: Rime in a format.

Key generation is ideal but for the labels of seeds and pieces, the boxes and the certifications. Samplers are in floating point, and the key check bounds the mean shift only.
"""
from itertools import combinations
from math import comb, exp, lcm, log

from _inputs_kit import H, xor
from _room_inputs import *


def row(V, a1, a2, cells, M, K): return dict(V=V, a1=a1, a2=a2, cells=cells, M=M, K=K)


ROWS = {(2, 2, 3): row(1906700000, 3, 1, 64, 1.212, 3), (3, 2, 3): row(1906700000, 3, 2, 64, 1.17, 3), (4, 2, 3): row(1430000000, 4, 3, 64, 1.154, 3),
        (6, 2, 3): row(1900000000, 3, 4, 96, 1.14, 3), (8, 2, 3): row(841000000, 13, 9, 48, 1.111, 3), (4, 3, 5): row(953300000, 4, 3, 64, 1.262, 4),
        (8, 3, 5): row(560500000, 13, 9, 48, 1.188, 4), (4, 3, 18): row(953300000, 4, 3, 64, 1.6, 8), (2, 2, 2): row(1906700000, 3, 1, 64, 1.2, 3),
        (4, 2, 4): row(1430000000, 4, 3, 64, 1.17, 3), (0, 2, 2): row(9000000, 1, 1, 1024, 5.2, 24), (2, 2, 4): row(9000000, 1, 1, 1024, 7.6, 24)}  # the last two are narrow rows of the toy


SEEN = {}


def holds(net, rule):
    """A rule on how all parties form a value."""
    net.met.add(rule)
    return rule not in net.drop


def base(ok, name):
    """A test that Rime's specification prints and the format leaves as it is."""
    if not ok:
        raise Refused(name)


def enc(net, X, N):
    size = (N + 7) // 8 if N > 16 and holds(net, "bytes of a set") else 2
    return (sum(1 << i - 1 for i in X) % 256 ** size).to_bytes(size, "little")


def name(net, version, desc, public): return H("group", version if holds(net, "label") else 1, desc if desc[0] == 1 or holds(net, "byte in gid") else desc[:2] + desc[3:], public)
def draw(*label): return np.random.default_rng(list(H(*label)))
def piece(net, seed, sid, U, N): return draw("piece", seed, sid, enc(net, U, N)).integers(-4, 5, (11, 256))
def le(i): return i.to_bytes(2, "little")
def parts(r): return np.repeat([r["a2"], r["a1"]], [5, 6])[:, None]
def size(r): return 192 * r["K"] * (r["cells"].bit_length() - 1) if r["cells"] % 3 else 192 * r["K"] * ((r["cells"] // 3).bit_length() - 1) + -(-1536 * r["K"] // 5)


def pack(x, r):
    if r["cells"] % 3:
        return F.pack(x, r["cells"].bit_length() - 1)
    low = np.resize(np.append(x.reshape(-1) % 3, [0] * 4), (-(-x.size // 5), 5))
    return F.pack(x // 3, (r["cells"] // 3).bit_length() - 1) + bytes((low * 3 ** np.arange(5)).sum(axis=1).astype(np.uint8))


def unpack(b, r):
    """The values, and whether the string is their one encoding."""
    if r["cells"] % 3:
        return V.unpack(b, r["cells"].bit_length() - 1).reshape(-1, 6, 256), True
    bits, n = (r["cells"] // 3).bit_length() - 1, 1536 * r["K"]
    low = np.frombuffer(b[n * bits // 8:], np.uint8).astype(np.int64)[:, None] // 3 ** np.arange(5) % 3
    x = (3 * V.unpack(b[:n * bits // 8], bits) + low.reshape(-1)[:n]).reshape(-1, 6, 256)
    return x, pack(x, r) == b


def padded(net, gid, i, sd, r):
    """cm and the pad modulo the number of cells."""
    m, n = r["cells"], 1536 * r["K"]
    if m % 3 == 0 and holds(net, "wide pads"):
        b = shake(64 + 10 * n, b"commit", gid, le(i), sd)
        return b[:64], (np.frombuffer(b[64:], "<u2").astype(np.int64).reshape(n, 5) * [pow(2, 16 * e, m) for e in range(5)]).sum(axis=1).reshape(-1, 6, 256) % m
    bits = (m - 1).bit_length()
    b = shake(64 + n * bits // 8, b"commit", gid, le(i), sd)
    return b[:64], V.unpack(b[64:], bits).reshape(-1, 6, 256) % m


def gee(r, f): return 1 - r["cells"] // f.m % 2
def cell(w, r, f, T): return (2 * T * r["cells"] * w + (T - gee(r, f)) * Q) // (2 * T * Q) % r["cells"]
def opened(x, r, f): return (2 * (x % r["cells"]) + gee(r, f)) * Q // (2 * r["cells"])


def passes(c):
    a = np.rint(np.fft.ifft(np.abs(np.fft.fft(c, 512)) ** 2).real).astype(np.int64)
    return ((a[1:128] - a[255:128:-1]) ** 2).sum() <= 2048


def steer(mu, w, f):
    r1, r0 = V.decompose(w, f)
    near = np.argsort(-np.abs(r0).reshape(-1), kind="stable")[:3]
    for i in range(8):
        h = np.zeros(1536, np.int64)
        h[[p for b, p in enumerate(near) if i >> b & 1]] = 1
        w1 = V.use_hint(h.reshape(6, 256), w, f)
        ct = V.challenge(mu, w1, f)
        if passes(F.sample_in_ball(ct)):
            return w1, ct


def picks(net, gid, mu, S, sds, total, r, f):
    x = opened(total - sum(padded(net, gid, l, sd, r)[1] for l, sd in zip(S, sds)), r, f)
    at = H(mu, x, f.name)
    if at not in SEEN:  # Steer is a public function, so equal inputs are computed once
        SEEN.clear()
        SEEN[at] = [steer(mu, w, f) for w in x]
    return SEEN[at]


def generate(net, suite, fmt, T, N, corrupt=(), title=b"toy"):
    """Gives the parties, the recovery data and, for the measures, the key. Step 0 takes the version 1."""
    P = {i: Signer(net, i, i in corrupt, version=2 if fmt else 1) for i in range(1, N + 1)}
    desc = bytes([2, suite, fmt] if fmt else [1, suite]) + bytes([T, N, len(title)]) + title + b"".join(p.vk for p in P.values())
    rho, sid = net.rng.bytes(32), net.rng.bytes(32)
    role = {i: p.fresh() for i, p in P.items()}
    sets = list(combinations(P, T - 1))
    seed = {U: H("seed", role[min(set(P) - set(U))], enc(net, U, N)) for U in sets}
    k = Key(net, sum(piece(net, seed[U], sid, U, N) for U in sets), rho)
    pair = {(i, j): net.rng.bytes(32) for i in P for j in P if i <= j}
    public = (rho, sid, k.t)
    gid, certs = name(net, desc[0], desc, public), []
    for i, p in P.items():
        secret = b"".join(pair[min(i, j), max(i, j)] for j in P) + b"".join(seed[U] for U in sets if i not in U)
        mac = H("mac", p.seed, gid, i, secret)
        box = xor(secret, shake(len(secret), p.seed, mac)) + mac
        certs.append((box, net.sign(p.sk, gid, i, box)))
    return P, dict(desc=desc, public=public, certs=tuple(certs)), k


def check(s, desc, public, certs):
    """Check of the specification. It also gives the byte, the format and the row."""
    s.need(version=desc[0] == s.version)
    (suite, fmt), rest = (desc[1:3], desc[3:]) if s.version == 2 else ((desc[1], 0), desc[2:])
    T, N, keys = rest[0], rest[1], [rest[a:a + 32] for a in range(3 + rest[2], len(rest), 32)]
    gid = name(s.net, s.version, desc, public)
    base(suite in (1, 2) and (fmt, T, N) in ROWS and len(set(keys)) == N == len(certs), "V1")
    s.need(certified=all(s.net.valid(keys[l], sig, gid, l + 1, box) for l, (box, sig) in enumerate(certs)))
    s.gid, s.suite, s.fmt, s.T, s.N, s.f, s.row = gid, suite, fmt, T, N, NAMES[TABLE[fmt]], ROWS[fmt, T, N] if holds(s.net, "one table of rows") or not s.own else s.own
    s.pk, s.A = V.key_bytes(public[0], public[2], s.f), matrix(public[0])


class Signer(Party):
    def __init__(s, net, i, corrupt=False, beside=None, version=2, own=None):
        """beside is another process of the same party and host, and own a row that differs from the public table."""
        super().__init__(net, i, corrupt)
        s.i, s.approved, s.noise, s.version, s.own = i, set(), 0, version, own
        s.seed, (s.sk, s.vk), s.host = (beside.seed, (beside.sk, beside.vk), beside.host) if beside else (s.fresh(), net.pair("sig"), {})

    def share(s, S): return sum(s.L // len(set(S) - set(U)) * x for U, x in s.pieces.items())

    @step("desc", "public", "certs")
    def recover(s, desc, public, certs):
        check(s, desc, public, certs)
        box, T, N, r = certs[s.i - 1][0], s.T, s.N, s.row
        secret = xor(box[:-32], shake(len(box) - 32, s.seed, box[-32:]))
        s.need(mac=box[-32:] == H("mac", s.seed, s.gid, s.i, secret))
        cut = [secret[a:a + 32] for a in range(0, len(secret), 32)]
        held = [U for U in combinations(range(1, N + 1), T - 1) if s.i not in U]
        s.keys, s.L = dict(zip(range(1, N + 1), cut)), lcm(*range(1, min(T, N - T + 1) + 1))
        s.pieces = {U: piece(s.net, x, public[1], U, N) for U, x in zip(held, cut[N:])}
        mean = sum(comb(T - 1, a) * comb(N - T, T - 1 - a) / (T - a) ** 2 for a in range(T)) * 20 / 3 * s.L ** 2 * (1280 * r["a2"] + 1536 * r["a1"])
        base(s.corrupt or all((parts(r) * s.share(S) ** 2).sum() <= 1.15 * mean for S in combinations(range(1, N + 1), T) if s.i in S), "V9")
        return True

    def take(s, hd, stage):
        st = s.host.pop((hd, s.gid, s.i), None)
        base(st and st["stage"] == stage, "V11")
        return st

    def offer(s):
        hd = H("handle", s.fresh(48))
        s.host[hd, s.gid, s.i] = dict(stage=0)
        return hd

    @step("hd", "salt", "numbers?")
    def commit(s, hd, salt, numbers=None):
        s.take(hd, 0)
        r = s.row if s.keeps("row at commit") or not numbers else s.row | numbers
        tk = H("token", s.gid, s.i, hd, salt)
        y = np.rint(draw("nonce", s.keys[s.i], tk).normal(size=(r["K"], 11, 256)) * np.sqrt(np.repeat([r["a1"], r["a2"]], [5, 6])[:, None] * r["V"])).astype(np.int64)
        sd = shake(48, s.keys[s.i], tk)
        cm, pad = padded(s.net, s.gid, s.i, sd, r)
        s.host[hd, s.gid, s.i] = dict(stage=1, tk=tk, y=y, sd=sd, cm=cm)
        return dict(cm=cm, sw=pack((cell(image(s.A, y), r, s.f, s.T) + pad) % r["cells"], r))

    @step("hd", "S", "cms", "total", "ctx", "msg", "fmt?")
    def reveal(s, hd, S, cms, total, ctx, msg, fmt=None):
        st, r = s.take(hd, 1), s.row
        bits = int.from_bytes(S, "little")
        who = [l for l in range(1, s.N + 1) if bits >> l - 1 & 1]
        base(len(S) == len(enc(s.net, (), s.N)) and len(total) == size(r) and len(ctx) < 256 and len(who) == s.T == len(cms) and s.i in who, "V12")
        x, one = unpack(total, r)
        s.need(high_bits=bits < 1 << s.N, range_of_the_sum=one)
        base(cms[who.index(s.i)] == st["cm"], "V13")
        base((s.gid, tuple(who), ctx, msg) in s.approved, "V14")
        mu = rep(s.pk, framed(s.fmt if s.keeps("byte at reveal") or fmt is None else fmt, ctx, msg))
        s.host[hd, s.gid, s.i] = st | dict(stage=2, mu=mu, S=who, cms=cms, x=x, ssid=H("session", s.gid, mu, S, cms, total))
        return st["sd"]

    def respond_to(s, st, j):
        z = st["y"][j][:5] + st["W"][j][:5] % Q * pow(s.L, -1, Q)
        for l in st["S"]:
            z = z + np.sign(l - s.i) * draw("mask", s.keys[l], st["lb"], j).integers(0, Q, (5, 256))
        return (z + s.noise) % Q

    @step("hd", "sds", "numbers?")
    def sign(s, hd, sds, numbers=None):
        st = s.take(hd, 2)
        r = s.row if s.keeps("row at sign") or not numbers else s.row | numbers
        base(len(sds) == s.T and all(padded(s.net, s.gid, l, sd, s.row)[0] == cm for l, sd, cm in zip(st["S"], sds, st["cms"])), "V15")
        pk = picks(s.net, s.gid, st["mu"], st["S"], sds, st["x"], s.row, s.f)
        st["lb"], st["W"], flags = H("challenges", st["ssid"], [p and p[1] for p in pk]), {}, []
        Z, wt, x = 2 * r["a1"] * r["a2"] * s.L ** 2 * r["V"], parts(r), s.share(st["S"])
        for j, p in enumerate(pk):
            ok = False
            if p:
                W = st["W"][j] = mul(F.sample_in_ball(p[1]), x)
                e = int((wt * W * (2 * s.L * st["y"][j] + W)).sum()) + round(Z * log(r["M"]))
                ok = e <= 0 or draw("coin", s.keys[s.i], st["tk"], st["lb"], j).random() < exp(-e / Z)
            flags.append(bool(ok))
        s.last = st if s.corrupt else None
        if s.suite == 1:
            return dict(flags=flags, z={j: s.respond_to(st, j) for j, b in enumerate(flags) if b})
        s.host[hd, s.gid, s.i] = st | dict(stage=3, flags=flags)
        return dict(flags=flags, z={})

    @step("hd", "want")
    def respond(s, hd, want):
        st = s.take(hd, 3)
        base(len(want) == len(st["flags"]) and all(b in (0, 1) for b in want) and sum(want) <= 4, "V17")
        return {j: s.respond_to(st, j) for j, b in enumerate(want) if b and st["flags"][j]}


class Leader(Party):
    """A coordinator. The plays change its requests through lie, which maps a step and a party to fields."""

    version, own = 2, None

    @step("desc", "public", "certs")
    def load(s, desc, public, certs):
        check(s, desc, public, certs)
        s.v = Relier(s.net, "verifier of the coordinator")
        s.out = s.fmt if s.keeps("verifier of the format") else 0
        return s.v.take(key=s.pk, pairs=((s.out, TABLE[s.out]),))

    def combine(s, w1, ct, z, ctx, msg):
        z = F.centre(z)
        h = V.make_hint(w1, moved(s.pk, z, ct, s.f), s.f)
        fits = np.abs(z).max() <= s.f.bz and h.max() < s.f.L and (not s.f.omega or h.sum() <= s.f.omega)
        if fits or not s.keeps("fit"):
            sig = V.sig_bytes(ct, z, h, s.f)
            if not s.keeps("last verify") or s.v.verify(ctx=ctx, msg=msg, fmt=s.out, sig=sig):
                return sig

    def session(s, P, ctx, msg, lie=None, later=None):
        """One session among the parties P. later holds the processes that take the steps after Commit. Gives a signature or None, and keeps the view."""
        lie, later, S, r = lie or {}, later or P, sorted(P), s.row
        more = lambda at, i: lie.get((at, i), lie.get(at, {}))
        hd = {i: P[i].offer() for i in S}
        first = {i: P[i].commit(hd=hd[i], salt=s.fresh(), **more("commit", i)) for i in S}
        s.sw = {i: unpack(first[i]["sw"][:size(r)], r)[0] for i in S}
        total = sum(s.sw.values()) % r["cells"]
        ask = dict(S=enc(s.net, S, s.N), cms=[first[i]["cm"] for i in S], total=pack(total, r), ctx=ctx, msg=msg)
        s.sds = [later[i].reveal(hd=hd[i], **(ask | more("reveal", i))) for i in S]
        s.z, s.picks = {}, []
        if None in s.sds:
            return None
        s.picks = picks(s.net, s.gid, rep(s.pk, framed(more("reveal", 0).get("fmt", s.fmt), ctx, msg)), S, s.sds, total, r, s.f)
        out = {i: later[i].sign(hd=hd[i], sds=s.sds, **more("sign", i)) for i in S}
        if None in out.values():
            return None
        good = [j for j in range(r["K"]) if all(o["flags"][j] for o in out.values())]
        s.z = {i: out[i]["z"] if s.suite == 1 else later[i].respond(hd=hd[i], want=[j in good[:4] for j in range(r["K"])]) for i in S}
        s.sums = {j: sum(s.z[i][j] for i in S) % Q for j in good if all(j in s.z[i] for i in S)}
        return next(filter(None, (s.combine(*s.picks[j], z, ctx, msg) for j, z in s.sums.items())), None)
