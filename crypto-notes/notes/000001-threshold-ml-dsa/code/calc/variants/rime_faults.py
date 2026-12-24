"""Rime: the test against passing faults with a digest of the nonce and a range on the share (proofs/rime-faults.md).

Run: python3 rime_faults.py   (about five minutes)
Part 1 gives the figures of all rows. Part 2 runs honest sessions. Part 3 strikes one value in each session of an honest signer whose co-signers are corrupt, at 2 of 3 and 3 of 5.
Each play must fail under all rules and work with the rule of its row dropped. Part 4 strikes twice in a session and reads the verdicts. Parties run the Python reference on bytes.
"""
from math import isqrt, log2

import _rime_pair_fault as base
from _rime_pair_fault import *

RANGE, MSIS, bad = 2**18, {65: (1048182, 1047554), 87: (1048334, 1047554)}, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


# Part 1. Figures.

def largest(top, den):
    """The largest size of a value of Sample."""
    levels = [l for l, m in enumerate(core.ladder(top, den)) for _ in range(m)]
    J, fair = len(core.ladder(top, den)), sum(1 << l for l in levels)
    return (min(255, isqrt(144 * top // (4**J * den))) << J) + fair - fair // 2


def share_bound(P):
    if not P.estimate:
        return 2**P.places[0].nb      # line 1 of the key check
    S = tuple(range(1, P.T + 1))
    return sum(core.weight(P, 1, S, U) for U in core.held(P, 1)) * max(largest(P.vp[0], 256), 4 * largest(P.vp[1], 256))


print("parameter set: rows, largest L, rows where 2LB passes the bound of MSIS, and q/2; the largest coefficient of a share")
sums = np.zeros(3, int)
for byte in (1, 2, 3, 4, 5, 6, 7, 8, 11, 12):
    s = suites.suite_of(byte)
    rows = [P for P in (suites.params(s, T, N) for N in range(2, 11) for T in range(2, N + 1)) if P]
    twice = [2 * P.L * isqrt(1152 * P.places[0].V) for P in rows]
    line = len(rows), sum(x > MSIS[s.level][0] for x in twice), sum(x > q // 2 for x in twice)
    top = max(map(share_bound, rows))
    sums += line
    check("%d: %d, %d, %d, %d; 2^%.2f" % (byte % 32, line[0], max(P.L for P in rows), *line[1:], log2(top)), top < RANGE and all(P.L == lcm(*range(1, min(P.T, P.N - P.T + 1) + 1)) for P in rows))
print("all: %d rows, %d past the bound of MSIS, %d past q/2" % tuple(sums))
check("two shares in range differ by under %d and %d, inside the bounds of MSIS at both sets" % (2 * RANGE, RANGE // 2), all(2 * RANGE <= a and RANGE // 2 <= b for a, b in MSIS.values()))
for level, n, k in ((65, 2816, 6), (87, 3840, 8)):
    size = 64 + 72 + 10 + 8 + 4 * n + 8 + 320 * k
    print("ML-DSA-%d: the digest reads %d bytes in %d permutations, Sample takes %d; a state keeps 64 bytes a nonce in place of %d" % (level, size, size // 136 + 1, n // 512 * 64, 23 * 32 * k))


# The signer with the test.

def wide(c, x): return sum(int(c[e]) * core.rotate(x, e) for e in np.flatnonzero(c)) + 0 * x      # a product over Python integers
def low(x): return np.array(x % q, np.int64)
def word(x): return (x + 2**31) % 2**32 - 2**31      # A mask is added in a word of 4 bytes.
def unit(P, at=0): return (np.arange(P.n1 + P.n2) == at).astype(np.int64)


class Signer(base.Signer):
    def words(s, y): return (y if s.host.keeps("whole words") else y % q).astype("<i8").tobytes()

    def digest(s, st, k, words, cells):
        return H(s.P, b"guard", [st.tk, le(k, 2), words, pack(cells, 10) * s.host.keeps("cells")])

    def nonce(s, st, k):
        if k not in st.__dict__.setdefault("y", {}):
            P = s.P
            y = sign.Signer.nonce(s, st, k)
            first, true = s.words(y), y
            w = core.image(P, s.g.rho, y * (np.arange(P.n1 + P.n2) < P.n1) if s.hit("image") else y)      # The image skips the second part.
            if s.hit("between"):
                y = y + 64 * q * unit(P)
            cells = core.top_bits(P, w)
            for name, x in (("y", y), ("cells", cells), ("true", true), ("guard", s.digest(st, k, first if s.host.keeps("absorbed first") else s.words(y), cells))):
                setattr(st, name, getattr(st, name, {}) | {k: x})
        return st.y[k]

    def commit(s, request, fresh):
        def cells(P, w): return s.now.cells[max(s.now.cells)]
        s.now = s.states.get(request[:64])
        sign.top_bits = cells      # Commit sends the cells that the digest has read.
        try:
            return super().commit(request, fresh)
        finally:
            sign.top_bits = core.top_bits

    def decide(s, st, k, c, share, y, L):
        P, a = replace(s.P, L=L), s.a
        coins = [core.num(F(a.key, core.COIN, j, H(P, b"coin", [st.tk, st.lb, le(k, 2)]))[:8]) for j in range(64)]
        tested = share - (core.share(s.P, a.pieces, s.i, st.S) - core.residual(s.P, a.pieces, a.estimates, s.i, st.S))
        v, n1, place = wide(c, tested), P.n1, P.places[0]
        e = 2 * L * (core.dot(y[:n1], v[:n1]) + 8 * core.dot(y[n1:], v[n1:])) + core.dot(v, v) + core.dot(v[n1:], v[n1:]) + place.lnMZ
        return int(e <= 0 or all(coins[j] < x for j, x in enumerate(core.powers(place.Z, 64, 192)) if e >> j & 1))

    def formed(s, st):
        st.weights = {U: core.weight(s.P, s.i, st.S, U) for U in s.pieces}
        if s.hit("weight"):
            st.weights[s.host.net.hidden] = 0
        return scaled(s.P, s.pieces, st.weights) + st.error

    def set_flags(s, st, nonces):
        P, n, n1 = s.P, s.host.net, s.P.n1
        st.ct = [p.ctilde if p else bytes(P.dsa.ctilde) for p in st.picks]
        st.lb, st.flags, st.error, st.c = label(P, st.ssid, st.ct), np.zeros(P.K, np.int64), 0, {k: st.picks[k].c for k in nonces}
        st.share = core.share(s.a.g.P, s.a.pieces, s.i, st.S)      # for the game alone
        st.due = {k: s.decide(st, k, st.c[k], st.share, st.true[k], s.a.g.P.L) for k in nonces}
        turned = lambda f, to: max(nonces, key=lambda k: f(k) == to != st.due[k])      # The fault takes an attempt on which it turns the verdict.
        for where, to in (("second part", 1), ("second part, down", 0)):
            if s.hit(where):
                cut = lambda k: st.y[k] * (np.arange(n1 + P.n2) < n1)
                k = turned(lambda k: s.decide(st, k, st.c[k], st.share, cut(k), P.L), to)
                st.y = st.y | {k: cut(k)}
        if s.hit("pick"):
            k = turned(lambda k: s.decide(st, k, 0 * st.c[k], st.share, st.y[k], P.L), 1)
            st.c = st.c | {k: 0 * st.c[k]}
        if s.hit("nonce plus q"):
            st.y = st.y | {min(nonces): st.y[min(nonces)] + 64 * q * unit(P)}
        if s.hit("low bits"):
            st.error = 3 * (np.arange(n1 + P.n2) >= n1)
        if s.hit("wide share"):      # A multiple of q that Accept, which reads 64 bits, takes for a small error.
            st.error = core.big(unit(P)) * (P.L * isqrt(32 * P.places[0].V) // 14 * pow(q, -1, 2**64) % 2**64 * q)
        if s.hit("early piece"):
            s.pieces[n.hidden] = 0 * s.pieces[n.hidden]
        if s.hit("pair"):      # Bit b of a coefficient of the share flips, and with both the coefficient also loses 2^b.
            at, b, both = n.pair
            x = int(s.formed(st)[at])
            st.error, n.bit = unit(P, at) * ((x ^ 1 << b) - x - both * (1 << b)), x >> b & 1
        share = s.formed(st)
        if s.hit("L plus q"):      # The weights were formed before.
            s.more = q
        for k in nonces:
            st.flags[k] = s.decide(st, k, st.c[k], share, st.y[k], P.L + s.more)
        if s.host.testing and s.host.keeps("before flags"):
            s.failed = s.tests(st, share, st.c)
        s.leaving = [("flag", st.flags[k] == st.due[k]) for k in nonces]
        return pack(st.flags, 1)

    def responses(s, st, nonces, wanted):
        n, out = s.host.net, []
        if s.hit("L"):
            s.P = replace(s.P, L=1)
        if s.hit("tau"):
            s.tau = 0
        if s.hit("code"):      # The code beside a piece turns into that of a set which holds this party.
            s.pieces = {U[1:] + (s.i,) if U == n.hidden else U: x for U, x in s.pieces.items()}
        if s.hit("piece"):
            s.pieces[n.hidden] = 0 * s.pieces[n.hidden]
        P, n1, share, cs, zs = s.P, s.P.n1, s.formed(st), {}, {}
        for k in map(int, np.flatnonzero(wanted)):
            if s.hit("nonce"):
                st.y = st.y | {k: 0 * st.y[k]}
            if s.hit("string"):
                st.ct = st.ct[:k] + [xor(st.ct[k], b"\1")] + st.ct[k + 1:]
            cs[k] = ball(P, st.ct[k], s.tau)
            if s.hit("challenge"):
                cs[k][np.flatnonzero(cs[k])[0]] = 0
            zs[k] = (st.y[k][:n1] * (not s.hit("sum")) + times(cs[k], low(share[:n1])) % q * pow(P.L + s.more, -1, q)) % q
            if s.hit("z low"):
                zs[k] = zs[k] - 256 * q
        if s.host.testing and (P.form != "flags" or s.host.keeps("at Respond")):
            s.failed = s.failed or s.tests(st, share, cs, zs)
        for k, z in zs.items():
            right = (st.true[k][:n1] + times(st.picks[k].c, st.share[:n1]) % q * pow(s.a.g.P.L, -1, q)) % q
            for j in st.S:
                if j != s.i:
                    mask = (1 if j > s.i else -1) * core.mask(P, s.a.pair[j], s.i, j, H(P, b"mask", [st.lb, le(k, 2)]))
                    z, right = word(z + mask) % q, (right + mask) % q
            s.leaving += [("response", (z == right).all()), ("release", st.due[k])]
            out.append(core.pack_mod_q(z))
        return b"".join(out)

    def tests(s, st, share, cs, zs={}):
        """Table 1 of the proof. It names the rule that refuses."""
        P, g, n1, keeps = s.P, s.g, s.P.n1, s.host.keeps
        read = P.L + s.more
        L = lcm(*range(1, min(P.T, P.N - P.T + 1) + 1)) if keeps("L again") else read
        strings = list(st.ct)
        own = {k: ball(P, strings[k], P.dsa.tau if keeps("tau again") else s.tau) if keeps("c again") else c for k, c in cs.items()}
        sets = core.held(P, s.i) if keeps("sets again") else [U for U in s.pieces if s.i not in U]
        again = {U: L // len(set(st.S) - set(U)) if keeps("weights again") else st.weights.get(U, 0) for U in sets}
        t = sum(w * (s.images[U] if keeps("listed images") else core.image(P, g.rho, s.pieces[U])) for U, w in again.items()) % q
        s.host.net.tested += len(cs)
        rules = (("L equal", L == read), ("lb again", label(P, st.ssid, strings) == st.lb), ("c again", all((own[k] == c).all() for k, c in cs.items())),
                 ("digest", all(s.digest(st, k, s.words(st.y[k]), core.top_bits(P, core.image(P, g.rho, low(st.y[k])))) == st.guard[k] for k in cs)),
                 ("four divides", not (share[n1:] % 4).any()), ("range", -RANGE <= share.min() and share.max() < RANGE),
                 ("share image", (core.image(P, g.rho, low(np.concatenate([share[:n1], share[n1:] // 4]))) == t).all()),
                 ("z range", all(0 <= z.min() and z.max() < q for z in zs.values())),
                 ("z again", all(not ((L * st.y[k][:n1] + times(own[k], low(share[:n1])) - L * z) % q).any() for k, z in zs.items())))
        return next((why for why, ok in rules if keeps(why) and not ok), "")


class Host(base.Host):
    def restart(s): s.p = Signer(recovered(s.seed, s.data), s)


class Game(base.Game):
    OUTSIDE = {}
    def left(n, kind): return (kind, False) in [(a, bool(b)) for a, b in n.sent]


def group(n, byte, T, N, fewer, C):
    seeds, data = key(byte, T, N, fewer, 0)
    g = Record(h={i: Host(n, i, x, data, i not in C) for i, x in seeds.items()}, k=K.check(data), C=C)
    g.P = g.k.P
    return g


def begun(n, g, S, msg):
    co = sign.Session(g.k, {i: g.h[i].offer(name=n.rng.bytes(8)) for i in S})
    co.take_commitments({i: g.h[i].commit(req=b) for i, b in co.commit_requests({i: n.rng.bytes(32) for i in S}).items()})
    for i in S:
        g.h[i].say(S, b"", msg)
    return co, co.sign_requests({i: g.h[i].reveal(req=b) for i, b in co.reveal_requests(b"", msg).items()})


# Part 2. Honest runs.

for byte, T, N in ((1, 2, 3), (1, 3, 5), (2, 3, 5), (3, 3, 3), (7, 3, 5), (8, 4, 7)):
    n = Game(byte, full=True)
    g, sig = group(n, byte, T, N, 0, ()), None
    S = core.subsets(N, T)[-1]
    while not sig:
        co, asks = begun(n, g, S, b"m")
        got = {i: g.h[i].sign(req=b) for i, b in asks.items()}
        if g.P.form == "flags":
            asks = co.respond_requests(got)
            got = asks and {i: g.h[i].respond(req=b) for i, b in asks.items()}
        sig = got and co.finish(got)
    check("%d of %d, parameter set %d, L = %d: the signature verifies, %d attempts pass the test, none is refused" % (T, N, byte % 32, g.P.L, n.tested),
          demo.stock_verifies(g.P.suite.level, g.k.pk, b"", b"m", sig) and not n.refused and not any(map(n.left, ("flag", "response", "release"))))


# Part 3. Plays. Party T is honest, the parties below it are corrupt and ask for each response that it flags.

def unmasked(g, co, i, flags, value):
    P = g.P
    ssid = sign.session_id(g.k, co.mu, co.S, [m.cm for m in co.m.values()], pack(co.total, 10), hds=[b"".join(m.hd for m in co.m.values())] * P.bound)
    lb = label(P, ssid, [p.ctilde if p else bytes(48) for p in co.picks])
    less = lambda k: sum((1 if l > i else -1) * core.mask(P, g.h[l].p.a.pair[i], i, l, H(P, b"mask", [lb, le(k, 2)])) for l in g.C)
    return {k: (co.picks[k].c, (unpack(z, 23) - less(k)) % q) for k, z in zip(flags, split(value, 3680))}


def forges(n, g, co, i, c, z):
    """z = c times the share of the honest signer gives the key, and the adversary signs alone for a stock verifier."""
    d = fips.ntt(c % q)
    if np.abs(core.centred(g.P.L * z % q)).max() >= 2**12 or not d.all():
        return False
    s1 = (fips.ntt_inverse(fips.ntt(z) * np.array([pow(int(x), -1, q) for x in d[0]]) % q) + sum(core.share(g.P, g.h[l].p.a.pieces, l, co.S)[:1280] * pow(g.P.L, -1, q) for l in g.C)) % q
    mu = fips.message_hash(g.k.pk, b"", b"forged")
    for _ in range(16):
        y = n.rng.integers(-2**18, 2**18, 1280)
        w1 = fips.high_bits(fips.times_a(fips.expand_a(65, g.k.rho), y))
        ct = fips.shake256(mu + fips.w1_encode(w1)).read(48)
        c = fips.sample_in_ball(65, ct)
        sig = core.combine(g.k, Record(c=c, w1=w1, ctilde=ct), (y + fips._times(c, s1)) % q)
        if sig and demo.stock_verifies(65, g.k.pk, b"", b"forged", sig):
            return True


def bare(n, g, co, i, k, c, z):
    """Cells and response show c times the second part of the share under the rounding of cells alone."""
    P, m = g.P, co.m[i]
    cells = core.opened(replace(P, T=1), m.sw, [m.pad])[k]
    rest = core.centred((P.L * (core.image(P, g.k.rho, np.concatenate([z, 0 * cells])) - cells) - times(c, core.share_image(P, g.k.images, i, co.S))) % q)
    return rest.std() / P.L < 3000


def play(n, byte, T, N, where, what, tries):
    C, S = tuple(range(1, T)), tuple(range(1, T + 1))
    g, n.hidden = group(n, byte, T, N, 12 if where == "low bits" else T + 3, C), C
    late = g.P.form == "flags" and where != "early piece"
    for _ in range(tries):
        g.h[T].restart()
        n.fault = [T, where, int(not late)]
        try:
            co, asks = begun(n, g, S, b"m")
        except core.Abort:
            continue
        value, size = g.h[T].sign(req=asks[T]), (g.P.K + 7) // 8
        flags = value and list(map(int, np.flatnonzero(unpack(value[:size], 1)[:g.P.K])))
        if value and g.P.form == "flags":
            n.fault[2], flags = int(late), flags[:4]
            value = g.h[T].respond(req=co.m[T].hd + pack(np.isin(np.arange(g.P.K), flags), 1))
            value = value and bytes(size) + value
        got = unmasked(g, co, T, flags, value[size:]) if value else {}
        if any(forges(n, g, co, T, c, z) for c, z in got.values()) if what == "key" else any(bare(n, g, co, T, k, c, z) for k, (c, z) in got.items()) if what == "bare" else n.left(what):
            return True


SHOWN = {"key": "the key", "bare": "a response with no second part of the nonce over it", "flag": "a flag on a wrong value", "response": "a wrong response", "release": "a refused attempt is released"}
TABLE = (("digest", 1, "nonce", "key"), ("digest", 1, "second part", "release"), ("whole words", 1, "nonce plus q", "release"), ("absorbed first", 1, "between", "release"),
         ("cells", 1, "image", "bare"), ("range", 1, "wide share", "release"), ("share image", 2, "piece", "response"), ("four divides", 1, "low bits", "release"),
         ("before flags", 1, "second part, down", "flag"), ("before flags", 2, "early piece", "flag"), ("at Respond", 2, "nonce", "key"), ("z again", 1, "sum", "key"), ("z range", 1, "z low", "response"),
         ("c again", 1, "pick", "release"), ("c again", 2, "challenge", "response"), ("lb again", 2, "string", "response"), ("tau again", 2, "tau", "response"), ("L equal", 1, "L plus q", "release"),
         ("L again", 2, "L", "response"), ("listed images", 2, "piece", "response"), ("weights again", 2, "weight", "response"), ("sets again", 2, "code", "response"))
for rule, byte, where, what in TABLE:
    out = []
    for T, N in ((2, 3), (3, 5)):
        kept, gone = Game(T), Game(T, [rule])
        out += [bool(play(kept, byte, T, N, where, what, 6)) or any(map(kept.left, ("flag", "response", "release"))), len(kept.refused), bool(play(gone, byte, T, N, where, what, 24))]
    check("%s, parameter set %d, fault at %s: %s; with the rule %d and %d, after %d and %d refusals; without it %d and %d" % (rule, byte % 32, where, SHOWN[what], out[0], out[3], out[1], out[4], out[2], out[5]),
          not out[0] and not out[3] and out[2] and out[5])
kept, gone = Game(3), Game(3, ["before flags"])
held, lost = bool(play(kept, 7, 3, 5, "early piece", "flag", 6)) or any(map(kept.left, ("flag", "response", "release"))), bool(play(gone, 7, 3, 5, "early piece", "flag", 24))
check("before flags, parameter set 7 at 3 of 5, fault at early piece: %s; with the rule %d, after %d refusals; without it %d" % (SHOWN["flag"], held, len(kept.refused), lost), not held and lost)


# Part 4. Two faults on one coefficient, under all rules. Each alone always changes the share. Together they cancel where the bit is 0.

def verdicts(T, N, both, count):
    n, C, S, seen = Game(T), tuple(range(1, T)), tuple(range(1, T + 1)), []
    g, n.hidden = group(n, 2, T, N, T + 3, C), C
    while len(seen) < count:
        g.h[T].restart()
        n.fault, n.pair, n.bit = [T, "pair", 1], (len(seen) // 4, len(seen) % 4, both), None
        try:
            co, asks = begun(n, g, S, b"m")
        except core.Abort:
            continue
        refused = int(not g.h[T].sign(req=asks[T]))
        seen += [] if n.bit is None else [(refused, n.bit)]
    return seen, any(map(n.left, ("flag", "response", "release")))


for T, N in ((2, 3), (3, 5)):
    (pair, wrong), (one, _) = verdicts(T, N, 1, 24), verdicts(T, N, 0, 8)
    check("%d of %d, parameter set 2: the verdict on a pair equals the bit of the share in %d of 24 sessions (%d bits are 1), and no wrong byte leaves; a flip alone is refused in %d of 8"
          % (T, N, sum(a == b for a, b in pair), sum(b for _, b in pair), sum(a for a, _ in one)), all(a == b for a, b in pair) and 0 < sum(b for _, b in pair) < 24 and not wrong and all(a for a, _ in one))
sys.exit(1 if bad else 0)
