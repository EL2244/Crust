"""A model of Frazil for large groups (proofs/frazil-large.md) at full size, under a stock verifier.

Run:  python3 tables_large_toy.py   (about four minutes)

Batches run on values: tables, u, kit and coin. Their outputs and the key are dealt as points, in the shapes of the text. Commit and steps
1 to 3 run on points, pads, keys, wraps, MACs, locks, bodies and marks. Floats stand for exact Gaussians, SHAKE256 for F and
Hash, and alias tables for rows at the first 1. 'drop' names rules that are left out.
"""
import warnings
from functools import lru_cache
from itertools import count
from types import SimpleNamespace as Box

from _moulin_large import Ring, U, apply, inv, mul, qweights, scale, solve2, weights
from _moulin_tables import *

warnings.simplefilter("ignore")
q, I, B8, bad, SEEN, IDS = Q, np.int64, np.uint8, [], {}, count()
CON = Consts(3, 8, 13, 19, 1)
LEVEL = CON.level * CON.B
UP, G64 = int(mpf(LEVEL + 2.0 ** -30) / CON.L * 2 ** 64) + 1, (2 ** 64 + CON.k1 * q) // (2 * CON.k1 * q)
first = lambda D: -(-(128 * (D + UP)) >> 64) % 128


def masses(x, bits):
    m = [int(v / sum(x) * 2 ** bits + mpf(1) / 2) for v in x]
    return [2 ** bits - sum(m[1:])] + m[1:]


STEP, DIG, at = mpf(CON.L) / 2 ** 22, [], 1
for width, bits in ((4, 27), (5, 32), (5, 37)):
    DIG.append((at, masses([mexp(-STEP * 2 ** at * j) for j in range(2 ** width)], bits + width))); at += width
RATIO = mexp(-STEP * 2 ** 15)
DIG.append((15, masses([RATIO ** j * (1 - RATIO) for j in range(123)] + [RATIO ** 123], 51)))
CUM = [(a, np.cumsum(np.array(m, I)), sum(m)) for a, m in DIG]


def coins(rng, n):
    """n draws of the coin E of row 3: a fair bit, three digits and the capped count of cells."""
    return rng.integers(0, 2, n) + sum(np.searchsorted(c, rng.integers(0, t, n), "right") << a for a, c, t in CUM)


verdicts = lambda o, hi: (((o >> 57) - np.arange(128) - 5) % 128 + 5 - 128 + hi >= 0).astype(I)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def H(*parts, size=64):
    raw = (np.ascontiguousarray(p).tobytes() if isinstance(p, np.ndarray) else p if isinstance(p, bytes) else repr(p).encode() for p in parts)
    return hashlib.shake_256(b"".join(len(x).to_bytes(8, "little") + x for x in raw)).digest(size)


raw = lambda n, *label: np.frombuffer(H(*label, size=n), B8)
stream = lru_cache(6000)(lambda key, label, n: raw(n, key, label))
qstream = lru_cache(6000)(lambda key, label, n: (np.frombuffer(H(key, label, size=8 * n), U) % U(q)).astype(I))
xor = lambda xs: np.bitwise_xor.reduce(np.array(xs))
keys = lru_cache(8)(lambda seed: Key(np.random.default_rng(seed)))


class Group:
    def __init__(s, M, f, T, w, L, k, T1, T2, r, seed, drop=(), chain=0, key=0):
        s.M, s.f, s.T, s.k, s.L, s.T1, s.T2, s.r, s.drop, s.chain, s.R, s.rng = M, f, T, k, L, T1, T2, r, set(drop), chain, RINGS[w, L], np.random.default_rng(seed)
        assert T >= 2 * f + 1 and min(T, T1, T2) > f + k - 1 and (2 * T - M > f or "meet" in s.drop)
        R, s.kz, s.K = s.R, 2 ** int(log2(k)), keys(key or seed)
        s.pt, s.sl, s.qp, s.qs, s.B = R.at(range(k, k + M)), R.at(range(k)), list(range(1, M + 1)), [-i for i in range(k)], -(-R.n * w // 8)
        if (w, k, M, f) not in SEEN:
            SEEN[w, k, M, f] = {n: (weights(np.r_[s.sl[:n], s.pt[:f]], s.pt, R.taps), qweights(s.qs[:n] + s.qp[:f], s.qp)) for n in (1, k)}
        s.dealw, s.sel = SEEN[w, k, M, f], qweights(s.qs, s.qp)
        s.pair = {(j, l): H(seed, "pair", min(j, l), max(j, l), size=32) for j in range(M) for l in range(M)}      # (j, j) is the own key
        s.V = [(CON.hid[0] * CON.d1 ** 2 + 32 * 1183 ** 2) / (T1 - f), (CON.hid[1] * CON.d2 ** 2 + 1200 ** 2) / (T2 - f)]
        s.pgam, s1, e = s.deal(s.plain(s.K.gam)[None], 64), s.K.s[:1280], np.eye(256, dtype=I)
        s.turn, s.equal = [s.bundles(times(e[t], s1)) for t in range(s.kz)], s.qdeal(np.array([s1 % q] * k))
        s.mark, s.ready, s.kits, s.made, s.known = [{} for _ in range(M)], [], [], 0, {}

    def over(s, who, ring, single=False):
        key = s.R.w, s.k, tuple(who), ring, single
        if key not in SEEN:
            SEEN[key] = weights(s.pt[list(who)], s.sl[:1] if single else s.sl, s.R.taps) if ring else qweights([s.qp[j] for j in who], s.qs)
        return SEEN[key]

    def rnd(s, shape, n): return s.rng.integers(0, 2 ** n - 1, shape + (s.R.w,), dtype=U, endpoint=True)
    def plain(s, x): return np.asarray(x).astype(U)[..., None] * np.eye(s.R.w, dtype=U)[0]
    def lane(s, x): return np.pad(x, (0, -len(x) % s.L)).reshape(-1, s.L).astype(U) @ s.R.IN
    def pack(s, x): return np.packbits((x.reshape(x.shape[:-2] + (-1,)) & U(1)).astype(B8), axis=-1)
    def unpack(s, b): return np.unpackbits(b)[:s.R.n * s.R.w].reshape(s.R.n, s.R.w).astype(U)
    def by(s, c, x): return scale(np.tile(c, (x.size // s.R.w, 1)), x.reshape(-1, s.R.w), s.R.taps).reshape(x.shape)

    def deal(s, v, n):
        """Points of all holders for values v[slot], uniform given them."""
        x = np.r_[v, s.rnd((s.f,) + v.shape[1:-1], n)]
        return (apply(s.dealw[len(v)][0], x.reshape(len(x), -1, s.R.w), s.R.taps) & U(2 ** n - 1)).reshape((s.M,) + v.shape[1:])

    def qdeal(s, v):
        return s.dealw[len(v)][1] @ np.r_[v, s.rng.integers(0, q, (s.f,) + v.shape[1:])] % q

    def bundles(s, v):
        x = np.zeros((s.k, 1280 // s.kz), I)
        x[:s.kz] = (v % q).reshape(-1, s.kz).T
        return s.qdeal(x)

    def through(s, pts, who, at):
        """Values at the holders 'at', and last at slot 1, of the polynomials through the points of who."""
        return apply(weights(s.pt[list(who)], np.r_[s.pt[list(at)], s.sl[:1]], s.R.taps), np.ascontiguousarray(pts).reshape(len(who), -1, s.R.w), s.R.taps).reshape((-1,) + pts.shape[1:])

    def new(s, **x):
        x = Box(id=next(IDS), name=s.rng.bytes(16), **x)
        for m in s.mark: m[x.id] = "free"
        return x

    def whole(s, n): return s.deal(s.rnd((1, n, s.R.n), 1), 1)
    def coin(s): return s.new(pts=s.whole(1)[:, 0])

    def qpads(s, j, who, label, n): return sum((1 if j < l else -1) * qstream(s.pair[j, l], label, n) for l in who if l != j) % q
    def xpads(s, j, who, label, n): return xor([stream(s.pair[j, l], label, n) for l in who if l != j])

    def make_attempts(s):
        """One attempt for each slot, and its Commit."""
        xs, rows = [CON.nonce(s.rng) for _ in range(s.k)], -(-1280 // s.L)
        px = s.deal(np.array([np.r_[s.lane(x[:1280] % 2 ** 17), s.lane(2 * x[1280:] % 2 ** 17)] for x in xs]), 17)
        for slot, x in enumerate(xs):
            mu, blinds = s.rng.integers(0, q, 1280), s.whole(s.T)
            a = s.new(x=x, mu=mu, pmu=s.bundles(mu), u=s.K.u(x), coin=s.coin(), blind=blinds[:, [0] * s.T] if "one blind" in s.drop else blinds, tests=0)
            a.pu, a.e, J, a.Y = s.deal(s.lane(a.u % 2 ** 17)[None], 17), np.zeros(1280, I), np.zeros(1536, I), np.zeros(2816, I)
            for part in range(11):
                wide, at = part < 5, slice(256 * part, 256 * part + 256)
                who = sorted((7 * part + 3 * (slot % 2) + i) % s.M for i in range(s.T1 if wide else s.T2))
                wr, wq = s.over(who, True), s.over(who, False)
                lo = 256 * (part if wide else part - 5)
                r0, r1 = lo // s.L, -(-(lo + 256) // s.L)
                bar = (wq[:s.kz].T[:, None, :] * a.pmu[who][:, :, None] % q).reshape(len(who), 1280)      # points of mu, each times its weight
                if not wide:
                    y, m = centre(bar, q).astype(float).T, slice(lo, lo + 256)
                    bar = (((s.K.A.low[m] @ y).astype(I) % q + ((s.K.A.high[m] @ y).astype(I) % q << 11)) % q).T
                for n, j in enumerate(who):
                    z = s.by(wr[slot, n] * U(CON.k1 if wide else CON.k2), px[j, r0 + rows * (not wide):r1 + rows * (not wide)]) @ s.R.OUT & U(2 ** 17 - 1)
                    y = np.rint(q * z.ravel()[lo - r0 * s.L:][:256].astype(I) / 2 ** 17 + s.rng.normal(0, s.V[not wide] ** .5, 256)).astype(I)
                    a.Y[at] += y
                    pad = s.qpads(j, who, ("commit", a.name, part), 256)
                    if wide: a.e[at] = (a.e[at] + y - bar[n, at] + pad) % q
                    else: J[lo:lo + 256] += ((y + bar[n] + pad) % q << s.r) // q
            a.w = rd(((q * (2 * (J % 2 ** s.r) + s.T2) + 2 ** s.r >> s.r + 1) + s.K.A.times(a.e)) % q)
            s.ready.append(a); s.made += 1

    def make_kits(s):
        """One kit for each lane."""
        o, u, E, R = s.rng.integers(0, 2 ** 64 - 1, s.L, dtype=U, endpoint=True), s.rng.integers(0, 2 ** 20, s.L), coins(s.rng, s.L), s.R
        rho = o - (u.astype(U) << U(22)) - ((E % 2 ** 15).astype(U) << U(42))
        prho = s.deal(s.lane(rho)[None], 64)[:, 0]
        for i in range(s.L):
            z, b = s.rnd((), 64), verdicts(int(o[i]), int(E[i]) >> 15)
            z = 0 * z if "cover" in s.drop else z - (z @ R.tr) * R.one
            s.kits.append(s.new(rho=int(rho[i]), all=rho, lane=i, prho=prho, b=b, hi=int(E[i]) >> 15, b1=s.deal(z[None, None], 64)[:, 0], cells=s.deal(s.plain(b)[None], 1)))

    def attempt(s):
        if not s.ready: s.make_attempts()
        return s.ready.pop(0)

    def kit(s, kind=""):
        """The next kit, or for a move the next one whose coin makes a pass ('p') or a refusal ('r') all but sure."""
        while True:
            if not s.kits: s.make_kits()
            x = s.kits.pop(0)
            if not kind or (x.hi >= 75 if kind == "p" else 16 <= x.hi <= 28): return x

    def number(s, a, kit, c, w):
        """T'(c), and the points of all holders on b_1 + omega and on the bundles of mu + c s_1."""
        key = a.id, kit.id, c.tobytes()
        if key not in s.known:
            R, cl = s.R, np.pad(c, (0, -256 % s.L)).reshape(-1, s.L)
            fu = np.array([sum(R.theta[b] * U(int(v) % 2 ** 64) for b, v in enumerate(x)) * U(2 ** 47) for x in cl])
            fg = R.one[None] * (w.astype(U) * U(G64))[:, None]
            pts = np.array([scale(fu, a.pu[j], R.taps).sum(0) + scale(fg, s.pgam[j], R.taps).sum(0) + mul(R.theta[kit.lane], kit.prho[j], R.taps) + kit.b1[j] for j in range(s.M)])
            if "turns" in s.drop:
                z = np.array([(times_q(c, s.equal[j]).reshape(-1, s.kz) * s.sel[j, :s.kz] % q).sum(1) for j in range(s.M)])
            else:
                z = 0
                for e in np.flatnonzero(c):
                    y = np.roll(s.turn[e % s.kz].reshape(s.M, 5, -1), e // s.kz, 2)
                    y[:, :, :e // s.kz] *= -1
                    z = z + c[e] * y.reshape(s.M, -1)
            s.known[key] = (2 ** 47 * int(c @ a.u) + G64 * int(w @ s.K.gam)) % 2 ** 64, pts, (a.pmu + z) % q
        return s.known[key]

    # ---- the steps of a party
    def part(s, use, d, i, l, j): return stream(s.pair[l, l], ("key", use, d, i, l), s.B) if l == j else 0 * stream(b"", 0, s.B)      # a key comes from the own key
    def key(s, use, d, i, l, S): return xor([s.part(use, d, i, l, j) for j in S])
    def mac(s, j, v, d, pts): return raw(32, s.pair[j, v], "number", 0 if "mac label" in s.drop else d, j, v, pts)

    def terms(s, st, use, d, i, values):
        """For each owner its key in its own term, plus a value and a pad."""
        pad = s.xpads(st.j, st.S, ("term" if "use" in s.drop else use, d, 0 if "pad position" in s.drop else i), s.B * s.T).reshape(s.T, s.B)
        return np.array([s.part(use, d, i, l, st.j) for l in st.S]) ^ s.pack(values) ^ (pad[[0] * s.T] if "owner" in s.drop else pad)

    def step1(s, j, S, msg, pos, coin):
        if "signers" not in s.drop and not (list(S) == sorted(set(S)) and len(S) == s.T and j in S and 0 <= S[0] and S[-1] < s.M): return None
        items = [x.id for p in pos for x in p] + [coin.id] * bool(s.chain)
        if len(set(items)) < len(items) or any(s.mark[j][x] != "free" for x in items): return None
        for x in items: s.mark[j][x] = "listed"
        mu = message_representative(s.K.pk, msg)
        st = Box(j=j, S=S, pos=pos, coin=coin, mu=mu, d1=H("list", S, mu, coin.name, *[H(a.name, a.w, k.name) for a, k in pos]), L=s.over(S, True, True)[0, S.index(j)], sent={}, true=False, at=0, gone=False)
        st.out = s.pack(s.by(st.L, coin.pts[j])) ^ s.xpads(j, S, ("list", coin.name if "digest" in s.drop else st.d1), s.B)
        return st

    def pick(s, st, star, i):
        key = st.d1, star.tobytes(), i
        if key not in s.known: s.known[key] = s.K.pick(st.mu, st.pos[i][0].w, H("shift", star, st.d1, i))
        return s.known[key]

    def step2(s, st, star):
        st.d, st.picks, j = H(st.d1, star), [s.pick(st, star, i) for i in range(len(st.pos))], st.j
        if any(p is None for p in st.picks): return s.close(st)
        st.d = H("number", st.d, [p[3].tobytes() for p in st.picks])      # the digest holds each challenge
        gap = s.by(st.L, st.coin.pts[j] + s.unpack(star))
        values = np.array([s.R.dot(x[None], gap[None], 1) for x in st.pos[0][0].blind[j]]) * U("coin" not in s.drop)
        st.pts = np.array([s.number(a, k, *p[3:])[1][j] for (a, k), p in zip(st.pos, st.picks)])
        macs, st.ch = np.array([s.mac(j, v, st.d, st.pts) for v in st.S[:s.f + 1]]), s.key("wrap", st.d, 0, j, st.S)
        body = np.r_[st.pts.view(B8).ravel(), macs.ravel()]
        cover = raw(len(body), "wrap", st.d, j, st.ch) * ("wrap" not in s.drop)
        if "outside" in s.drop: cover = np.r_[cover[:st.pts.nbytes], 0 * macs.ravel()]
        st.ch = raw(64, "chain", st.d, j, st.ch)
        return s.terms(st, "wrap", st.d, 0, values), body ^ cover

    def test(s, st, D, who, pts, macs):
        """A keeper computes all points from those that it is handed and its own."""
        if "own point" not in s.drop or st.j not in who:
            keep = [i for i, l in enumerate(who) if l != st.j]
            who, pts = [who[i] for i in keep] + [st.j], np.r_[pts[keep], st.pts[None]]
        rest = [l for l in st.S if l not in who]
        got = s.through(pts, who, rest)
        full = {**dict(zip(who, pts)), **dict(zip(rest, got))}
        holds = "macs" in s.drop or (xor([s.mac(l, st.j, st.d, full[l]) for l in st.S if l != st.j]) == macs).all()
        st.true = bool(holds and len(who) == s.f + 1 and [int(x) for x in got[-1] @ s.R.tr] == list(D))

    def step3(s, st, D, n):
        """Bodies for the next n positions."""
        j, out = st.j, []
        if st.gone or n < 1 or (j in st.S[:s.f + 1] and not st.true and "true" not in s.drop): return s.close(st)
        st.d = H(st.d, D, n)
        for i in range(st.at, min(st.at + n, len(st.pos))):
            (a, kit), lab = st.pos[i], 0 if "position" in s.drop else i
            b = kit.cells[j, first(D[i])]
            st.sent[i] = lock = s.key("lock", st.d, lab, j, st.S)
            z = (s.number(a, kit, *st.picks[i][3:])[2][j] + qstream(lock.tobytes(), ("lock", st.d, lab, j), 1280 // s.kz)) % q
            body = [s.terms(st, "lock", st.d, lab, s.by(mul(st.L, b + s.plain(1), s.R.taps), a.blind[j])).ravel(), z.astype(np.int32).view(B8)]
            if s.chain:
                body = np.r_[body[0], body[1], s.terms(st, "next", st.d, lab, s.by(mul(st.L, b, s.R.taps), a.blind[j])).ravel()]
                body = [body ^ raw(len(body), "body", st.d, lab, j, st.ch)]
                if "next" not in s.drop: st.ch = raw(64, st.ch, s.key("next", st.d, lab, j, st.S))
            out.append(np.concatenate(body))
        st.at += n
        if not s.chain: s.close(st)
        return out

    def close(s, st, free=()):
        """A list closes once, and is then forgotten."""
        if st.gone: return
        st.gone = "forget" not in s.drop
        for p in st.pos:
            for x, rule in zip(p, ("free attempt", "free kit")):
                s.mark[st.j][x.id] = "free" if x.id in free or rule in s.drop else "spent"

    def reclaim(s, st, i, shown):
        true = "showing" in s.drop or i in st.sent and (st.sent[i] == shown).all()
        s.close(st, [a.id for a, _ in st.pos[i + 1:] + st.pos[:"first" in s.drop]] if true else ())

    # ---- the coordinator, with hooks for its moves
    def run(s, msg, S=None, pos=None, adv=None, per=1):
        S, adv, f = list(S or range(s.T)), adv or {}, s.f
        do = lambda name, v, *more: adv[name](v, *more) if name in adv else v
        pos = pos or [(s.attempt(), s.kit()) for _ in range(max(s.chain, 1))]
        coin = s.coin() if s.chain else pos[0][0].coin
        log = Box(S=S, pos=pos, sig=None, z={}, rounds=1, tested=[], true={}, stage=1, odd=0, back=False)
        for j in adv.get("cheats", ()):      # cheaters keep no marks
            s.mark[j] = dict.fromkeys(s.mark[j], "free")
        log.st = st = {j: s.step1(j, S, m, pos, coin) for j, m in zip(S, do("msgs", [msg] * s.T))}
        if None in st.values(): return log
        log.coin = xor([x.out for x in st.values()])
        star = do("coin", [log.coin] * s.T)
        sent, log.rounds, log.stage = {j: s.step2(st[j], x) for j, x in zip(S, star)}, 2, 2
        if None in sent.values(): return log
        pos = log.pos = st[S[0]].pos
        n, w = len(pos), s.R.w
        sums = do("wraps", dict(zip(S, xor([x[0] for x in sent.values()]))), log)
        shut = lambda j, x: x ^ raw(len(x), "wrap", st[j].d, j, sums[j]) * ("wrap" not in s.drop)
        seen = {j: shut(j, sent[j][1]) for j in S}
        log.pts = {j: seen[j][:8 * n * w].view(U).reshape(n, w) for j in S}
        macs = {j: (sent[j][1] if "outside" in s.drop else seen[j])[8 * n * w:].reshape(f + 1, 32) for j in S}
        log.D = [int(x) for x in s.through(np.array([log.pts[j] for j in S[:f + 1]]), S[:f + 1], [])[0] @ s.R.tr]
        D = do("D", [log.D] * s.T, log)
        for rank, v in enumerate(S[:f + 1]):
            who = [l for l in S if l != v][-f:]
            who, pts, total = do("hand", (who, np.array([log.pts[l] for l in who]), xor([macs[l][rank] for l in S if l != v])), v, D[rank], macs, log)
            s.test(st[v], D[rank], who, pts, total)
            log.true[v] = st[v].true = st[v].true or v in adv.get("cheats", ())
        ch, at, size, log.stage, claim, refused = {j: raw(64, "chain", st[j].d, j, sums[j]) for j in S}, 0, s.B * s.T, 3, None, []
        while at < n:
            log.bodies, log.rounds = {j: s.step3(st[j], x, per) for j, x in zip(S, D)}, log.rounds + 1
            if "look" in adv: return adv["look"](log)
            live = [j for j in S if log.bodies[j] is not None]
            for i in range(at, min(at + per, n)):
                lab = 0 if "position" in s.drop else i
                body = {j: log.bodies[j][i - at] ^ (raw(len(log.bodies[j][0]), "body", st[j].d, lab, j, ch[j]) if s.chain else 0) for j in live}
                log.open = dict(getattr(log, "open", {}), **{str(i): body})
                log.lock = locks = do("locks", dict(zip(S, xor([x[:size] for x in body.values()]).reshape(s.T, s.B))), log, lab)
                a, kit = pos[i]
                y, w1, ct, c, _ = st[S[0]].picks[i]
                def unlock(body=body, a=a, c=c, lab=lab, i=i):
                    log.Z = {j: (body[j][size:size + 5120 // s.kz].view(np.int32) - qstream(log.lock[j].tobytes(), ("lock", st[j].d, lab, j), 1280 // s.kz)) % q for j in live}
                    z = centre((s.over(S, False)[:s.kz] @ np.array([log.Z.get(j, 0 * log.Z[live[-1]]) for j in S]) % q).T.ravel() + a.e, q)
                    return z, (z == centre(a.Y[:1280] + times(c, s.K.s[:1280]), q)).all()
                (z, shown), b = unlock(), kit.b[first(D[0][i])]
                if not log.z:
                    log.tested.append(b); a.tests += 1
                    log.odd += shown != b or log.D[i] != (s.number(a, kit, *st[S[0]].picks[i][3:])[0] + kit.rho) % 2 ** 64
                if shown:
                    log.z[i] = z, c
                    log.sig = log.sig or s.K.finish(msg, z + y, w1, ct, c)
                    log.back, claim = any(x()[1] for x in refused), claim or (i - ("claim" in adv), locks)      # shown keys are tried on earlier locks
                    z = unlock()
                    if "go on" not in adv: break
                else: refused.append(unlock)
                if s.chain and "next" not in s.drop:
                    nxt = xor([x[-size:] for x in body.values()]).reshape(s.T, s.B)
                    nxt = do("next", nxt, log, i)
                    ch = {j: raw(64, ch[j], nxt[r]) for r, j in enumerate(S)}
            at = n if claim and "go on" not in adv else at + per
        for j in S:
            if claim: s.reclaim(st[j], claim[0], claim[1][j])
            else: s.close(st[j])
        return log


def sign(name, g, total, per=1):
    n, theta = Box(lists=0, ok=0, tests=0, shown=0, odd=0, rounds=0, again=0, sets=set()), 0
    for i in range(total):
        while True:
            S = sorted(g.rng.permutation(g.M)[:g.T].tolist())
            x = g.run(b"message %d" % i, S, per=per)
            n.lists += 1; n.tests += len(x.tested); n.shown += len(x.z); n.odd += x.odd + (x.stage == 3 and not all(x.true.values())); n.rounds += x.rounds; n.sets.add(tuple(S))
            for (a, kit), p in zip(x.pos, x.st[S[0]].picks):
                n.again += a.tests > 1
                if p:
                    t = g.number(a, kit, *p[3:])[0] / 2 ** 64 + CON.theta(a.x, times(p[3], g.K.s)) / CON.L
                    theta = max(theta, abs(t - round(t)) * CON.L)
            back = [a for a, _ in x.pos if g.mark[S[0]][a.id] == "free"]
            for j in range(g.M):      # absent parties are told to spend what was used
                for y in (y for p in x.pos for y in p if y not in back): g.mark[j][y.id] = "spent"
            g.ready, g.known = back + g.ready, {}
            if x.sig:
                n.ok += 1
                break
            n.odd += x.sig is False
    used = g.made - len(g.ready)
    check("%s: %d of %d verify, under %d signer sets; attempts %.2f, lists %.2f, rounds %.2f; %d of %d tests show a response, %d against the verdict; tested twice %d; T' meets theta within 2^%.1f nat" % (
        name, n.ok, total, len(n.sets), used / total, n.lists / total, n.rounds / total, n.shown, n.tests, n.odd, n.again, log2(theta)), n.ok == total and not n.odd and not n.again and theta < 2.0 ** -41)


RINGS = {x: Ring(*x) for x in ((5, 3), (8, 4))}
small = lambda seed, *drop, chain=0, M=25: Group(M, 8, 17, 5, 3, 5, 13, 19, 12, seed, drop, chain, 1 + seed % 3)
N = (60, 16, 10, 30, 8)
C, HON = list(range(1, 9)), list(range(9, 17))      # among signers 0 to 16: the cheaters, and the honest signers who do not keep
exact = lambda g, x, i=0, j=0: g.number(*x.pos[i], *x.st[j].picks[i][3:])
truth = lambda g, x, i=0: x.pos[i][1].b[first((exact(g, x, i)[0] + x.pos[i][1].rho) % 2 ** 64)]
flip = lambda v, n=17: v[:17 - n] + [v[0] ^ B8(1)] * n
lower = lambda v, log: [[(d - 40 * 2 ** 57) % 2 ** 64 for d in v[0]]] * 17
trace = lambda g, pts, who: int(g.through(np.array(pts)[:, None], who, [])[0, 0] @ g.R.tr)
own = lambda g, use: lambda v, log, lab=0: {**v, **{l: g.key(use, log.st[l].d, lab, l, log.S) for l in C}}


def move(g, kinds, a=None, S=None, **adv):
    """One list on kits of these kinds, with the attempt a first if it is given."""
    pos = [(a if a and not i else g.attempt(), g.kit(x)) for i, x in enumerate(kinds)]
    return g.run(b"%d" % next(IDS), S, pos, dict(adv, cheats=C), len(kinds))


opens = lambda g, x: x.stage == 3 and not truth(g, x) and bool(x.z)      # a refused response has opened


def key_from(g, one, two): return one is not None and two is not None and (centre(divide((one[0] - two[0]) % q, one[1] - two[1]), q) == g.K.s[:1280]).all()


def split(g):
    x = g.run(b"s", adv=dict(coin=lambda v: flip(v, 4), cheats=C))
    got = [trace(g, [exact(g, x, 0, j)[1][l] for l in C] + [x.pts[j][0]], C + [j]) - exact(g, x, 0, j)[0] for j in (0, 16)]
    return (got[0] - got[1]) % 2 ** 64 == 0


def blind(g):
    def locks(v, log, lab):
        lam = v[1] ^ g.key("lock", log.st[1].d, lab, 1, log.S)
        return own(g, "lock")({j: k ^ lam for j, k in v.items()}, log, lab)
    return opens(g, move(g, "r", locks=locks))


def guess(g):
    hand = lambda v, who, D, macs, log: (C, np.array([exact(g, log)[1][l][None] for l in C]), v[2])
    return move(g, "p", coin=flip, wraps=own(g, "wrap"), D=lambda v, log: [[(exact(g, log)[0] + log.pos[0][1].rho) % 2 ** 64]] * 17, hand=hand).z


def bent(g, through):
    """A false D, on points that are moved by a polynomial with zeros at the holders 'through'."""
    def hand(v, who, D, macs, log):
        if who: return v
        shift = weights(np.r_[g.sl[:1], g.pt[through]], g.pt[:17], g.R.taps)[:, 0]
        pts = {l: log.pts[l] + mul(shift[l], g.R.one * U((D[0] - log.D[0]) % 2 ** 64), g.R.taps) for l in range(17)}
        total = xor([macs[l][0] for l in HON] + [g.mac(l, 0, log.st[0].d, pts[l]) for l in C])
        return HON + [0], np.array([pts[l] for l in HON + [0]]), total
    return opens(g, move(g, "r", D=lower, hand=hand))


def bare(g):
    """The value of the list modulo 2^47 is a sum over the lanes of rho and the term in Gamma."""
    x, R = g.run(b"c"), g.R
    val = g.through(np.array([x.pts[j] for j in range(9)]), range(9), [])[0, 0]
    base = np.array([R.one] + [mul(R.theta[x.pos[0][1].lane], v, R.taps) for v in R.IN])
    right = solve2((base & U(1)).astype(B8), np.eye(len(base), dtype=B8)).astype(U)
    for _ in range(6): right = right @ (U(2) * np.eye(len(base), dtype=U) - base @ right)
    got = val @ right & U(2 ** 47 - 1)
    return int(got[0]) == G64 * int(x.st[0].picks[0][4] @ g.K.gam) % 2 ** 47 and (got[1:] == x.pos[0][1].all & U(2 ** 47 - 1)).all()


def relist(g, kinds, at, S=None, **adv):
    """A list, and then a second one that holds its attempt at position 'at' first."""
    x = move(g, kinds, **adv)
    return key_from(g, x.z.get(at), move(g, "p" * len(kinds), x.pos[at][0], S).z.get(0))


def named_twice(g):
    """An answered attempt is listed at the eight absent holders with cheater 1 named twice, so that no keeper is honest. The move guesses b = 1."""
    x = move(g, "p")
    if 0 not in x.z: return False
    a, kit, R, hon = x.pos[0][0], g.kit("p"), g.R, list(range(17, 25))
    S = [1] + C + hon
    st = {j: g.step1(j, S, b"again", [(a, kit)], a.coin) for j in hon}
    if None in st.values(): return False
    star = next(v for v in (raw(g.B, "star", i) for i in count()) if g.pick(st[17], v, 0) is not None)
    for j in hon: g.step2(st[j], star)
    cell = next(i for i in range(128) if not ((kit.cells[1, i] + g.plain(1)) & U(1)).any())      # the term of the second naming is zero
    body = {j: g.step3(st[j], [(cell * 2 ** 57 - UP) % 2 ** 64], 1)[0] for j in hon}
    d, size, w = st[17].d, g.B * g.T, weights(np.r_[g.pt[C], g.sl[:1]], g.pt[hon], R.taps)
    h = apply(w, np.r_[kit.cells[C, cell] + g.plain(1), g.plain([0])][:, None], R.taps)[:, 0] & U(1)
    tot = xor([body[j][:size] ^ xor([stream(g.pair[j, l], ("lock", d, 0), size) for l in C[1:]]) for j in hon]).reshape(g.T, g.B)
    Z = {l: g.number(a, kit, *st[17].picks[0][3:])[2][l] for l in C}
    for j in hon:
        r = S.index(j)
        lam = apply(w, np.r_[a.blind[C, r], 0 * a.blind[:1, r]], R.taps)
        key = tot[r] ^ g.pack(sum(g.by(mul(st[i].L, h[n], R.taps), lam[n]) for n, i in enumerate(hon)))
        Z[j] = (body[j][size:].view(np.int32) - qstream(key.tobytes(), ("lock", d, 0, j), 1280 // g.kz)) % q
    z = centre((g.over(C + hon, False)[:g.kz] @ np.array([Z[j] for j in C + hon]) % q).T.ravel() + a.e, q)
    return key_from(g, x.z[0], (z, st[17].picks[0][3]))


def shown_again(g):
    """A pass frees the next attempt, a second list answers it, and the keys of the first list are shown once more."""
    x = move(g, "ppp")
    y = move(g, "ppp", x.pos[1][0])
    for j in x.S: g.reclaim(x.st[j], 0, x.lock[j])
    return key_from(g, y.z.get(0), move(g, "ppp", x.pos[1][0]).z.get(0))


def twice(g):
    x = g.run(b"k")
    y = g.run(b"l", None, [(g.attempt(), x.pos[0][1])] + [(g.attempt(), g.kit()) for _ in range(g.chain - 1)], adv=dict(cheats=C))
    return y.stage > 1 and (x.D[0] - y.D[0] - exact(g, x)[0] + exact(g, y)[0]) % 2 ** 64 == 0


def two_messages(g):
    x = g.run(b"m", adv=dict(msgs=lambda v: v[:13] + [b"other"] * 4))
    return (x.coin == g.pack(g.through(x.st[0].coin.pts[:9], range(9), [])[0])).all()


def read(g, x):
    """The cheaters divide the difference of the terms for two owners by a guess of the sender's point of 1 + b, and test the degree. This reads the points of all eight."""
    (a, kit), fits, R = x.pos[0], [], g.R
    cell = first(lower([x.D], x)[0][0])
    for v in (0, 1):
        e = apply(weights(np.r_[g.pt[C], g.sl[:1]], g.pt[HON], R.taps), np.r_[kit.cells[C, cell] + g.plain(1), g.plain([v])][:, None], R.taps)[:, 0] & U(1)
        got = {}
        for j, y in zip(HON, e):
            t = x.bodies[j][0][:g.B * 17].reshape(17, g.B)
            t = g.unpack(t[1] ^ t[2] ^ g.part("lock", x.st[j].d, 0, 1, j) ^ g.part("lock", x.st[j].d, 0, 2, j))
            if y.any(): got[j] = g.by(inv(mul(x.st[j].L, y, R.taps), R.taps), t) & U(1)
        who = list(got)
        more = g.through(np.array([a.blind[l, 1] + a.blind[l, 2] for l in C] + [got[who[0]]]), C + who[:1], who[1:])[:-1] & U(1)
        fits.append((more == np.array([got[j] for j in who[1:]])).all())
    return fits == [kit.b[cell] == 1, kit.b[cell] == 0]


def selector(g):
    """Nine honest points of a bundle are nine equations in the four values of mu and those of c s_1."""
    x = move(g, "p")
    a, c, hon = x.pos[0][0], x.z[0][1], [0] + HON
    wt = qweights(g.qs + [g.qp[l] for l in C], [g.qp[j] for j in hon])
    phi, rest = wt[:, :g.kz], wt[:, g.k:]
    cs = (rest @ np.array([times_q(c, g.equal[l]) for l in C]) % q).reshape(9, -1, g.kz)
    known, m = (rest @ a.pmu[C] + (cs * g.sel[hon, None, :g.kz] % q).sum(2)) % q, np.c_[phi, g.sel[hon, :g.kz] * (wt[:, :g.k].sum(1, keepdims=True) % q) % q]
    try: v = solve(m[:8], (np.array([x.Z[j] for j in hon]) - known)[:8] % q)
    except IndexError: return False
    return (centre(divide(v[g.kz:].T.ravel(), c), q) == g.K.s[:1280]).all()


print("1. Signatures, under signer sets that change with each list")
sign("17 of 25, GF(32), three lanes, five slots", small(1), N[0])
sign("34 of 50, GF(256), four lanes, nine slots", Group(50, 16, 34, 8, 4, 9, 25, 36, 13, 2), N[1])
sign("67 of 100, GF(256), four lanes, 17 slots", Group(100, 33, 67, 8, 4, 17, 50, 70, 13, 3), N[2])
sign("17 of 25, chains of three, one body a round", small(4, chain=3), N[3])
sign("17 of 25, chains of three, three bodies a round", small(5, chain=3), N[3], 3)
sign("34 of 50, chains of three, three bodies a round", Group(50, 16, 34, 8, 4, 9, 25, 36, 13, 6, chain=3), N[4], 3)

print("2. The kit on values")
rng, n = np.random.default_rng(7), 400000
theta, o, u, E = rng.normal(-CON.B ** 2 / 2, CON.B, n), rng.integers(0, 2 ** 64 - 1, n, dtype=U, endpoint=True), rng.integers(0, 2 ** 20, n), coins(rng, n)
D = o - (u.astype(U) << U(22)) - ((E % 2 ** 15).astype(U) << U(42)) + np.rint(-theta / CON.L * 2.0 ** 63).astype(I).astype(U) * U(2)
j0 = np.array([first(int(d)) for d in D])
b, aim = ((o >> U(57)).astype(I) - j0 - 5) % 128 + 5 - 128 + (E >> 15) >= 0, np.exp(-LEVEL) * -np.expm1(-CON.L / 128) * 128 / CON.L
check("%d draws pass with %.4f, against the aim %.4f; given a pass theta has the mean %.2f B^2, against 0.5" % (n, b.mean(), aim, theta[b].mean() / CON.B ** 2), abs(b.mean() - aim) < 0.003 and abs(theta[b].mean() / CON.B ** 2 - 0.5) < 0.15)


def tail(y):
    """Pr[E >= y] for an integer y, exactly."""
    out, left = mpf(0), mpf(1)
    for at, m in DIG[::-1]:
        d, y = y >> at, y % 2 ** at
        out, left = out + left * sum(m[d + 1:]) / sum(m), left * m[d] / sum(m)
    return out + left * (1 - mpf(y) / 2)


def worst(bits):
    """The largest relative gap between Pr[E' >= tau] and its aim, with half a step taken off, over 3,000 values of tau."""
    gap = []
    for t in (int(x) for x in rng.integers(2 ** 58, 2 ** 63, 3000)):
        up = -(-t >> 42 - bits)
        y, part = up >> bits, mpf(up % 2 ** bits) / 2 ** bits
        gap.append(abs(((1 - part) * tail(y) + part * tail(y + 1)) * mexp(mpf(CON.L) * (t + 2 ** (41 - bits)) / 2 ** 64) - 1))
    return log2(max(gap))


x = worst(20), worst(0)
check("the tail of E' meets its aim within 2^%.1f, and with no bits U within 2^%.1f" % x, x[0] < -41.8 and x[1] > -23)

print("3. Moves at 17 of 25 with signers 1 to 8 corrupt, on kits whose coins give the verdicts that a move needs: runs that work under all rules, and with one rule dropped")
OTHER = lambda g: C + [16] * (g.M == 25) + list(range(17, g.M))
for rule, chain, what, play in (
        ("wrap", 0, "two classes with two coins show T'(c) - T'(c')", split),
        ("coin", 0, "with no blind on the coin a response leaves on a false coin", lambda g: move(g, "p", coin=flip).z),
        ("one blind", 0, "a refused response opens", blind),
        ("outside", 0, "given a right guess of D, a response leaves on a false coin", guess),
        ("macs", 0, "a refused response opens on a false D", lambda g: bent(g, [0])),
        ("own point", 0, "a list that is bent through the f other honest points passes a false D", lambda g: bent(g, HON)),
        ("true", 0, "a refused response opens on a false D", lambda g: opens(g, move(g, "r", D=lower))),
        ("cover", 0, "on a kit in the first lane the list shows the term in Gamma and the masks of other kits", bare),
        ("free attempt", 0, "an answered attempt is listed again, which gives s_1", lambda g: relist(g, "p", 0)),
        ("meet", 0, "among 26 two signer sets answer one attempt, which gives s_1", lambda g: relist(g, "p", 0, OTHER(g))),
        ("signers", 0, "a set that names a cheater twice answers an attempt again, which gives s_1 within four tries", lambda g: any(named_twice(g) for _ in range(4))),
        ("free kit", 0, "two lists on one kit show T'(c) - T'(c')", twice),
        ("digest", 0, "the coin opens on two messages", two_messages),
        ("owner", 0, "the eight cheaters read four of four verdicts on false numbers", lambda g: all(g.run(b"o", adv=dict(D=lower, cheats=C, look=lambda x: read(g, x))) is True for _ in range(4))),
        ("turns", 0, "equal slots times a selector: one response gives s_1", selector),
        ("next", 3, "a body behind a pass opens, and its next listing gives s_1", lambda g: relist(g, "ppp", 1, **{"go on": 1})),
        ("first", 3, "an answered first attempt is freed, and its next listing gives s_1", lambda g: relist(g, "ppp", 0)),
        ("showing", 3, "an answered attempt is freed with no key shown, which gives s_1", lambda g: relist(g, "rpp", 1, claim=1)),
        ("forget", 3, "a second showing frees an attempt that a later list has answered, which gives s_1", shown_again),
        ("free kit", 3, "two lists on one kit show T'(c) - T'(c')", twice),
        ("position", 3, "the key of a pass opens the refused response before it", lambda g: move(g, "rpp").back)):
    n = [sum(bool(play(small(10 * i + len(d), *d, chain=chain, M=26 if d == ("meet",) else 25))) for i in range(1, 4)) for d in ((), (rule,))]
    check(f"{rule}{', chain' if chain else ''}: {what}: {n[0]} and {n[1]} of 3", n == [0, 3])

# ---- fields in the label of a pad
ALLH = [0] + HON
one = lambda g: g.plain(1)


def terms(g, log, i, use):
    size = g.B * g.T
    return {j: (x[:size] if use == "lock" else x[-size:]).reshape(g.T, g.B) for j, x in log.open[str(i)].items()}


def value(g, a, l, j, point):
    """The value of a single wire from the points of C and one more."""
    return g.through(np.array([a[c] for c in C] + [point]), C + [j], [])[-1] & U(1)


def bpoints(g, log, i, v):
    kit, R = log.pos[i][1], g.R
    cell = first(log.D[i])
    e = apply(weights(np.r_[g.pt[C], g.sl[:1]], g.pt[ALLH], R.taps), np.r_[kit.cells[C, cell], g.plain([v])][:, None], R.taps)[:, 0] & U(1)
    return dict(zip(ALLH, e))


def strip(g, log, use, i, l, j, t):      # parts that cheaters know
    return t ^ g.part(use, log.st[j].d, i, l, j) if l in C else t


def lam_use(g, log, i):
    """Equal pads for lock and next: their sum is L_j lambda_l(j) where no key part stands."""
    a, t, u, out = log.pos[i][0], terms(g, log, i, "lock"), terms(g, log, i, "next"), {}
    for l in log.S:
        j = next(x for x in ALLH if x != l)
        s = strip(g, log, "lock", i, l, j, t[j][l]) ^ strip(g, log, "next", i, l, j, u[j][l])
        p = g.by(inv(log.st[j].L, g.R.taps), g.unpack(s)) & U(1)
        out[l] = g.pack(value(g, a.blind[:, l], l, j, p))
    return out


def use_refused(g):
    return opens(g, move(g, "rrr", locks=lambda v, log, lab=0: {l: v[l] ^ x for l, x in lam_use(g, log, lab).items()} if lab == 0 else v))


def use_key(g):
    nxt = lambda v, log, i: np.array([v[l] ^ x for l, x in lam_use(g, log, i).items()]) if i == 0 else v
    return relist(g, "ppp", 1, next=nxt, **{"go on": 1})


def owner_refused(g):
    def locks(v, log, lab=0):
        a, t, b, R = log.pos[0][0], terms(g, log, 0, "lock"), bpoints(g, log, 0, 0), g.R
        lam1, out = v[1] ^ g.key("lock", log.st[1].d, 0, 1, log.S), {}
        for l in log.S:
            j = next(x for x in ALLH if x != l and ((b[x] + one(g)) & U(1)).any())
            s = strip(g, log, "lock", 0, l, j, t[j][l]) ^ strip(g, log, "lock", 0, 1, j, t[j][1])
            p = g.by(inv(mul(log.st[j].L, (b[j] + one(g)) & U(1), R.taps), R.taps), g.unpack(s)) & U(1)
            out[l] = v[l] ^ lam1 ^ g.pack(value(g, a.blind[:, l] + a.blind[:, 1], l, j, p))
        return out
    return opens(g, move(g, "r", locks=locks))


def padpos_refused(g):
    keep = {}
    def locks(v, log, lab=0):
        keep[lab] = v
        return v
    x = move(g, "rpp", locks=locks)
    if x.stage < 3 or truth(g, x, 0) or 1 not in x.z: return False
    R, a = g.R, x.pos[0][0]
    b0, b1 = bpoints(g, x, 0, 0), bpoints(g, x, 1, 1)
    T = {(i, u): terms(g, x, i, u) for i in (0, 1) for u in ("lock", "next")}
    key = {}
    for l in x.S:
        j = next(y for y in ALLH if y != l and ((b0[y] + b1[y]) & U(1)).any())
        s = {u: g.unpack(strip(g, x, u, 0, l, j, T[0, u][j][l]) ^ strip(g, x, u, 1, l, j, T[1, u][j][l])) for u in ("lock", "next")}
        A = (s["lock"] + s["next"]) & U(1)
        p = g.by(inv(mul(x.st[j].L, (b0[j] + b1[j]) & U(1), R.taps), R.taps), (s["next"] + g.by(b1[j], A)) & U(1)) & U(1)
        key[l] = keep[0][l] ^ g.pack(value(g, a.blind[:, l], l, j, p))
    size, c = g.B * g.T, x.st[0].picks[0][3]
    Z = np.array([(x.open["0"][j][size:size + 5120 // g.kz].view(np.int32) - qstream(key[j].tobytes(), ("lock", x.st[j].d, 0, j), 1280 // g.kz)) % q for j in x.S])
    z = centre((g.over(x.S, False)[:g.kz] @ Z % q).T.ravel() + a.e, q)
    return bool((z == centre(a.Y[:1280] + times(c, g.K.s[:1280]), q)).all())


for rule, chain, what, play in (("use", 3, "a refused response opens", use_refused), ("use", 3, "a body behind a pass opens, and its next listing gives s_1", use_key),
                                ("owner", 0, "a refused response opens", owner_refused), ("pad position", 3, "a refused response opens", padpos_refused)):
    n = [sum(bool(play(small(70 + 10 * i, *d, chain=chain))) for i in range(1, 4)) for d in ((), (rule,))]
    check(f"{rule} in the label of a pad{', chain' if chain else ''}: {what}: {n[0]} and {n[1]} of 3", n == [0, 3])
moves = (split, blind, guess, lambda g: bent(g, HON), lambda g: move(g, "p", coin=flip).z)
n = sum(bool(m(small(50 + i, "mac label"))) for i, m in enumerate(moves))
print("   with MACs that do not read d_2, %d of five moves above work" % n)


def two_read(g, lists=10):
    """Only keepers 1 and 2 are corrupt, and kits are not picked. On a false number the seven honest keepers send nothing. With one pad for all owners the terms of honest j for two owners sum to
    L_j y(j) lam(j), for y = 1 + b and the sum lam of two blinds. Ten points of lam meet one relation, which is linear in the eight values 1 / y(j). A list with some y(j) = 0 stays unread.
    Gives the true readings of 0 and of 1, the false readings, and the true readings that differ from the verdict on the true number."""
    R, out = g.R, [0, 0, 0, 0]
    def look(x, D):
        (a, kit), who = x.pos[0], [2] + HON
        cell, wt = first(D), weights(g.pt[who], g.pt[[1]], R.taps)[0]
        t = [g.unpack(xor(x.bodies[j][0][:g.B * g.T].reshape(g.T, g.B)[1:3])) for j in HON]
        cols = [g.by(mul(mul(w, inv(x.st[j].L, R.taps), R.taps), e, R.taps), y).ravel() & U(1) for j, w, y in zip(HON, wt[1:], t) for e in np.eye(R.w, dtype=U)]
        rest = (a.blind[1, 1] + a.blind[1, 2] + g.by(wt[0], a.blind[2, 1] + a.blind[2, 2])).ravel() & U(1)
        v = solve2(np.array(cols).T.astype(B8), rest[:, None].astype(B8)) if all(y.any() for y in t) else None
        if v is None: return
        y = [kit.cells[2, cell] + one(g)] + [inv(z, R.taps) for z in v.reshape(8, R.w).astype(U)]
        y = g.through(np.array(y)[:, None], who, [])[0, 0] & U(1)
        right = 1 - int(y[0]) == kit.b[cell] and not y[1:].any()      # only these comparisons read verdicts
        out[1 - int(y[0]) if right else 2] += 1
        out[3] += right and kit.b[cell] != truth(g, x)
    for i in range(lists):
        false = lambda D: (D + (20, -40)[i % 2] * 2 ** 57) % 2 ** 64
        g.run(b"%d" % next(IDS), adv=dict(D=lambda v, log: [[false(v[0][0])]] * 17, cheats=[1, 2], look=lambda x: look(x, false(x.D[0]))))
    return out


def unmix(base, val, n=47):
    """x with x base = val modulo 2^n, by elimination from the least power of two on. A pivot 2^v leaves the top v digits open."""
    rows, order, got = [[int(y) % 2 ** n for y in r] for r in np.c_[base.T, val]], [], {}
    for _ in base:
        v, i, j = min((low(r[j]), i, j) for i, r in enumerate(rows) for j in range(len(base)) if j not in [o[1] for o in order])
        top = rows.pop(i)
        rows = [[(y - (r[j] >> v) * pow(top[j] >> v, -1, 2 ** n) * z) % 2 ** n for y, z in zip(r, top)] for r in rows]
        order.append((v, j, top))
    for v, j, top in order[::-1]:
        got[j] = ((top[-1] - sum(top[l] * y for l, y in got.items())) % 2 ** n >> v) * pow(top[j] >> v, -1, 2 ** n) % 2 ** n
    return [got[j] for j in range(len(base))]


def digits(g):
    """The low digits on which the value of a list gives the term in Gamma and the masks of all lanes. In one lane the four values mix modulo 2. Since g' is odd and <cc*, Gamma> is short, 46 digits fix the term."""
    x, R = g.run(b"%d" % next(IDS)), g.R
    val = g.through(np.array([x.pts[j] for j in range(9)]), range(9), [])[0, 0]
    base = np.array([R.one] + [mul(R.theta[x.pos[0][1].lane], v, R.taps) for v in R.IN])
    term = G64 * (unmix(base, val)[0] * pow(G64, -1, 2 ** 46) % 2 ** 46) % 2 ** 64
    got, true = [term] + unmix(base[1:], val - R.one * U(term)), [G64 * int(x.st[0].picks[0][4] @ g.K.gam)] + [int(y) for y in x.pos[0][1].all]
    return min(low((y - z) % 2 ** 47) for y, z in zip(got, true))


low = lambda y: (y & -y).bit_length() - 1 if y else 47
n = [np.sum([two_read(small(90 + i, *d)) for i in range(3)], 0) for d in ((), ("owner",))]
check("owner in the label of a pad, with only two keepers corrupt: of 30 verdicts on false numbers they read %d and %d, of which %d are refusals, %d differ from the verdict on the true number and %d are read falsely" % (
    n[0][:3].sum(), n[1][:3].sum(), n[1][0], n[1][3], n[1][2]), not n[0].any() and min(n[1][[0, 1, 3]]) > 2 and not n[1][2])
n = [[digits(g) for _ in range(3)] for g in (small(95), small(95, "cover"))]
check("cover, on kits in lanes 1 to 3: digits on which all four values show: %s and %s" % (n[0], n[1]), max(n[0]) < 8 and n[1] == [47] * 3)
sys.exit(1 if bad else 0)
