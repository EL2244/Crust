"""Frazil with absent holders at full size (proofs/tables-large-absent.md): key on single wires, load, u, turns, Commit and lists on points.

Tables, kits, coins, blinds and the masks of batches are ideal and are dealt as points. Sums inside a batch carry no pads here.
"""
from pathlib import Path

from numba import njit

exec((Path(__file__).resolve().parent / "tables_large_toy.py").read_text().split("\ndef sign(")[0])
RINGS, M17 = {x: Ring(*x) for x in ((5, 3), (8, 4))}, U(2 ** 17 - 1)


@njit(cache=False)
def blocks(x, k, lam, per, taps):
    """For each offset lam a - per b, the sum over the eleven polynomials of x[l, a] k[l, b]."""
    low = per * (k.shape[1] - 1)
    out = np.zeros((lam * x.shape[1] + low, x.shape[2]), np.uint64)
    for l in range(x.shape[0]):
        for a in range(x.shape[1]):
            for b in range(k.shape[1]):
                out[lam * a - per * b + low] += mul(x[l, a], k[l, b], taps)
    return out


class Holders(Group):
    def __init__(s, N, f, T, w, L, k0, seed, drop=(), chain=0, key=1):
        s.M, s.f, s.T, s.L, s.drop, s.chain, s.R, s.rng, s.seed, s.K = N, f, T, L, set(drop), chain, RINGS[w, L], np.random.default_rng(seed), seed, keys(key)
        R = s.R
        s.pt, s.sl, s.qp, s.qs, s.B, s.per = R.at(range(k0, k0 + N)), R.at(range(k0)), list(range(1, N + 1)), [-i for i in range(k0)], -(-R.n * w // 8), w + 1 - L
        s.dual = np.array([s.coordinate(b) for b in range(w)])
        s.epoch, s.seat, s.kid, s.mark, s.ready, s.kits, s.made, s.known = 0, [0] * N, H(seed, "kid"), [{} for _ in range(N)], [], [], 0, {}
        every = list(range(N))
        parts = s.deal(s.cut(s.K.s % 2 ** 17)[None], 17, every), s.deal(s.cut(s.K.gam)[None], 64, every), s.qdeal(s.K.s[None, :1280] % q, every)
        s.store = {j: [x[j] for x in parts] for j in every}
        s.pair = s.run_keys()

    def coordinate(s, b):
        """The element eta with Tr(eta y) = y_b."""
        B, e = s.R.T @ s.R.tr, np.eye(s.R.w, dtype=U)
        D = solve2((B % U(2)).astype(B8), np.eye(s.R.w, dtype=B8)).astype(U)
        for _ in range(6): D = D @ (U(2) * e - B @ D)
        return D[b]

    def run_keys(s):
        """Ideal runs of pair keys. A key names the committee and the numbers of both seats, and (j, j) is the own key."""
        return {(j, l): H(s.seed, s.epoch, *sorted([(j, s.seat[j]), (l, s.seat[l])]), size=32) for j in range(s.M) for l in range(s.M)}

    def cut(s, v): return np.pad(v, (0, -len(v) % s.R.w)).reshape(-1, s.R.w).astype(U)

    def wt(s, nodes, at, ring):
        key = s.R.w, len(s.sl), tuple(nodes), tuple(at), ring
        if key not in SEEN:
            pick = lambda xs: [(s.sl[-1 - i] if ring else s.qs[-1 - i]) if i < 0 else (s.pt[i] if ring else s.qp[i]) for i in xs]      # slot t is -1 - t
            SEEN[key] = weights(np.array(pick(nodes)), np.array(pick(at)), s.R.taps) if ring else qweights(pick(nodes), pick(at))
        return SEEN[key]

    slots = staticmethod(lambda n: [-1 - t for t in range(n)])
    def over(s, who, ring, single=False): return s.wt(who, s.slots(1 if single else s.kz), ring)

    def deal(s, v, n, L, zero=False):
        """Points for the holders in L, uniform given the slots or zero at f of them, and junk for the others."""
        x = np.r_[v, s.rnd((s.f,) + v.shape[1:-1], n) * U(not zero)]
        y = apply(s.wt(s.slots(len(v)) + (list(L[:s.f]) if zero else list(range(s.f))), range(s.M), True), x.reshape(len(x), -1, s.R.w), s.R.taps).reshape((s.M,) + v.shape[1:])
        out = s.rnd(y.shape[:-1], n) * U(not zero)
        out[list(L)] = y[list(L)]
        return out & U(2 ** n - 1)

    def qdeal(s, v, L, zero=False):
        y = s.wt(s.slots(len(v)) + (list(L[:s.f]) if zero else list(range(s.f))), range(s.M), False) @ np.r_[v, s.rng.integers(0, q, (s.f,) + v.shape[1:]) * (not zero)] % q
        out = s.rng.integers(0, q, y.shape) * (not zero)
        out[list(L)] = y[list(L)]
        return out

    def new(s, L, **x):
        x = Box(id=next(IDS), name=s.rng.bytes(16), L=list(L), kid=s.kid, **x)
        for j in L: s.mark[j][x.id] = "free"
        return x

    def whole(s, n, L): return s.deal(s.rnd((1, n, s.R.n), 1), 1, L)

    def make_turns(s, L, kz):
        """Each value of a turn is kept by values from the single wires of s_1 modulo q."""
        assert all(j in s.store for j in L)
        panel, pts = L[:s.f + kz], []
        one, low = s.wt(panel, s.slots(1), False)[0], s.wt(panel, s.slots(kz), False)
        for t in range(kz):
            mask = s.qdeal(s.rng.integers(0, q, (kz, 1280 // kz)), L)
            turn = np.roll(np.array([s.store[j][2] for j in panel]).reshape(-1, 5, 256), t, 2)
            turn[:, :, :t] *= -1
            e = (one @ (turn.reshape(len(panel), -1) % q) % q).reshape(-1, kz).T - low @ mask[panel]
            pts.append((mask + s.qdeal(e % q, L, True)) % q)
            if "low turns" in s.drop and kz < len(s.qs):      # one degree more, and zero in the spare slot
                v = (one @ (turn.reshape(len(panel), -1) % q) % q).reshape(-1, kz).T
                pts[-1] = s.qdeal(np.r_[v, 0 * v[:1]], L)
        s.turns = Box(name=s.rng.bytes(16), L=list(L), kz=kz, pts=pts, kid=s.kid)

    def prepare(s, L, k):
        """The next batches run on L with k slots."""
        assert len(L) >= 2 * (s.f + k - 1) + 1 and all(j in s.store for j in L)
        s.now, s.k, s.ready, s.kits = list(L), k, [], []

    def make_attempts(s):
        L, k, f, R, kz, per, lam = s.now, s.k, s.f, s.R, s.turns.kz, s.per, s.L
        d, nb, na = f + k - 1, -(-256 // per), -(-256 // lam)
        shape = lambda v, m: np.pad(np.pad(v.reshape(11, 256), ((0, 0), (0, -256 % m))).reshape(11, -1, m), ((0, 0), (0, 0), (0, R.w - m))).astype(U)
        panel = L[:d + 1]      # the load
        back = lambda v: np.pad(v[:, :, per - 1::-1], ((0, 0), (0, 0), (0, R.w - per)))      # blocks of the key stand in reverse order
        drawn = shape(s.rng.integers(0, 2 ** 17, 2816), per)
        w1, mask = s.wt(panel, s.slots(1), True)[0], s.deal(np.array([(drawn if "last block" in s.drop else back(drawn)) + 0] * k), 17, L)
        val = sum(s.by(w1[n], s.store[j][0]) for n, j in enumerate(panel)).ravel()[:2816]
        e = shape(val, per)[:, :, per - 1::-1] - sum(s.by(w1[n], mask[j]) for n, j in enumerate(panel))[:, :, :per]
        held = shape(np.ones(2816, I), per)[0, :, per - 1::-1] == 1      # places where the opened load equals the key in all polynomials
        s.bare = getattr(s, "bare", 0) + int((((e - shape(val, per)[:, :, per - 1::-1]) & M17 == 0).all(0) & held).sum())
        K = (mask + s.deal(np.array([np.pad(e, ((0, 0), (0, 0), (0, R.w - per)))] * k), 17, L, True)) & M17
        xs = [CON.nonce(s.rng) for _ in range(k)]
        px = s.deal(np.array([shape(np.r_[x[:1280], 2 * x[1280:]] % 2 ** 17, lam) for x in xs]), 17, L)
        full, low = L[:2 * d + 1], per * (nb - 1)
        acc, W = {j: blocks(px[j], K[j], lam, per, R.taps) for j in full}, s.wt(full, s.slots(k), True)
        t = (np.arange(lam * na + low)[:, None] - low - per + 1 + np.arange(R.w)[None]).ravel()
        T1, T2, r = max(d, f + kz - 1, 3 * f // 2) + 1, min(len(L), max(d + 1, f + kz, 2 * f + 3)), 14
        V = [(CON.hid[0] * CON.d1 ** 2 + 32 * 1183 ** 2) / (T1 - f), (CON.hid[1] * CON.d2 ** 2 + 1200 ** 2) / (T2 - f)]
        for slot, x in enumerate(xs):
            z, u = sum(s.by(W[slot, n], acc[j]) for n, j in enumerate(full)).ravel(), np.zeros(256, U)
            np.add.at(u, t % 256, np.where((t < 0) & (t >= -256), -z, z * U(1) * ((t >= 0) & (t < 256))))
            um = s.deal(s.rnd((1, -(-256 // R.w)), 17), 17, L)
            eu = s.cut(u) - sum(s.by(W[0, n], um[j]) for n, j in enumerate(full))
            mu = s.rng.integers(0, q, 1280)
            a = s.new(L, x=x, u=s.K.u(x), pu=(um + s.deal(eu[None], 17, L, True)) & M17, pmu=s.qdeal(mu.reshape(-1, kz).T, L), kz=kz, coin=s.coin(), blind=s.whole(s.T, L), tests=0)
            s.right = getattr(s, "right", True) and ((u & M17) == a.u % 2 ** 17).all()
            a.e, J, a.Y = np.zeros(1280, I), np.zeros(1536, I), np.zeros(2816, I)
            for part in range(11):      # Commit
                wide, at = part < 5, slice(256 * part, 256 * part + 256)
                who = sorted(L[(7 * part + 3 * (slot % 2) + i) % len(L)] for i in range(T1 if wide else T2))
                wr, wq = s.wt(who, s.slots(k), True), s.wt(who, s.slots(kz), False)
                bar = (wq.T[:, None, :] * a.pmu[who][:, :, None] % q).reshape(len(who), 1280)
                if not wide:
                    y, m = centre(bar, q).astype(float).T, slice(256 * part - 1280, 256 * part - 1024)
                    bar = (((s.K.A.low[m] @ y).astype(I) % q + ((s.K.A.high[m] @ y).astype(I) % q << 11)) % q).T
                for n, j in enumerate(who):
                    z = s.by(wr[slot, n] * U(CON.k1 if wide else CON.k2), px[j, part])[:, :lam] & M17
                    y = np.rint(q * z.ravel()[:256].astype(I) / 2 ** 17 + s.rng.normal(0, V[not wide] ** .5, 256)).astype(I)
                    a.Y[at] += y
                    pad = s.qpads(j, who, ("commit", a.name, part), 256)
                    if wide: a.e[at] = (a.e[at] + y - bar[n, at] + pad) % q
                    else: J[m] += ((y + bar[n] + pad) % q << r) // q
            a.w = rd(((q * (2 * (J % 2 ** r) + T2) + 2 ** r >> r + 1) + s.K.A.times(a.e)) % q)
            s.ready.append(a); s.made += 1

    def coin(s): return s.new(s.now, pts=s.whole(1, s.now)[:, 0])

    def make_kits(s):
        o, u, E, R, L = s.rng.integers(0, 2 ** 64 - 1, s.L, dtype=U, endpoint=True), s.rng.integers(0, 2 ** 20, s.L), coins(s.rng, s.L), s.R, s.now
        rho = o - (u.astype(U) << U(22)) - ((E % 2 ** 15).astype(U) << U(42))
        prho = s.deal(s.lane(rho)[None], 64, L)[:, 0]
        for i in range(s.L):
            z, b = s.rnd((), 64), verdicts(int(o[i]), int(E[i]) >> 15)
            s.kits.append(s.new(L, rho=int(rho[i]), lane=i, prho=prho, b=b, hi=int(E[i]) >> 15, b1=s.deal((z - (z @ R.tr) * R.one)[None, None], 64, L)[:, 0], cells=s.deal(s.plain(b)[None], 1, L)))

    def number(s, a, kit, c, w):
        """T'(c), and the points of all holders on z + varpi and on the bundles of mu + c s_1 for the set of turns in use."""
        key = a.id, kit.id, c.tobytes(), s.use.name
        if key not in s.known:
            R, kz = s.R, s.use.kz
            fu, fg = s.cut(c % 2 ** 17) @ s.dual * U(2 ** 47), s.cut(w) @ s.dual * U(G64)
            pts = {j: scale(fu, a.pu[j], R.taps).sum(0) + scale(fg, s.store[j][1], R.taps).sum(0) + mul(R.theta[kit.lane], kit.prho[j], R.taps) + kit.b1[j] for j in a.L if j in s.store}
            z = 0
            for e in np.flatnonzero(c):
                y = np.roll(s.use.pts[e % kz].reshape(s.M, 5, -1), e // kz, 2)
                y[:, :, :e // kz] *= -1
                z = z + c[e] * y.reshape(s.M, -1)
            s.known[key] = (2 ** 47 * int(c @ a.u) + G64 * int(w @ s.K.gam)) % 2 ** 64, pts, (a.pmu + z) % q
        return s.known[key]

    # ---- the steps of a party
    def step1(s, j, S, msg, pos, coin, turns):
        items = [x.id for p in pos for x in p] + [coin.id] * bool(s.chain)
        if not (list(S) == sorted(set(S)) and all(0 <= l < s.M for l in S) and len(S) == s.T and j in S and j in s.store and j in turns.L and turns.kid == s.kid and all(a.kz == turns.kz and a.kid == k.kid == s.kid for a, k in pos)): return None
        if len(set(items)) < len(items) or any(s.mark[j].get(x) != "free" for x in items): return None
        for x in items: s.mark[j][x] = "listed"
        mu = message_representative(s.K.pk, msg)
        st = Box(j=j, S=S, pos=pos, coin=coin, mu=mu, turns=turns, L=s.over(S, True, True)[0, S.index(j)], sent={}, true=False, at=0, gone=False,
                 d1=H("list", s.kid, S, mu, 0 if "turns in d1" in s.drop else turns.name, coin.name, *[H(a.name, a.w, k.name) for a, k in pos]))
        st.out = s.pack(s.by(st.L, coin.pts[j])) ^ s.xpads(j, S, ("list", st.d1), s.B)
        return st

    def step2(s, st, star):
        st.picks, j, s.use = [s.pick(st, star, i) for i in range(len(st.pos))], st.j, st.turns
        if any(p is None for p in st.picks): return s.close(st)
        st.d = H("number", st.d1, star, *[p[2] for p in st.picks], *[p[0] for p in st.picks])
        gap = s.by(st.L, st.coin.pts[j] + s.unpack(star))
        values = np.array([s.R.dot(x[None], gap[None], 1) for x in st.pos[0][0].blind[j]]) * U("coin" not in s.drop)
        st.pts, st.xi = np.array([s.number(a, k, *p[3:])[1][j] for (a, k), p in zip(st.pos, st.picks)]), s.key("wrap", st.d, 0, j, st.S)
        body, st.ch = st.pts.view(B8).ravel(), raw(64, "chain", st.d, j, st.xi)
        return s.terms(st, "wrap", st.d, 0, values), body ^ raw(len(body), "wrap", st.d, j, st.xi) * ("wrap" not in s.drop)

    def test(s, st, shown, P):
        """P holds the values at slot 1 and at the first f members of S. A signer goes on only if it is shown its key and its point lies on P."""
        mine = apply(s.wt(s.slots(1) + st.S[:s.f], [st.j], True), P, s.R.taps)[0]
        st.true = bool(("showing" in s.drop or (shown == st.xi).all()) and ("own point" in s.drop or (mine == st.pts).all()))
        st.D = [int(x) for x in P[0] @ s.R.tr]
        st.d = H("release", st.d, st.D if "P in d3" in s.drop else P)

    def release(s, st, n):
        s.use, s.kz = st.turns, st.turns.kz
        return s.step3(st, st.D, n) if st.true else s.close(st)

    # ---- the coordinator, with hooks for its moves
    def run(s, msg, S, pos=None, adv=None, per=1):
        adv, f, s.kz = adv or {}, s.f, s.turns.kz
        do = lambda name, v, *more: adv[name](v, *more) if name in adv else v
        pos = pos or [(s.attempt(), s.kit()) for _ in range(max(s.chain, 1))]
        coin, n, w = s.coin() if s.chain else pos[0][0].coin, len(pos), s.R.w
        log = Box(S=S, pos=pos, sig=None, z={}, rounds=1, tested=[], stage=1, odd=0)
        for j in adv.get("cheats", ()):      # cheaters keep no marks
            s.mark[j] = dict.fromkeys(s.mark[j], "free")
        log.st = st = {j: s.step1(j, S, msg, pos, coin, t) for j, t in zip(S, do("turns", [s.turns] * s.T))}
        if None in st.values(): return log
        star = do("coin", [xor([x.out for x in st.values()])] * s.T)
        sent, log.rounds, log.stage = {j: s.step2(st[j], x) for j, x in zip(S, star)}, 2, 2
        if None in sent.values(): return log
        sums = dict(zip(S, xor([x[0] for x in sent.values()])))
        log.pts = {j: (sent[j][1] ^ raw(8 * n * w, "wrap", st[j].d, j, sums[j]) * ("wrap" not in s.drop)).view(U).reshape(n, w) for j in S}
        log.P = apply(s.wt(S[:f + 1], s.slots(1) + S[:f], True), np.array([log.pts[j] for j in S[:f + 1]]), s.R.taps)
        ch, d2 = {j: raw(64, "chain", st[j].d, j, sums[j]) for j in S}, {j: st[j].d for j in S}
        for j in S:
            s.test(st[j], sums[j], do("P", log.P, j, log))
            st[j].true |= j in adv.get("cheats", ())
        at, size, log.stage, claim = 0, s.B * s.T, 3, None
        while at < n and not claim:
            bodies, log.rounds = {j: s.release(st[j], per) for j in S}, log.rounds + 1
            live = [j for j in S if bodies[j] is not None]
            for i in range(at, min(at + per, n)) if live else ():
                body = {j: bodies[j][i - at] ^ (raw(len(bodies[j][0]), "body", st[j].d, i, j, ch[j]) if s.chain else 0) for j in live}
                locks, (a, kit), (y, w1, ct, c, _) = dict(zip(S, xor([x[:size] for x in body.values()]).reshape(s.T, s.B))), pos[i], st[S[0]].picks[i]
                log.Z = {j: (body[j][size:size + 5120 // s.kz].view(np.int32) - qstream(locks[j].tobytes(), ("lock", st[j].d, i, j), 1280 // s.kz)) % q for j in live}
                z = centre((s.over(S, False) @ np.array([log.Z.get(j, 0 * log.Z[live[-1]]) for j in S]) % q).T.ravel() + a.e, q)
                shown, D = (z == centre(a.Y[:1280] + times(c, s.K.s[:1280]), q)).all(), int(log.P[0, i] @ s.R.tr)
                log.tested.append(kit.b[first(D)]); a.tests += 1
                log.odd += shown != log.tested[-1] or D != (s.number(a, kit, *st[S[0]].picks[i][3:])[0] + kit.rho) % 2 ** 64
                if shown:
                    log.z[i], log.sig, claim = (z, c), s.K.finish(msg, z + y, w1, ct, c), (i, locks)
                    break
                if s.chain:
                    ch = {j: raw(64, ch[j], x) for j, x in zip(S, xor([x[-size:] for x in body.values()]).reshape(s.T, s.B))}
            at += per
        for j in S:
            s.reclaim(st[j], claim[0], claim[1][j]) if claim else s.close(st[j])
        return log

    def sign(s, total, per=1):
        """Signatures by sets S among the holders of the items and of the turns. Gives signatures, lists, tests, responses and faults."""
        n, pool = np.zeros(5, I), [j for j in s.now if j in s.turns.L]
        for i in range(total):
            while True:
                S = sorted(s.rng.permutation(pool)[:s.T].tolist())
                x = s.run(b"message %d" % next(IDS), S, per=per)
                back = [a for a, _ in x.pos if s.mark[S[0]][a.id] == "free"]
                for j in s.now:      # absent parties are told to spend what was used
                    for y in (y for p in x.pos for y in p if y not in back): s.mark[j][y.id] = "spent"
                n += [bool(x.sig), 1, len(x.tested), len(x.z), x.odd + (x.sig is False) + (x.stage < 3) + sum(a.tests > 1 for a, _ in x.pos) + (not s.right)]
                s.ready, s.known = back + s.ready, {}
                if x.sig: break
        return n
