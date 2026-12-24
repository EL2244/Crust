"""Parties of proofs/tables-large-robust.md at full size, from the outputs of check 1 on: roots, audit, locks, e, e_u, Commit, lists, burns and openings.

Tables, the place for u', kits and both checks are ideal, and their outputs are dealt as points. 'drop' names rules that are left out.
"""
import time
from pathlib import Path

from numba import njit

from _list_decode import decode
from _robust_keys import Event, Keys

exec((Path(__file__).resolve().parent / "tables_large_toy.py").read_text().split("\ndef sign(")[0])
RINGS, M17 = {x: Ring(*x) for x in ((5, 3), (8, 4))}, U(2 ** 17 - 1)


def star17(x, e):
    """The sum of x_l e_l^* modulo 2^17, for entries under 2^17."""
    x, e = x.astype(I), e.astype(I)
    return sum(star(x >> i & 511, e >> j & 511) << i + j for i in (0, 9) for j in (0, 9)) % 2 ** 17


@njit(cache=False)
def welch(xs, ys, deg, err, log, exp):
    """The points off the polynomial of degree deg that meets all but err of them, in GF(2^w) on tables; -1 if there is none."""
    n, o, c = len(xs), len(exp) // 2, deg + 2 * err + 1
    A = np.zeros((n, c + 1), np.int64)
    for i in range(n):
        p = 1
        for t in range(deg + err + 1):
            A[i, t] = p
            if t <= err:
                A[i, deg + err + 1 + t] = exp[log[p] + log[ys[i]]] if p and ys[i] else 0
            p = exp[log[p] + log[xs[i]]] if p and xs[i] else 0
    piv, r = np.full(c, -1), 0
    for col in range(c):
        p = r
        while p < n and A[p, col] == 0:
            p += 1
        if p == n:
            continue
        for t in range(c + 1):
            A[r, t], A[p, t] = A[p, t], A[r, t]
        iv = o - log[A[r, col]]
        for t in range(c + 1):
            A[r, t] = exp[log[A[r, t]] + iv] if A[r, t] else 0
        for i in range(n):
            if i != r and A[i, col]:
                g = log[A[i, col]]
                for t in range(c + 1):
                    if A[r, t]:
                        A[i, t] ^= exp[g + log[A[r, t]]]
        piv[col] = r
        r += 1
    out = np.zeros(n, np.int64)
    for i in range(r, n):
        if A[i, c]:
            return out - 1
    sol = np.array([A[piv[t], c] if piv[t] >= 0 else 0 for t in range(c)])
    num, den = sol[:deg + err + 1].copy(), np.ones(err + 1, np.int64)
    den[:err] = sol[deg + err + 1:]
    quo = np.zeros(deg + 1, np.int64)
    for t in range(deg, -1, -1):
        quo[t] = g = num[t + err]
        for u in range(err + 1):
            if g and den[u]:
                num[t + u] ^= exp[log[g] + log[den[u]]]
    for i in range(n):
        v = 0
        for t in range(deg, -1, -1):
            v = (exp[log[v] + log[xs[i]]] if v and xs[i] else 0) ^ quo[t]
        out[i] = v != ys[i]
    return out if out.sum() <= err else out * 0 - 1


class Holders(Group):
    def __init__(s, N, f, T, w, L, kz, T1, T2, r, seed, drop=(), size=(4, 1), key=0):
        s.M, s.f, s.T, s.L, s.kz, s.panels, s.r, s.drop, s.chain, s.R, s.rng, s.size = N, f, T, L, kz, (T1, T2), r, set(drop), 0, RINGS[w, L], np.random.default_rng(seed), size
        s.k, s.dz, s.Q, R = max((N - 2 * f + 1) // 2, kz), f + kz - 1, N - f - ("quorum" in s.drop), s.R
        assert N > 3 * f and T > 2 * f and 2 * T - N > f and T > s.dz
        s.K, s.KS = keys(key or seed), Keys(N, seed, drop)
        s.pt, s.sl, s.qp, s.qs, s.B, s.short = R.at(range(s.k, s.k + N)), R.at(range(s.k)), list(range(1, N + 1)), [-i for i in range(s.k)], -(-R.n * w // 8), -(-128 // w)
        if (w, s.k, N, f, 0) not in SEEN:
            SEEN[w, s.k, N, f, 0] = {n: (weights(np.r_[s.sl[:n], s.pt[:f]], s.pt, R.taps), qweights(s.qs[:n] + s.qp[:f], s.qp)) for n in range(1, s.k + 1)}
        s.dealw, e = SEEN[w, s.k, N, f, 0], np.eye(w, dtype=U)
        gram = R.T @ R.tr
        s.dual = solve2((gram % U(2)).astype(B8), np.eye(w, dtype=B8)).astype(U)
        for _ in range(6): s.dual = s.dual @ (U(2) * e - gram @ s.dual)      # Tr(dual[b] y) is coordinate b of y
        num = lambda z: int(sum(int(v & U(1)) << i for i, v in enumerate(z)))
        g = next(x for x in R.at(range(2, 2 ** w)) if len({num(y) for y in s.powers(x)}) == 2 ** w - 1)
        s.exp = np.array([num(y) for y in s.powers(g)] * 2 + [1])[:2 * (2 ** w - 1)]
        s.log = np.zeros(2 ** w, I); s.log[s.exp[:2 ** w - 1]] = np.arange(2 ** w - 1)
        s.pgam, s1 = s.deal(s.plain(s.K.gam)[None], 64), s.K.s[:1280]
        s.ps, s.turn = s.deal(s.fill(s.K.s % 2 ** 17, w)[None], 17), [s.bundles(times(np.eye(256, dtype=I)[t], s1)) for t in range(kz)]
        s.mark, s.held, s.ready, s.kits, s.made, s.known, s.prep = [{} for _ in range(N)], [{} for _ in range(N)], [], [], 0, {}, list(range(N))
        s.erased = [set() for _ in range(N)]      # spent items

    def powers(s, x):
        out = [s.plain(1)]
        for _ in range(2 ** s.R.w - 2): out.append(mul(out[-1], x, s.R.taps) & U(1))
        return out

    def fill(s, x, n): return np.pad(x, (0, -len(x) % n)).reshape(-1, n).astype(U)
    def bundles(s, v): return s.qdeal((v % q).reshape(-1, s.kz).T)
    def packed(s, x, k, lanes): return s.deal((s.fill(x, k * s.L).reshape(-1, k, s.L) @ s.R.IN if lanes else s.fill(x, k * s.R.w).reshape(-1, k, s.R.w)).transpose(1, 0, 2), 17)

    def shares(s, j, who, pts, k, n, lanes=True):
        """The additive share of j in n values of packed wires, among the panel 'who'."""
        z = np.array([s.by(x, pts) for x in s.over(who, True)[:k, who.index(j)]])
        return ((z @ s.R.OUT if lanes else z).transpose(1, 0, 2).ravel()[:n] & M17).astype(I)

    def new(s, **x):
        x = Box(id=next(IDS), name=s.rng.bytes(16), prep=list(s.prep), **x)
        for j in s.prep: s.mark[j][x.id] = "free"
        return x

    # ---- subkeys, pads and MACs
    def subs(s, j, who, label): return {l: s.KS.sub(j, l, label) for l in who if l != j}
    def xp(s, sub, n): return xor([stream(k, 0, n) for k in sub.values()])
    def qp_(s, j, sub, who, label, n): return sum((1 if j < l else -1) * qstream(sub[l], label, n) for l in who if l != j) % q
    def own(s, j, *label): return raw(s.B, s.KS.k[j][j], *label, j)
    def tag(s, use, d, j, key): return raw(16, "tag", use, d, j, key)
    def mac(s, j, v, use, d, by=None): return raw(32, s.KS.sub(*((j, v) if by is None or by == j else (v, j)), ("vote", j, v)), use, d)
    def macs(s, j, to, use, d): return {v: s.mac(j, v, use, d) for v in to if v != j}
    def count(s, v, use, d, macs, among): return sum(j in among and j != v and (m == s.mac(j, v, use, d, v)).all() for j, m in macs.items())

    # ---- ahead of the message
    def outputs(s, who):
        """What a pass of check 1 leaves: for each attempt its wires, and the stand-in for the key."""
        k, T1, T2 = (len(who) - 2 * s.f + 1) // 2, *(min(x, len(who)) for x in s.panels)
        s.prep, a = list(who), s.rng.integers(0, 2 ** 17, 2816)
        b = Box(rid=s.rng.bytes(16), who=list(who), k=k, pa=s.deal(s.fill(a, s.R.w)[None], 17), items=[], V=[(CON.hid[0] * CON.d1 ** 2 + 32 * 1183 ** 2) / (T1 - s.f), (CON.hid[1] * CON.d2 ** 2 + 1200 ** 2) / (T2 - s.f)])
        for i in range(s.size[0]):
            x, mu, r2, turn = CON.nonce(s.rng), s.rng.integers(0, q, 1280), s.rng.integers(0, 2 ** 17, 256), [who[(3 * i + t) % len(who)] for t in range(len(who))]
            X = np.r_[x[:1280], 2 * x[1280:]] % 2 ** 17
            b.items.append(Box(id=next(IDS), name=H(b.rid, i, size=16), i=i, prep=list(who), x=x, mu=mu, pmu=s.bundles(mu), px=(s.packed(X[:1280], k, True), s.packed(X[1280:], k, True)), pr=s.packed(r2, k, False),
                               pu=s.deal(s.fill((star17(X, a) + r2) % 2 ** 17, s.R.w)[None], 17), u=s.K.u(x), coin=Box(pts=s.whole(1)[:, 0]), blind=s.whole(s.T), short=s.whole(1)[:, 0], R=(sorted(turn[:T1]), sorted(turn[:T2])), tests=0))
        assert min(T1, T2) > max(s.f + k - 1, s.dz)
        b.st = {j: Box(eta=[s.own(j, "noise", b.rid, i) for i in range(s.size[0])], salt=[s.rng.bytes(32) for _ in b.items], lock=[0, s.rng.bytes(32)], locked=0, ready=0, dead=False, erased=False, e=None, leaves=None, gn=None, g=None, held=False, kept=set(), sent=None) for j in who}
        for j, st in b.st.items(): st.lock[0] = H("lock", b.rid, j, 1, st.lock[1])
        b.notes = {j: H("lock", b.rid, j, 0, b.st[j].lock[0]) for j in who}
        return b

    def bind(s, b, j, i, eta, term): return H("bind", b.rid, i, j, eta, *term.values())
    def term(s, b, j, a): return s.subs(j, a.R[1], ("term", b.rid, a.i))

    def commit(s, b, a, j, coin, eta, term, px, pmu):
        """The message of Commit, as a function of the noise key, the term keys and the points of j."""
        rng, out, Y = np.random.default_rng(list(H("seed", eta, coin, b.rid, a.i, j))), [], np.zeros(2816, I)
        for part, (who, n, k) in enumerate(zip(a.R, (1280, 1536), (CON.k1, CON.k2))):
            if j in who:
                y = np.rint(q * (s.shares(j, who, px[part], b.k, n) * k % 2 ** 17) / 2 ** 17 + rng.normal(0, b.V[part] ** .5, n)).astype(I)
                bar, pad = (s.over(who, False)[:s.kz, who.index(j)][None] * pmu[:, None] % q).ravel(), s.qp_(j, term, who, ("commit", coin, part), n)
                out.append((y - bar + pad) % q if part == 0 else ((y + s.K.A.times(bar) + s.bend(j, a) + pad) % q << s.r) // q)
                Y[1280 * part:][:n] = y
        return out, Y

    def bend(s, j, a): return 0

    def root(s, b, j, coin):
        """Party j forms each Commit of which it is a member, once, and gives the root over the leaves."""
        st = b.st[j]
        if st.leaves is not None and "one root" not in s.drop or st.held and "points of x" not in s.drop: return None      # the points of x are erased at Commit
        st.gn = coin = coin if st.gn is None or "own g_n" in s.drop else st.gn      # the seed of the noise reads the digest of the own chain
        st.term = {a.i: s.term(b, j, a) if j in a.R[1] else {} for a in b.items}      # subkeys are shown from memory
        st.msg = {a.i: s.commit(b, a, j, coin, st.eta[a.i], st.term[a.i], (a.px[0][j], a.px[1][j]), a.pmu[j]) for a in b.items if j in a.R[1]}
        st.leaves = {i: s.leaf(b, j, i, st.salt[i], m[0]) for i, m in st.msg.items()}
        return s.tree(b, j, st.leaves)

    def leaf(s, b, j, i, salt, msg): return H("leaf", b.rid, i, j, salt, *msg)
    def tree(s, b, j, leaves): return H("root", b.rid, j, *[leaves[i] for i in sorted(leaves)])

    def last(s, b, j, K):
        """The MACs of the last list of check 1, once, on a digest that holds K."""
        if b.st[j].g is not None and "one K" not in s.drop: return None
        b.st[j].K, b.st[j].g = set(K), H(b.rid, sorted(K) * ("K" not in s.drop))
        return s.macs(j, b.who, "last", b.st[j].g)

    def lock1(s, b, j, total):
        """At its pass a party locks part A, once, and opens the attempts in K. It sends what it still holds: the points of x of an attempt are erased at its Commit, on its panels and off them."""
        st = b.st[j]
        if st.dead or st.locked and "one pass" not in s.drop or (total != xor([s.mac(l, j, "last", st.g, j) for l in b.who if l != j])).any(): return None
        st.locked, gone = max(st.locked, 1), st.kept if "points of x" not in s.drop else ()
        return st.lock[0], {a.i: Box(px=None if a.i in gone else (a.px[0][j], a.px[1][j]), pmu=a.pmu[j], eta=st.eta[a.i], salt=st.salt[a.i], term=st.term[a.i]) for a in b.items if a.i in st.K}, st.leaves

    def take(s, b, j, n, strings):
        st = b.st[j]
        if not st.dead and st.locked > n and all(H("lock", b.rid, l, n, strings.get(l, b"")) == (st.strings if n else b.notes)[l] for l in b.who): st.ready, st.strings = n + 1, strings
        return st.ready > n

    def send_e(s, b, j): return (s.ps[j] - b.pa[j]) & M17 if b.st[j].ready else None

    def send_e2(s, b, j, e, who):
        """Round 2 of the run goes out once, on the panel of the batch, and not after the lock that erases part X."""
        st = b.st[j]
        if st.dead or not st.ready or list(who) != b.who[:s.f + b.k] or st.e is not None and "one e" not in s.drop or st.erased: return None
        st.e, sub = e, s.subs(j, who, ("e2", b.rid, H(st.g, e)))
        pad = lambda i: sum((1 if j < l else -1) * np.frombuffer(H(k, i, size=1024), np.uint32).astype(I) for l, k in sub.items())
        return {a.i: (star17(np.r_[s.shares(j, who, a.px[0][j], b.k, 1280), s.shares(j, who, a.px[1][j], b.k, 1536)], e) - s.shares(j, who, a.pr[j], b.k, 256, False) + pad(a.i)) % 2 ** 17 for a in b.items if a.i not in st.K}

    def lock2(s, b, j):
        st = b.st[j]
        if st.dead or st.ready < 1: return None
        st.locked, st.erased = 2, "erased x" not in s.drop      # no later step brings the keys of part X back
        return st.lock[1]

    def open_x(s, b, j):
        """Part X opens only before lock 2. Its keys give the points of j, which stand for them here."""
        st = b.st[j]
        if st.locked == 2 and "locked part" not in s.drop or st.erased: return None
        st.dead = True
        for a in b.items: s.mark[j].pop(a.id, None)
        return {a.i: Box(px=(a.px[0][j], a.px[1][j]), pmu=a.pmu[j]) for a in b.items}

    def send_commit(s, b, j):
        st = b.st[j]
        if st.dead or st.ready < 2 - ("lock 2" in s.drop): return None
        for a in b.items:      # a repeat gives the same bytes and sets no mark
            if a.i not in st.K and (not st.held or "one hold" in s.drop): s.mark[j][a.id] = "free"
        st.held, st.kept = True, st.kept | {a.i for a in b.items if a.i not in st.K}
        if st.sent is None or "one Commit" in s.drop: st.sent = {i: (st.salt[i], m[0]) for i, m in st.msg.items() if i not in st.K}
        return st.sent

    def make_kits(s):
        old, s.kits = s.kits, []
        Group.make_kits(s)
        s.kits = old + s.kits

    # ---- the list
    def number(s, a, kit, c, w):
        key = a.id, kit.id, c.tobytes()
        if key not in s.known:
            R = s.R
            fu = (s.fill(c % 2 ** 17, R.w) @ s.dual) * U(2 ** 47)
            fg = R.one[None] * (w.astype(U) * U(G64))[:, None]
            pts = np.array([scale(fu, a.pu[j], R.taps).sum(0) + scale(fg, s.pgam[j], R.taps).sum(0) + mul(R.theta[kit.lane], kit.prho[j], R.taps) + kit.b1[j] for j in range(s.M)])
            z = 0
            for e in np.flatnonzero(c):
                y = np.roll(s.turn[e % s.kz].reshape(s.M, 5, -1), e // s.kz, 2)
                y[:, :, :e // s.kz] *= -1
                z = z + c[e] * y.reshape(s.M, -1)
            s.known[key] = (2 ** 47 * int(c @ a.u) + G64 * int(w @ s.K.gam)) % 2 ** 64, pts, (a.pmu + z) % q
        return s.known[key]

    def d1(s, v): return H("list", v.S, v.mu, v.a.name, v.a.w, v.kit.name)
    def d2(s, v): return H("number", s.d1(v), v.star, *((v.pick[2], v.pick[0] * ("o in d2" not in s.drop)) if v.pick else ("none",)))
    def d3(s, v): return H("release", s.d2(v), v.P if "P in d3" not in s.drop else v.D)
    def choose(s, v):
        key = s.d1(v), v.star.tobytes()
        if key not in s.known: s.known[key] = s.K.pick(v.mu, v.a.w, H("shift", v.star, s.d1(v)))
        return s.known[key]
    def weight(s, v, j): return s.over(v.S, True, True)[0, v.S.index(j)]
    def on(s, P, j): return apply(s.dealw[1][0][j:j + 1], P.reshape(s.f + 1, -1, s.R.w), s.R.taps)[0].reshape(P.shape[1:])      # P holds the value and the points of the first f holders
    def point(s, v, j): return s.number(v.a, v.kit, *v.pick[3:])[1][j]
    def resp(s, v, j): return s.number(v.a, v.kit, *v.pick[3:])[2][j]
    def cell(s, v, j): return v.kit.cells[j, first(v.D)]

    def m1(s, v, j, coin, sub): return s.pack(s.by(s.weight(v, j), coin)) ^ s.xp(sub, s.B)

    def sums(s, v, j, values, key, sub):
        out = s.pack(values) ^ s.xp(sub, s.B * s.T).reshape(s.T, s.B)
        out[v.S.index(j)] ^= key
        return out

    def m2(s, v, j, coin, blind, point, key, sub):
        gap, d = s.by(s.weight(v, j), coin + s.unpack(v.star)), s.d2(v)
        return s.sums(v, j, np.array([s.R.dot(x[None], gap[None], 1) for x in blind]), key, sub), s.tag("wrap", d, j, key), point.view(B8) ^ raw(8 * s.R.w, "wrap", d, j, key)

    def m3(s, v, j, b, blind, z, key, sub): return s.sums(v, j, s.by(mul(s.weight(v, j), b + s.plain(1), s.R.taps), blind), key, sub), s.tag("lock", s.d3(v), j, key), (z + qstream(key.tobytes(), ("lock", s.d3(v), j), len(z))) % q
    def refuse(s, v, j, b, short, sub): return (s.pack(s.by(mul(s.weight(v, j), b, s.R.taps), short)) ^ s.xp(sub, s.B))[:16]

    def keep(s, v, j, use, d):
        """The subkeys of a step are derived once, and kept with the list."""
        v.sub[use] = s.subs(j, v.S, (use, d))
        return v.sub[use]

    def admits(s, S, a, kit): return list(S) == sorted(set(S)) and len(S) == s.T and set(S) <= set(a.prep) & set(kit.prep) and hasattr(a, "pmu") and hasattr(kit, "cells")

    def step1(s, j, S, msg, a, kit):
        if not (s.admits(S, a, kit) and j in S) or any(s.mark[j].get(x.id) != "free" or x.id in s.erased[j] for x in (a, kit)): return None
        v = s.held[j][a.id] = Box(S=list(S), mu=message_representative(s.K.pk, msg), a=a, kit=kit, step=1, burnt=None, second=None, closed=False, sub={})
        s.mark[j][a.id] = s.mark[j][kit.id] = "listed"
        return s.m1(v, j, a.coin.pts[j], s.keep(v, j, "list", s.d1(v)))

    def step2(s, j, a, star):
        v = s.held[j].get(a.id)
        if v is None or v.step != 1 or v.burnt: return None
        v.star, v.step = star, 2
        v.pick = s.choose(v)
        if v.pick is None: return "none"
        return s.m2(v, j, a.coin.pts[j], a.blind[j], s.point(v, j), s.own(j, "wrap", s.d2(v)), s.keep(v, j, "wrap", s.d2(v)))

    def tests(s, v, j, P):
        """The reply holds the whole value and f points. With the rule dropped it holds f named points only, and the party adds its own."""
        if "value" in s.drop:
            P = s.through(np.r_[P[1], s.point(v, j)[None]], list(P[0]) + [j], range(s.f))[[-1] + list(range(s.f))]
        v.P, v.D = P, int(P[0] @ s.R.tr)
        return (s.on(P, j) == s.point(v, j)).all()

    def step3(s, j, a, P, key, cheat=False):
        v = s.held[j].get(a.id)
        if v is None or v.step != 2 or v.burnt or v.closed or v.pick is None: return None
        if cheat: v.P, v.D = P, int(P[0] @ s.R.tr)
        elif (key != s.own(j, "wrap", s.d2(v))).any() and "shown key" not in s.drop or not s.tests(v, j, P) and "own point" not in s.drop:
            v.closed = True
            return None
        v.step, d = 3, s.d3(v)
        return s.m3(v, j, s.cell(v, j), a.blind[j], s.resp(v, j), s.own(j, "lock", d), s.keep(v, j, "lock", d)) + (s.refuse(v, j, s.cell(v, j), a.short[j], s.keep(v, j, "refuse", d)),)

    # ---- disputes. 'pre' holds the preimages of the digest
    def at(s, stage, v): return s.d1(v) if "digest" in s.drop else (s.d2 if stage == 2 else s.d3)(v)

    def read(s, pre):
        """A party that is given preimages forms the challenge and its weights from the hash in d2."""
        if not pre.pick or "own c" in s.drop: return pre
        c = sample_in_ball(pre.pick[2])
        full = np.correlate(c, c, "full")[255:]
        return Box(**{**vars(pre), "pick": tuple(pre.pick[:3]) + (c, np.r_[full[:1], 2 * (full[1:128] - full[:128:-1])])})

    def burn(s, j, stage, pre, votes=None):
        pre = s.read(pre)
        a, mine = pre.a, s.held[j].get(pre.a.id)
        if mine and mine.burnt and "once" not in s.drop: return None
        if mine and mine.step:      # a signer burns on its own digest only
            if mine.step > stage and "after" not in s.drop or s.d1(mine) != s.d1(pre) or mine.step >= stage and s.at(stage, mine) != s.at(stage, pre): return None
        elif not s.admits(pre.S, a, pre.kit) or not (mine and mine.burnt) and any(s.mark[j].get(x.id) != "free" for x in (a, pre.kit)): return None
        sent = mine if mine and mine.step >= stage else None
        v = sent or Box(**{**vars(pre), "step": mine.step if mine else 0, "second": None, "closed": True, "sub": mine.sub if mine else {}})
        if stage == 3 and not sent:
            if s.count(j, "burn3", s.at(3, pre), votes or {}, pre.S) <= s.f and "members" not in s.drop or not s.tests(v, j, pre.P) and "witness" not in s.drop: return None
        v.burnt, v.sent, s.held[j][a.id] = stage, bool(sent), v
        s.mark[j][a.id] = s.mark[j][pre.kit.id] = "free" if "spend" in s.drop and not v.step else "burnt"
        return s.macs(j, range(s.M), "burn%d" % stage, s.at(stage, v))

    def opens(s, j, a, macs):
        v = s.held[j].get(a.id)
        if not (v and v.burnt) or s.count(j, "burn%d" % v.burnt, s.at(v.burnt, v), macs, range(s.M)) + 1 < s.Q: return None
        if v.burnt == 2:
            out = Box(coin=a.coin.pts[j], blind=a.blind[j], point=v.pick and s.point(v, j))
            if v.step: out.list = v.sub["list"]
            if v.sent and v.pick: out.wrap, out.key = v.sub["wrap"], s.own(j, "wrap", s.d2(v))
            return out
        v.second = "asked"
        out = Box(b=s.cell(v, j), short=a.short[j], refuse=v.sub["refuse"] if v.sent else None)
        return Box(**vars(out), rest=s.rest(j, v)) if "second" in s.drop else out

    def vouch(s, j, a, Bp):
        """The second quorum: the own point lies on B, and B holds a pass."""
        v = s.held[j].get(a.id)
        if not (v and v.second == "asked") or (Bp[0] != s.plain(1)).any() and "B holds 1" not in s.drop or (s.on(Bp, j) & U(1) != s.cell(v, j)).any() and "point on B" not in s.drop: return None
        v.second = H(s.d3(v), Bp)
        return s.macs(j, range(s.M), "pass", v.second)

    def rest(s, j, v): return Box(blind=v.a.blind[j], z=s.resp(v, j), lock=v.sub["lock"] if v.sent else None, key=s.own(j, "lock", s.d3(v)) if v.sent else None)

    def opens2(s, j, a, macs):
        v = s.held[j].get(a.id)
        if not (v and isinstance(v.second, bytes)) or s.count(j, "pass", v.second, macs, range(s.M)) + 1 < (s.f + 1 if "second size" in s.drop else s.Q): return None
        return s.rest(j, v)

    def opened(s, v): return v.a.name if "opened label" in s.drop else s.d3(v)

    def show(s, j, a, key):
        v = s.held[j].get(a.id)
        if not (v and v.step == 3) or (key != s.own(j, "lock", s.d3(v))).any() and "showing" not in s.drop: return None
        return s.macs(j, [h for h in range(s.M) if h not in v.S], "opened", s.opened(v))

    def witness(s, h, pre, macs):
        v = s.held[h].get(pre.a.id)
        if not s.admits(pre.S, pre.a, pre.kit) or s.mark[h].get(pre.a.id) != "free" and not (v and v.burnt == 3 and s.d3(v) == s.d3(pre)) or s.count(h, "opened", s.opened(pre), macs, pre.S) < s.f + 1 - ("f + 1" in s.drop): return None
        s.mark[h][pre.a.id] = "spent"
        return s.resp(s.read(pre), h)

    # ---- decoding
    def locate(s, pts, bits):
        """Points of single wires, by holder: the holders whose points are off. N - f points must stand."""
        who, num = sorted(pts), lambda z: (z & U(1)).astype(I) @ (1 << np.arange(s.R.w))
        off, y = [], {j: np.asarray(x, U).reshape(-1, s.R.w) for j, x in pts.items()}
        while True:
            base, rest = who[:s.f + 1], who[s.f + 1:]
            gap = (np.array([y[j] for j in rest]) - s.through(np.array([y[j] for j in base]), base, rest)[:-1]) & U(2 ** bits - 1)
            if not gap.any(): return off if len(who) >= s.M - s.f else None
            low = min((int(x) & -int(x)).bit_length() - 1 for x in np.unique(gap) if x)
            g = num(gap >> U(low))
            col = g[:, np.flatnonzero(g.any(0))[0]]
            bad_ = welch(num(s.pt[who]), np.r_[np.zeros(s.f + 1, I), col], s.f, (len(who) - s.f - 1) // 2, s.log, s.exp)
            if bad_[0] < 0 or not bad_.any(): return None
            off, who = off + [j for j, x in zip(who, bad_) if x], [j for j, x in zip(who, bad_) if not x]

    def poly(s, pts, who): return s.through(np.array([pts[j] for j in who[:s.f + 1]]), who[:s.f + 1], range(s.f))[[-1] + list(range(s.f))]
    def fits(s, pts, deg, ring):
        who = sorted(pts)
        y = np.array([pts[j] for j in who])
        if ring: return not ((s.through(y[:deg + 1], who[:deg + 1], who[deg + 1:])[:-1] - y[deg + 1:]) & U(2 ** ring - 1)).any()
        return (qweights([s.qp[j] for j in who[:deg + 1]], [s.qp[j] for j in who[deg + 1:]]) @ y[:deg + 1] % q == y[deg + 1:]).all()

    def slots(s, Z, who): return (qweights([s.qp[j] for j in who[:s.dz + 1]], s.qs[:s.kz]) @ np.array([Z[j] for j in who[:s.dz + 1]]) % q).T.ravel()

    def candidates(s, Z):
        """All sets of N - f or more holders whose points of the response fit."""
        who = sorted(Z)
        if s.fits(Z, s.dz, 0): return [who]
        while True:
            W = (np.array([Z[j] for j in who]) * s.rng.integers(0, q, len(Z[who[0]])) % q).sum(1) % q
            began = time.perf_counter()
            out = [[who[i] for i in at] for at in decode([s.qp[j] for j in who], W, s.dz, s.M - s.f)]
            s.secs = time.perf_counter() - began
            if all(s.fits({j: Z[j] for j in at}, s.dz, 0) for at in out): return out
