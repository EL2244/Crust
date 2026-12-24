"""Parties of nunatak_copies_inputs.py: Nunatak's key generation with N1 to N3, on a key of four values. nunatak_copies_full.py runs the same steps on keys of ML-DSA-65 with proofs of five levels."""
from _gyre_copies import *

C = 4      # two values of s1, two of s2
ELL, W = np.array([[0, 1, 2], [1, 1, -1], [2, -2, -1]]), np.array([3, 3, 1, 1])
SLOTS, RELS, FINAL = (12 * C, 4 * C, 4 * C), (4 * C, C, C), 9


def pack(v): return b"".join(int(x).to_bytes(3, "little") for x in v)
def raw(b): return np.array([int.from_bytes(b[i:i + 3], "little") for i in range(0, len(b), 3)], np.int64)
def digits(K, sid, n=C): return vals(K, 2 * n, sid, "digit") % 3
def hot(a): return np.stack([a == 1, a == 2], -1).reshape(-1).astype(np.int64)
def coef(x): return arr(ELL[x][:, 1:].reshape(-1))
def lift(x): return arr(3 * x[0::2] + x[1::2] - 4)
def image(rho, s): return arr((vals(rho, 4, "A").reshape(2, 2) * s[:2] % Q).sum(1) + s[2:])
def key_of(K, sid, n=C): return lift(sum(digits(K[J], sid, n) for J in range(3)) % 3)
def weights(sid, dg, p): return vals(b"chain", RELS[p], sid, dg[0])
def last(sid, dg, p): return 2 * SLOTS[p] + 1 + int(vals(b"chain", 1, sid, dg[0], dg[1])[0]) % (Q - 2 * SLOTS[p] - 1)
def nodes(p): return [c for c in range(2 * SLOTS[p] + 1) if c != SLOTS[p]]
def at(X, z): return int(mix(lag(tuple(range(len(X))), z), X))
def digest(salt, sid, p, i, x): return H("digest", salt, sid, p, i, x)


def side(p, sid, dg, vec, lin, mask, shares, first):
    """The final of a verifier: its factor and its share at the last point, and this point."""
    n, wt, z = SLOTS[p], weights(sid, dg, p), last(sid, dg, p)
    vec = vec * np.repeat(wt, n // RELS[p]) % Q if first else vec
    g = np.insert(shares, n, (-mix(wt, lin) - shares[1:n].sum()) % Q)
    return arr([at(np.append(mask, vec), z), at(g, z), z])


class Links(Net):
    def encaps(n, ek, coins):
        ct, ss = Net.encaps(n, ek, coins)
        n.__dict__.setdefault("coins", {})[ek, ct] = coins      # the holder of the decapsulation key reads the coins
        return ct, ss

    def identity(n):
        sk, vk = n.pair("sig")
        return dict(sk=sk, vk=vk, id=n.rng.bytes(32), disk=set())      # the disk holds tr of each stored share, here a hash of rho and t, and a copy of a party copies it


class Node(Stops):
    """A party with its caller, which gives number, list, roles, draw and clock, signs and checks round 1, and stores the share."""
    n, nt, DG, FIN = C, 2, 64, FINAL      # values of the key and of t; bytes of the digests of a proof and of a final
    pack, raw, image = staticmethod(pack), staticmethod(raw), staticmethod(image)

    def span(s, count): return 3 * count
    def levels(s, p): return 6 * SLOTS[p]

    def __init__(s, net, me, who, ids, roles, draw, clock, corrupt=False):
        Party.__init__(s, net, me, corrupt)
        s.me, s.who, s.ids, s.roles, s.draw, s.clock, s.lie, s.stored = me, who, list(ids), roles, draw, clock, {}, None
        s.D, s.E1, s.E2 = roles
        s.A, s.B, s.Cn, s.peers, s.dg, s.delta, s.fin = s.E2, s.E1, s.D, [j for j in range(3) if j != me], {}, {}, {}

    @step()
    def r0(s):
        s.turn(0)
        s.form(sorted(s.roles) == [0, 1, 2])
        s.need(own_place=s.ids[s.me] == s.who["vk"], distinct=len(set(s.ids)) == 3)
        s.seed = H("seed", s.who["id"] if forms(s, "lasting") else 0, s.draw, s.ids if forms(s, "ids in seed") else 0)
        s.dk = {j: H("kem", s.seed, j) for j in range(s.me + 1, 3)}
        s.net.sks.update({flow(32, "kem", d): d for d in s.dk.values()})
        s.B0 = {s.me: dict(n=H("hedge", s.seed, s.clock), ek={j: flow(32, "kem", d) for j, d in s.dk.items()})}
        return s.B0[s.me]

    def bound(s, j, rd, cts): return "bound", j, rd, cts if forms(s, "whole") else 0

    @step("hello", "ids?")
    def r1(s, hello, ids=None):
        s.turn(1)
        s.form(sorted(hello) == s.peers and all(sorted(hello[j]["ek"]) == list(range(j + 1, 3)) for j in s.peers))
        if ids and not forms(s, "same list"):
            s.ids = list(ids)
        s.B0.update(hello)
        out = {j: s.net.encaps(hello[j]["ek"][s.me], H("coins", s.seed, j, hello[j]["ek"][s.me] if forms(s, "coins key") else 0)) for j in range(s.me)}
        s.ss, s.B1, s.rd = {j: x[1] for j, x in out.items()}, {s.me: {j: x[0] for j, x in out.items()}}, H("run", s.roles, s.ids, s.B0)
        return dict(num=s.me, rd=s.rd, cts=s.B1[s.me], sig=s.net.sign(s.who["sk"], *s.bound(s.me, s.rd, s.B1[s.me])))

    def keys(s):
        s.sid = H("sid", s.roles if forms(s, "roles in sid") else 0, (s.B0, s.B1) if forms(s, "sid keys") else [s.B0[j]["n"] for j in range(3)])
        s.K = {3 - s.me - j: H("pair", s.ss[j], s.sid if forms(s, "pair reads sid") else 0) for j in s.peers}
        s.x, s.s = {J: digits(k, s.sid, s.n) for J, k in s.K.items()}, {J: vals(k, s.n, s.sid, "piece") for J, k in s.K.items() if J != s.Cn}
        s.o1 = vals(s.K[s.A], 4 * s.n, s.sid, "dealt") if s.A in s.K else None

    def one(s, J, *label): return H("one", s.K[J], s.sid, label)
    def held(s, J, packed): return H("held", s.one(J, "held"), packed)
    def place(s, r, i): return (r, i) if forms(s, "place") else 0
    def heads(s, i, p): return s.delta.get(i) if forms(s, "held in tag") else 0, s.dg[p] if p is not None and forms(s, "chain in tag") else 0
    def pad(s, J, r, i, tag, n): return flow(n, "pad", s.K[J], s.sid, tag if forms(s, "pad reads tag") else 0, r, i)

    def frame(s, j, r, body, p=None):
        J = 3 - s.me - j
        tag = H("tag", s.one(J, "link", s.place(r, s.me)), s.heads(s.me, p), body)
        return xor(body, s.pad(J, r, s.me, tag, len(body))), tag

    def unpad(s, m, i, r, n):
        s.form(i in m and len(m[i][0]) == n)
        return xor(m[i][0], s.pad(3 - s.me - i, r, i, m[i][1], n))

    def tagged(s, m, i, r, body, p=None): s.need(tag=m[i][1] == H("tag", s.one(3 - s.me - i, "link", s.place(r, i)), s.heads(i, p), body))

    def take(s, m, i, r, n, p=None):
        body = s.unpad(m, i, r, n)
        s.tagged(m, i, r, body, p)
        return body

    def read(s, b, form=None):
        x = (form or s.raw)(b)
        s.need(range=bool((x < Q).all()))
        return x % Q

    def salt(s, p):
        key = s.one(s.B if p == 0 else s.Cn, "salt", p)
        if p == 0 or not forms(s, "held in salt"):
            return key
        return H("salt", key, s.delta[s.roles[p]], 0 if p == 1 or forms(s, "salt apart") else s.delta[s.E1])

    def first(s, p): return s.A if p < 2 else s.B      # the piece whose holders are the prover and its first verifier
    def second(s, p): return s.B if p == 0 else s.Cn
    def u(s, p): return (s.x[s.A].repeat(6) == np.tile([0, 1, 2], 4 * s.n)).astype(np.int64) if p == 0 else np.tile(W, s.n) * (s.o1 if p == 1 else s.o2) % Q
    def v(s, p): return (s.x[s.B].repeat(6) == np.tile([1, 0, 2, 2, 1, 0], 2 * s.n)).astype(np.int64) if p == 0 else coef(s.x[s.Cn])
    def d(s, p): return arr((s.u(p) * s.v(p) % Q).reshape(s.n, 4).sum(1) - s.s[s.first(p)] + s.lie.get("d", 0))
    def streams(s, p): return vals(s.K[s.first(p)], 1 + 2 * SLOTS[p], s.sid, "proof", p)
    def mask(s, p): return vals(s.K[s.second(p)], 1, s.sid, "proof", p)

    def prove(s, p, st):
        salt, a = s.salt(p), s.streams(p)
        dg0 = digest(salt, s.sid, p, 0, st)
        u = np.append(a[0], s.u(p) * np.repeat(weights(s.sid, [dg0], p), SLOTS[p] // RELS[p]) % Q)
        v = np.append(s.mask(p), s.v(p))
        M = pack(arr([at(u, c) * at(v, c) % Q - x for c, x in zip(nodes(p), a[1:])]))
        return M, dg0 + digest(salt, s.sid, p, 1, M)

    def as_first(s, p, dg):
        s.dg[p], a = [dg[:32], dg[32:]], s.streams(p)
        s.fin[p] = side(p, s.sid, s.dg[p], s.u(p), -s.o1 if p == 0 else -s.s[s.first(p)], a[0], a[1:], True)
        return pack(s.fin[p])

    def as_second(s, p, st, M, copy):
        s.dg[p] = [digest(s.salt(p), s.sid, p, 0, st), digest(s.salt(p), s.sid, p, 1, M)]
        if copy and not forms(s, "digests formed"):
            s.dg[p] = [copy[:32], copy[32:]]
        s.fin[p] = side(p, s.sid, s.dg[p], s.v(p), -s.read(st), s.mask(p), s.read(M), False)
        return pack(s.fin[p])

    def test(s, p, b):
        a, f, role = s.read(b), s.fin[p], "D E1 E2".split()[s.roles.index(s.me)]
        s.need(last_point=a[2] == f[2], **{"test %d at %s" % (p, role): int(a[0]) * int(f[0]) % Q == (a[1] + f[1]) % Q})

    @step("bound")
    def r2(s, bound):
        s.turn(2)
        s.form(sorted(bound) == s.peers and all(sorted(bound[j]["cts"]) == list(range(j)) for j in s.peers))
        for j, b in bound.items():
            s.need(auth=s.net.valid(s.ids[j], b["sig"], *s.bound(b["num"], b["rd"], b["cts"])), number=b["num"] == j, run_digest=b["rd"] == s.rd)
            s.B1[j] = b["cts"]
        s.ss.update({j: s.net.decaps(s.dk[j], bound[j]["cts"][s.me]) for j in s.dk})
        s.keys()
        return s.deal()

    def deal(s, st=None):
        if s.me == s.D:
            s.o2 = arr(hot((s.x[s.A] + s.x[s.B]) % 3) - s.o1 + s.lie.get("o", 0)) if st is None else s.raw(st) % Q
            st = st or s.pack(s.o2)
            s.delta = {s.E1: s.held(s.A, s.pack(s.o1)), s.E2: s.held(s.B, st)}
            M, dg = s.prove(0, st)
            return {s.E2: s.frame(s.E2, 2, st + M), s.E1: s.frame(s.E1, 2, dg)}
        if s.me == s.E1:
            s.delta[s.me], s.d1 = s.lie.get("delta") or s.held(s.A, s.pack(s.o1)), s.d(1)
            s.M, s.mine = s.prove(1, s.pack(s.d1))
            return {s.D: s.frame(s.D, 2, s.mine), s.E2: s.frame(s.E2, 2, s.delta[s.me] + s.pack(s.d1) + s.M)}
        return {}

    def signer(s, m, i, r, p, more):
        """The first body of the other signer: its digest of the dealing, its values and levels."""
        n = 32 + s.span(s.n)
        b = s.unpad(m, i, r, n + s.levels(p) + more)
        s.delta[i] = b[:32]
        s.tagged(m, i, r, b, 0 if more else None)
        return b[32:n], b[n:len(b) - more], b[len(b) - more:]

    @step("m", "dg?")
    def r3(s, m, dg=None):
        s.turn(3)
        if s.me != s.E2:
            p, i = (1, s.E1) if s.me == s.D else (0, s.D)
            return {s.E2: s.frame(s.E2, 3, s.as_first(p, s.take(m, i, 2, s.DG)), p)}
        n = s.span(4 * s.n)
        b, (d1, M1, _) = s.take(m, s.D, 2, n + s.levels(0)), s.signer(m, s.E1, 2, 1, 0)
        s.o2, s.delta[s.me] = s.read(b[:n]), s.held(s.B, b[:n])      # the digest reads the bytes as they came
        f0, f1, d2 = s.as_second(0, b[:n], b[n:], None), s.as_second(1, d1, M1, dg), s.d(2)
        s.s[s.Cn] = arr(s.read(d1) + d2 + lift(s.x[s.Cn]))
        M, dg2 = s.prove(2, s.pack(d2))
        return {s.D: s.frame(s.D, 3, dg2 + f1, 1), s.E1: s.frame(s.E1, 3, s.delta[s.me] + s.pack(d2) + M + f0, 0)}

    @step("m")
    def r4(s, m):
        s.turn(4)
        if s.me == s.D:
            b = s.take(m, s.E2, 3, s.DG + s.FIN, 1)
            s.test(1, b[s.DG:])
            return {s.E1: s.frame(s.E1, 4, s.as_first(2, b[:s.DG]), 2)}
        if s.me == s.E1:
            d2, M, f0 = s.signer(m, s.E2, 3, 2, s.FIN)
            s.test(0, f0)
            s.s[s.Cn] = arr(s.d1 + s.read(d2) + lift(s.x[s.Cn]))
            return {s.D: s.frame(s.D, 4, s.as_second(2, d2, M, None), 2)}
        a, b = s.take(m, s.E1, 3, s.FIN, 0), s.take(m, s.D, 3, s.FIN, 1)
        s.test(0, a), s.test(1, b)
        return {}

    def opening(s, j, kind):
        v = s.lie.get((kind, j)) or (s.one(j, "rho") if kind == "rho" else s.pack(s.image(s.rho, s.s[j])))
        return v if s.me == (j + 1) % 3 else H("open", s.one((j + 1) % 3, "open", j, kind), v)

    def size(s, i, kind): return 32 if kind == "rho" or i != (s.me + 1) % 3 else s.span(s.nt)

    def opened(s, got, kind):
        v, h = got[(s.me + 1) % 3], got[(s.me + 2) % 3]
        s.need(**{"open " + kind: h == H("open", s.one((s.me + 1) % 3, "open", s.me, kind), v)})
        return v

    def take_rho(s): s.rho = xor_all([s.opened(s.got, "rho")] + [s.one(J, "rho") for J in s.K])

    @step("m")
    def r5(s, m):
        s.turn(5)
        if s.me != s.E2:
            s.test(2, s.take(m, s.E1 if s.me == s.D else s.D, 4, s.FIN, 2))
        return {j: s.frame(j, 5, s.opening(j, "rho")) for j in s.peers} if s.me != s.D else {}

    @step("m")
    def r6(s, m):
        s.turn(6)
        s.got = {i: s.take(m, i, 5, 32) for i in s.peers if i != s.D}
        if s.me != s.D:
            return {}
        s.take_rho()
        return {j: s.frame(j, 6, s.opening(j, "rho") + s.opening(j, "t")) for j in s.peers}

    @step("m")
    def r7(s, m):
        s.turn(7)
        s.gt = {}
        if s.me == s.D:
            return {}
        b = s.take(m, s.D, 6, 32 + s.size(s.D, "t"))
        s.got[s.D], s.gt[s.D] = b[:32], b[32:]
        s.take_rho()
        return {j: s.frame(j, 7, s.opening(j, "t")) for j in s.peers}

    def echo(s, i, j): return H("echo", s.one(3 - i - j, "echo", i), s.sid, s.rho, s.t, s.s[3 - i - j])
    def seal(s, J): return H("seal", s.one(J, "seal"), s.s[J])

    @step("m")
    def r8(s, m):
        s.turn(8)
        s.gt.update({i: s.take(m, i, 7, s.size(i, "t")) for i in s.peers if i != s.D})
        s.t = arr(s.read(s.opened(s.gt, "t")) + sum(s.image(s.rho, s.s[J]) for J in s.K))
        return {j: s.frame(j, 8, s.echo(s.me, j) + s.lie.get("seal", s.seal(j))) for j in s.peers}

    @step("m")
    def r9(s, m):
        s.turn(9)
        b = {i: s.take(m, i, 8, 64) for i in s.peers}
        s.need(echo=all(b[i][:32] == s.echo(i, s.me) for i in s.peers), piece_hash=len({x[32:] for x in b.values()}) == 1)
        tr, disk = H("tr", s.rho, s.t), s.who.setdefault("disk", set())
        s.need(one_share=tr not in disk)
        disk.add(tr)
        s.stored = dict(ids=s.ids, sid=s.sid, K=s.K, s=s.s, rho=s.rho, t=s.t, seal=b[s.peers[0]][32:])
        return {}
