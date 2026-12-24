"""Nunatak's key generation on bytes: sections 2, 5 and 7 of specs/nunatak.md, as parties that can be copied.

Real: ML-DSA-65's sizes, the hashes, ML-KEM-1024, tags and pads, the three proofs with five levels over the field of
q^11 elements, openings, echoes and piece hashes. Parties compute in integers. Ideal: the caller's authentication of
round 1, a table of what each party has authenticated. Left out: the tests of lengths and of the order of rounds, and imports.
A run takes a set of dropped rules, which all its parties share:
  name       sid hashes the keys and ciphertexts. Dropped: it hashes the roles and the three fresh strings.
  salt       the salt of a signer's proof reads its digest of the dealing.
  coins      proof 1 takes its coins by Fiat-Shamir. Dropped: hidden coins from the verifiers' pair key, shown one by one as in a
             batch. The tags on them, which guard an honest prover, are left out, and both verifiers still swap finals and test.
  test       the first signer tests proof 0 in round 4. Dropped: it tests in round 5, after its final of proof 2 has left.
  apart      the salt of proof 2 reads nothing from the first signer. Dropped: it also reads delta_1.
  one form   the second signer refuses a dealt value of q or more. Dropped: it reduces the value modulo q.
  packed     delta_2 reads the dealt values, packed anew. Dropped: it reads the bytes as they came.
  tags       the tags of a signer read its digest of the dealing.
  held       this digest reads the dealing. Dropped: it is constant, so tags, bodies and salts read nothing of the dealing.
  joined     d2 goes in one frame with its levels and a final. Dropped: it goes in a frame of its own.
"""
import copy
import functools
import hashlib

from Cryptodome.Hash import cSHAKE256
from cryptography.hazmat.primitives.asymmetric import mlkem

from _mldsa65 import *

C, DEG, LANES = (K + L) * N, 11, 16
KS = np.array([[0, 1, 2], [1, 1, -1], [2, -2, -1]])  # (k0, k1, k2) for a digit of piece C
W = np.tile([3, 3, 1, 1], C)
SHAPE = [(704, 3), (176, 4), (176, 4)]  # relations in a lane, and products in a relation
cached = functools.lru_cache(maxsize=64)


class Refused(Exception):
    """An abort, with the reason that the specification names."""


def need(ok, reason):
    if not ok:
        raise Refused(reason)


# Section 2.
def left(n):
    b = n.to_bytes(max(1, (n.bit_length() + 7) // 8), "big")
    return bytes([len(b)]) + b


def kmac(key, custom, data):
    head = left(136) + left(8 * len(key)) + key
    return cSHAKE256._new(head + bytes(-len(head) % 136) + data + b"\0\1", custom, b"KMAC")


def F(key, sid, label, t):
    return kmac(key, b"nunatak/prf", sid + left(len(label)) + label + t.to_bytes(4, "little"))


def own(key, label, t): return F(key, bytes(64), label, t)
def digest(key, x): return kmac(key, b"nunatak/digest", x).read(64)
def mac(key, label, x): return kmac(key, b"nunatak/mac", left(len(label)) + label + x).read(32)
def cshake(custom, x): return cSHAKE256.new(x, custom)
def sha3(x): return hashlib.sha3_512(x).digest()
def xor(a, b): return (np.frombuffer(a, np.uint8) ^ np.frombuffer(b, np.uint8)).tobytes()


def below_q(stream, n, head=b""):
    """The first n values of BelowQ. The stream serves nothing after them."""
    raw = head
    while True:
        raw += stream.read(3 * (n + n // 256 + 8) - len(head))
        b = np.frombuffer(raw[:len(raw) // 3 * 3], np.uint8).astype(np.int64)
        v = b[0::3] | b[1::3] << 8 | (b[2::3] & 127) << 16
        if (v < Q).sum() >= n:
            return v[v < Q][:n]


def below_3(stream, n):
    v = np.frombuffer(stream.read(4 * n), np.uint8)[0::2].astype(np.int64) & 3
    assert (v < 3).sum() >= n
    return v[v < 3][:n]


def pack23(v):
    bits = np.unpackbits(np.asarray(v, "<u4").view(np.uint8).reshape(-1, 4), axis=1, bitorder="little")
    return np.packbits(bits[:, :23], bitorder="little").tobytes()


def unpack23(data):
    bits = np.zeros((len(data) * 8 // 23, 32), np.uint8)
    bits[:, :23] = np.unpackbits(np.frombuffer(data, np.uint8), bitorder="little").reshape(-1, 23)
    return np.packbits(bits, axis=1, bitorder="little").view("<u4")[:, 0].astype(np.int64)


def read23(data):
    v = unpack23(data)
    need((v < Q).all(), "Malformed")
    return v


# ML-KEM-1024. Keys and decapsulation come from the package cryptography, which takes no coins for an encapsulation.
QK = 3329
GAMMA = np.array([pow(17, 2 * int(format(i, "07b")[::-1], 2) + 1, QK) for i in range(128)])
TO = np.array([[pow(int(g), j, QK) for g in GAMMA] for j in range(128)])
FROM = np.array([[pow(int(g), -j, QK) * pow(128, -1, QK) % QK for j in range(128)] for g in GAMMA])


def encapsulate(ek, m):
    """Encaps_internal (FIPS 203, Algorithms 14 and 17), after the test of section 7.2. Polynomials are even and odd halves."""
    halves = lambda a: np.swapaxes(a.reshape(*a.shape[:-1], 128, 2), -1, -2)
    that = unpack(ek[:1536], 12).reshape(4, 256)
    need((that < QK).all(), "Malformed")
    g = sha3(m + hashlib.sha3_256(ek).digest())
    A = np.zeros((5, 4, 256), np.int64)
    for i in range(4):
        for j in range(4):
            v = unpack(hashlib.shake_128(ek[1536:] + bytes([i, j])).digest(840), 12)
            A[i, j] = v[v < QK][:256]
    A[4] = that
    bits = np.array([unpack(shake256(g[32:] + bytes([n]), 128), 1).reshape(256, 4) for n in range(9)])
    e = bits[..., 0] + bits[..., 1] - bits[..., 2] - bits[..., 3]
    a, y = halves(A), halves(e[:4]) @ TO % QK
    even, odd = a[:, :, 0] * y[:, 0] + a[:, :, 1] * y[:, 1] % QK * GAMMA, a[:, :, 0] * y[:, 1] + a[:, :, 1] * y[:, 0]
    w = np.swapaxes(np.stack([even.sum(1), odd.sum(1)], 1) % QK @ FROM, 1, 2).reshape(5, 256) + e[4:]
    w[4] += 1665 * unpack(m, 1)
    squeeze = lambda x, d: pack(((x % QK << d) + QK // 2) // QK % (1 << d), d)
    return g[:32], squeeze(w[:4], 11) + squeeze(w[4], 5)


def kem_key(seed): return mlkem.MLKEM1024PrivateKey.from_seed_bytes(seed)


# Section 5. An element of the field is an array of eleven values modulo q, and x^11 = 2.
_I = np.arange(DEG)
_AT, _TWICE = (_I - _I[:, None]) % DEG, 1 + (_I < _I[:, None])
_FOLD = np.array([[(1 + (i + j >= DEG)) * ((i + j) % DEG == k) for k in range(DEG)] for i in range(DEG) for j in range(DEG)])
ONE = (_I == 0).astype(np.int64)


def times(b):
    """The matrix by which a row a becomes a b."""
    return b[..., _AT] * _TWICE


def emul(a, b): return (a[..., None, :] @ times(b))[..., 0, :] % Q
def einv(a): return solve(times(a).T, ONE)[0]
def inner(a, b): return (np.swapaxes(a, -1, -2) @ b % Q).reshape(*a.shape[:-2], DEG * DEG) @ _FOLD % Q
def encode(a): return np.asarray(a, "<u4").view(np.uint8).reshape(-1, 4)[:, :3].tobytes()


def decode(data):
    b = np.frombuffer(data, np.uint8).astype(np.int64)
    v = b[0::3] | b[1::3] << 8 | b[2::3] << 16
    need((v < Q).all(), "Malformed")
    return v.reshape(-1, DEG)


def points(stream, n):
    """n calls of Coin. A draw is a node with chance 2^-237, which stops the script."""
    z = below_q(stream, n * DEG).reshape(n, DEG)
    assert z[:, 1:].any(1).all()
    return z


@cached
def basis(lo, hi):
    """Row n holds the coefficients of the Lagrange polynomial of node lo + n."""
    V = np.array([[pow(x, k, Q) for k in range(hi - lo + 1)] for x in range(lo, hi + 1)])
    return np.array([solve(V, e)[0] for e in np.eye(len(V), dtype=np.int64)])


@cached
def spread(lo, hi, top):
    """The values at nodes hi + 1 to top from those at nodes lo to hi."""
    return np.array([lagrange(list(range(lo, hi + 1)), x) for x in range(hi + 1, top + 1)])


@cached
def _powers_of(z):
    z, P = np.frombuffer(z, np.int64), ONE[None]
    while len(P) < 32:
        P = np.concatenate([P, P @ times(emul(P[-1], z)) % Q])
    return P


def lag(lo, hi, z): return basis(lo, hi) @ _powers_of(z.tobytes())[:hi - lo + 1] % Q


def sizes(p):
    m, out = SHAPE[p][0] * SHAPE[p][1], []
    for e in (4, 3, 2, 1):
        out.append(next(x for x in range(1, m + 1) if x ** e >= m))
        m = -(-m // out[-1])
    return out


def shared(p): return 15 + sum(2 * n - 2 for n in sizes(p)) + 2  # the values that the prover shares


def blocks(vec, n, mask):
    """The vector in n blocks, after the mask at node 0 of the last level."""
    b = np.zeros((n * -(-len(vec) // n), DEG), np.int64)
    b[:len(vec)] = vec
    b = b.reshape(n, -1, DEG)
    return b if mask is None else np.concatenate([mask[None, None], b])


def fold(b, weights): return np.swapaxes(b, 0, 1).reshape(b.shape[1], -1) @ times(weights).reshape(-1, DEG) % Q


def across(p, table, z, wt=None):
    """The fold after level 1, with the weights on the side of the first verifier."""
    v = table.reshape(LANES, -1).T @ lag(1, LANES, z) % Q
    return v if wt is None else (v.reshape(*SHAPE[p], DEG) @ times(wt) % Q).reshape(-1, DEG)


def levels(p, u, v, pu, pv, coin):
    """The values that the prover shares, level by level. coin(i, values of level i) gives the weights, then the points."""
    wt, E = coin(0, None), spread(1, LANES, 31)
    G = (E @ u.reshape(LANES, -1) % Q * (E @ v.reshape(LANES, -1) % Q) % Q).reshape(15, *SHAPE[p]).sum(2) % Q @ wt % Q
    z = coin(1, G)
    ub, vb = across(p, u, z, wt), across(p, v, z)
    for i, n in enumerate(sizes(p)):
        lo = int(i < 3)
        U, V = blocks(ub, n, None if lo else pu), blocks(vb, n, None if lo else pv)
        more = lambda B: np.concatenate([B[:-1], np.tensordot(spread(lo, n, 2 * n - lo), B, 1) % Q])
        z = coin(i + 2, inner(more(U), more(V)))
        if lo:
            ub, vb = fold(U, lag(1, n, z)), fold(V, lag(1, n, z))


def final(p, coins, table, lin, mask, shares, first):
    """Algorithms C2 to C6 at a verifier: its pair and its last point."""
    wt, at = coins[0], 15
    g = np.concatenate([-(lin.reshape(LANES, -1) % Q @ wt) % Q, shares[:at]])
    claim, vec = inner(lag(1, 31, coins[1]), g), across(p, table, coins[1], wt if first else None)
    for i, n in enumerate(sizes(p)):
        lo, z = int(i < 3), coins[i + 2]
        mine, at = shares[at:at + 2 * (n - lo)], at + 2 * (n - lo)
        g = np.insert(mine, n - lo, (claim - mine[1 - lo:n - lo].sum(0)) % Q, 0)
        claim, vec = inner(lag(lo, 2 * n - lo, z), g), fold(blocks(vec, n, None if lo else mask), lag(lo, n, z))
    return np.array([vec[0], claim, z])


class Chain:
    """The coins under Fiat-Shamir, digest by digest."""

    def __init__(s, sid, p): s.sid, s.p, s.h = sid, p, b""

    def take(s, dg):
        stream = cshake(b"nunatak/coin", s.sid + s.h + dg)
        if not s.h:
            head = stream.read(32)
            s.h = dg + head
            return below_q(stream, SHAPE[s.p][0] * DEG, head).reshape(-1, DEG)
        z = points(stream, 1)[0]
        s.h += dg + encode(z)
        return z


@cached
def chain(sid, p, dgs):
    c = Chain(sid, p)
    return [c.take(dgs[i:i + 64]) for i in range(0, 384, 64)]


def weights(sd): return below_q(cshake(b"nunatak/weights", sd), SHAPE[1][0] * DEG).reshape(-1, DEG)


def cuts(p):
    """Where each level ends in the bytes of the levels."""
    return [0] + list(33 * np.cumsum([15] + [2 * n - 2 for n in sizes(p)[:3]] + [2 * sizes(p)[3]]))


# Section 7.
def hot(a): return np.stack([a == 1, a == 2], -1).reshape(-1).astype(np.int64)
def factors(x): return KS[x][:, 1:].reshape(-1) % Q
def lift(x): return 3 * x[0::2] + x[1::2] - 4
def image(rho, s): return (apply(expand_a(rho), s[:L * N].reshape(L, N)).reshape(-1) + s[L * N:]) % Q


class Party:
    """One process. Step r takes the messages of round r - 1 by sender, and gives its own by receiver."""

    def __init__(s, me, roles, fresh, identity, clock, ids, signed, drop):
        s.me, s.roles, s.ids, s.signed, s.drop = me, roles, ids, signed, drop
        s.D, s.E1, s.E2 = roles
        s.A, s.B, s.C = s.E2, s.E1, s.D
        s.peers, s.rb = [j for j in range(3) if j != me], bytes([3 * s.D + s.E1])
        listed = b"".join(len(k).to_bytes(8, "little") + k for k in ids)
        s.seed, s.clock = digest(identity, b"nunatak/keygen-identity" + fresh + s.rb + bytes([me]) + listed)[:32], clock
        s.delta, s.dg, s.fin, s.shown, s.got, s.stored = {}, {}, {}, [], {}, None

    def __deepcopy__(s, memo):
        """A copy shares nothing that a step changes. The table of authenticated messages is one for all."""
        x = copy.copy(s)
        x.__dict__.update({k: copy.copy(v) for k, v in s.__dict__.items() if k != "signed"})
        return x

    def r0(s, _):
        key = own(s.seed, b"nunatak/keygen-hedge", 0).read(32)
        n = cshake(b"nunatak/hedge", s.seed + s.clock.to_bytes(8, "little") + own(key, b"nunatak/nonce-hedge", 0).read(32)).read(32)
        s.dk = {j: own(s.seed, b"nunatak/keygen-kem", j).read(64) for j in range(s.me + 1, 3)}
        s.B0 = {s.me: n + b"".join(kem_key(d).public_key().public_bytes_raw() for d in s.dk.values())}
        return {j: s.B0[s.me] for j in s.peers}

    def ek(s, j): return s.B0[j][32 + 1568 * (s.me - j - 1):][:1568]
    def head(s, j): return b"nunatak/keygen-bound" + bytes([j]) + s.rd

    def r1(s, m):
        need(all(s.ids) and len(set(s.ids)) == 3, "Malformed")
        s.B0.update(m)
        out = {j: encapsulate(s.ek(j), cshake(b"nunatak/kem-coins", own(s.seed, b"nunatak/keygen-coins", j).read(32) + s.ek(j)).read(32)) for j in range(s.me)}
        s.ss, s.B1 = {j: x[0] for j, x in out.items()}, {s.me: b"".join(x[1] for x in out.values())}
        s.rd = sha3(b"nunatak/keygen-run" + s.rb + b"".join(len(k).to_bytes(8, "little") + k for k in s.ids) + s.B0[0] + s.B0[1] + s.B0[2])
        return s.bind()

    def bind(s):
        bd = s.head(s.me) + s.B1[s.me]
        s.signed.add((s.me, bd))
        return {j: bd for j in s.peers}

    def name(s):
        """The name of the session, from the messages of rounds 0 and 1."""
        if "name" in s.drop:
            return sha3(b"nunatak/keygen" + s.rb + b"".join(s.B0[j][:32] for j in range(3)))
        return sha3(b"nunatak/keygen" + s.rb + b"".join(B[j] for B in (s.B0, s.B1) for j in range(3)))

    def keys(s, m):
        """Round 2, first part, and the values of the pair keys."""
        for j, bd in m.items():
            need((j, bd) in s.signed, "the caller's check")
            need(bd[:85] == s.head(j), "Order")
            s.B1[j] = bd[85:]
        s.ss.update({j: kem_key(d).decapsulate(s.B1[j][1568 * s.me:][:1568]) for j, d in s.dk.items()})
        s.sid = s.name()
        s.K = {3 - s.me - j: F(s.ss[j], s.sid, b"nunatak/keygen-pair", 0).read(32) for j in s.peers}
        s.x = {J: below_3(F(k, s.sid, b"nunatak/keygen-digit", 0), 2 * C) for J, k in s.K.items()}
        s.s = {J: below_q(F(k, s.sid, b"nunatak/keygen-piece", 0), C) for J, k in s.K.items() if J != s.C}
        s.o1 = below_q(F(s.K[s.A], s.sid, b"nunatak/keygen-dealt", 0), 4 * C) if s.A in s.K else None

    def one(s, J, label, j): return F(s.K[J], s.sid, b"nunatak/keygen-" + label, j).read(32)
    def held(s, J, packed): return bytes(64) if "held" in s.drop else digest(s.one(J, b"held", 0), b"nunatak/keygen-held" + packed)
    def held2(s, st): return s.held(s.B, st if "packed" in s.drop else pack23(s.o2))

    # Links.
    def tag(s, J, r, i, body, p):
        heads = (s.delta[i] if i != s.D and "tags" not in s.drop else b"") + (s.dg[p] if p is not None else b"")
        return mac(s.one(J, b"link", 3 * r + i), b"nunatak/keygen-link", heads + body)

    def pad(s, J, r, i, tag, n): return F(s.K[J], sha3(s.sid + tag), b"nunatak/keygen-pad", 3 * r + i).read(n)

    def frame(s, j, r, body, p=None):
        tag = s.tag(3 - s.me - j, r, s.me, body, p)
        return xor(body, s.pad(3 - s.me - j, r, s.me, tag, len(body))) + tag

    def unpad(s, m, i, r): return xor(m[i][:-32], s.pad(3 - s.me - i, r, i, m[i][-32:], len(m[i]) - 32))

    def take(s, m, i, r, p=None, first=False):
        """The body from party i. The first body of the other signer starts with its delta."""
        body = s.unpad(m, i, r)
        if first:
            s.delta[i], rest = body[:64], body[64:]
        need(m[i][-32:] == s.tag(3 - s.me - i, r, i, body, p), "Mac")
        return rest if first else body

    # The three proofs.
    def hidden(s, p): return p == 1 and "coins" in s.drop
    def u(s, p): return (s.x[s.A].repeat(6) == np.tile([0, 1, 2], 4 * C)).astype(np.int64) if p == 0 else W * (s.o1 if p == 1 else s.o2) % Q
    def v(s, p): return (s.x[s.B].repeat(6) == np.tile([1, 0, 2, 2, 1, 0], 2 * C)).astype(np.int64) if p == 0 else factors(s.x[s.C])
    def d(s, p): return ((s.u(p) * s.v(p) % Q).reshape(C, 4).sum(1) - s.s[s.A if p == 1 else s.B]) % Q

    def st1(s, p):
        """pu, and the shares of the first verifier."""
        a = below_q(F(s.K[s.A if p < 2 else s.B], s.sid, b"nunatak/keygen-proof", p), (shared(p) + 1) * DEG).reshape(-1, DEG)
        at = shared(p) - 2 * sizes(p)[3]
        return a[at], np.delete(a, at, 0)

    def pv(s, p): return below_q(F(s.K[s.B if p == 0 else s.C], s.sid, b"nunatak/keygen-proof", p), DEG)

    def salt(s, p):
        key = s.one(s.B if p == 0 else s.C, b"salt", p)
        if p == 0 or "salt" in s.drop:
            return key
        return digest(key, s.delta[s.roles[p]] + (s.delta[s.E1] if p == 2 and "apart" in s.drop else b""))[:32]

    def digests(s, p, st, M):
        salt, at = s.salt(p), cuts(p)
        return b"".join(digest(salt, s.sid + bytes([p, i]) + x) for i, x in enumerate([st] + [M[a:b] for a, b in zip(at, at[1:])]))

    def prove(s, p, st, ask=None, bend=None):
        """The levels and their digests. ask is the second verifier under hidden coins. Only a cheater passes bend, which moves level 1."""
        (pu, shares), salt, fs, M, dgs, seen = s.st1(p), s.salt(p), Chain(s.sid, p), [], [], []

        def coin(i, G):
            if i:
                a = sum(map(len, M)) // 33
                M.append(encode((G - shares[a:a + len(G)] + (bend(seen[0]) if bend and i == 1 else 0)) % Q))
            if s.hidden(p):
                seen.append((weights(ask(i, st)) if i == 0 else decode(ask(i, M[-1]))[0]) if i < 5 else None)
            else:
                dgs.append(digest(salt, s.sid + bytes([p, i]) + (M[-1] if i else st)))
                seen.append(fs.take(dgs[-1]))
            return seen[-1]
        levels(p, s.u(p), s.v(p), pu, s.pv(p), coin)
        s.seen = seen
        return b"".join(M), b"".join(dgs)

    def secret_coins(s):
        stream = F(s.K[s.B], s.sid, b"hidden coins", 1)
        return stream.read(32), points(stream, 5)

    def show(s, i, message):
        """Under hidden coins the second verifier shows coin i once it holds the message before it, and never the last point."""
        need(s.hidden(1) and s.me == s.E2 and i == len(s.shown) < 5, "Order")
        s.shown.append(message)
        sd, z = s.secret_coins()
        return encode(z[i - 1]) if i else sd

    def coins(s, p):
        if s.hidden(p):
            sd, z = s.secret_coins()
            return [weights(sd), *z]
        return chain(s.sid, p, s.dg[p])

    def as_first(s, p, dgs):
        s.dg[p] = dgs
        s.fin[p] = final(p, s.coins(p), s.u(p), -s.o1 if p == 0 else -s.s[s.A if p == 1 else s.B], *s.st1(p), True)
        return encode(s.fin[p])

    def as_second(s, p, st, values, M):
        if s.hidden(p):
            need(len(s.shown) == 5 and b"".join(s.shown) == st + M[:cuts(p)[4]], "Order")
        s.dg[p] = b"" if s.hidden(p) else s.digests(p, st, M)
        s.fin[p] = final(p, s.coins(p), s.v(p), -values, s.pv(p), decode(M), False)
        return encode(s.fin[p])

    def test(s, p, other):
        a, b = decode(other), s.fin[p]
        need((a[2] == b[2]).all() and (emul(a[0], b[0]) == (a[1] + b[1]) % Q).all(), "Proof")

    def r2(s, m, ask=None):
        s.keys(m)
        return s.deal() if s.me == s.D else s.half(ask) if s.me == s.E1 else {}

    def deal(s, st=None, M=None):
        """The dealer's messages of round 2. Only a cheater passes other bytes of the dealing, or levels that it has kept."""
        s.o2 = (hot((s.x[s.A] + s.x[s.B]) % 3) - s.o1) % Q if st is None else unpack23(st) % Q
        st = st or pack23(s.o2)
        s.delta = {s.E1: s.held(s.A, pack23(s.o1)), s.E2: s.held2(st)}
        s.M, dgs = s.prove(0, st) if M is None else (M, s.digests(0, st, M))
        return {s.E1: s.frame(s.E1, 2, dgs), s.E2: s.frame(s.E2, 2, st + s.M)}

    def half(s, ask=None, shift=0, bend=None, delta=None):
        """The first signer's messages of round 2. Only a cheater passes shift, bend or delta."""
        s.delta[s.me], s.d1 = delta or s.held(s.A, pack23(s.o1)), (s.d(1) + shift) % Q
        M, dgs = s.prove(1, pack23(s.d1), ask, bend)
        return {s.D: s.frame(s.D, 2, dgs), s.E2: s.frame(s.E2, 2, s.delta[s.me] + pack23(s.d1) + M)}

    def r3(s, m):
        if s.me == s.D:
            return {s.E2: s.frame(s.E2, 3, s.as_first(1, s.take(m, s.E1, 2)), 1)}
        if s.me == s.E1:
            return {s.E2: s.frame(s.E2, 3, s.as_first(0, s.take(m, s.D, 2)), 0)}
        a, b = s.take(m, s.D, 2), s.take(m, s.E1, 2, first=True)
        s.o2, d1 = unpack23(a[:32384]) % Q if "one form" in s.drop else read23(a[:32384]), read23(b[:8096])
        s.delta[s.me] = s.held2(a[:32384])
        f0, f1, d2 = s.as_second(0, a[:32384], s.o2, a[32384:]), s.as_second(1, b[:8096], d1, b[8096:]), s.d(2)
        s.s[s.C] = (d1 + d2 + lift(s.x[s.C])) % Q
        M, dgs = s.prove(2, pack23(d2))
        if "joined" in s.drop:
            return {s.D: s.frame(s.D, 3, dgs + f1, 1), s.E1: s.frame(s.E1, 10, pack23(d2)) + s.frame(s.E1, 3, s.delta[s.me] + M + f0, 0)}
        return {s.D: s.frame(s.D, 3, dgs + f1, 1), s.E1: s.frame(s.E1, 3, s.delta[s.me] + pack23(d2) + M + f0, 0)}

    def r4(s, m):
        if s.me == s.D:
            b = s.take(m, s.E2, 3, 1)
            s.test(1, b[384:])
            return {s.E1: s.frame(s.E1, 4, s.as_first(2, b[:384]), 2)}
        if s.me == s.E1:
            at = 8128 if "joined" in s.drop else 0
            b = s.take({s.E2: m[s.E2][at:]}, s.E2, 3, 0, True)
            b = s.take({s.E2: m[s.E2][:at]}, s.E2, 10) + b if at else b
            s.f0 = b[-99:]
            if "test" not in s.drop:
                s.test(0, s.f0)
            d2 = read23(b[:8096])
            s.s[s.C] = (s.d1 + d2 + lift(s.x[s.C])) % Q
            return {s.D: s.frame(s.D, 4, s.as_second(2, b[:8096], d2, b[8096:-99]), 2)}
        a, b = s.take(m, s.E1, 3, 0), s.take(m, s.D, 3, 1)
        s.test(0, a), s.test(1, b)
        return {}

    # Openings, echoes and piece hashes.
    def keyed(s, j, t, value): return mac(s.one((j + 1) % 3, b"open", 2 * j + t), b"nunatak/keygen-open", value)

    def opening(s, j, t):
        value = pack23(image(s.rho, s.s[j])) if t else s.one(j, b"rho", 0)
        return value if s.me == (j + 1) % 3 else s.keyed(j, t, value)

    def opened(s, t):
        value = s.got[(s.me + 1) % 3, t]
        need(s.got[(s.me + 2) % 3, t] == s.keyed(s.me, t, value), "Key")
        return value

    def take_rho(s): s.rho = functools.reduce(xor, [s.opened(0)] + [s.one(J, b"rho", 0) for J in s.K])

    def r5(s, m):
        if s.me == s.E1 and "test" in s.drop:
            s.test(0, s.f0)
        if s.me != s.E2:
            s.test(2, s.take(m, s.E1 if s.me == s.D else s.D, 4, 2))
        return {j: s.frame(j, 5, s.opening(j, 0)) for j in s.peers} if s.me != s.D else {}

    def r6(s, m):
        s.got.update({(i, 0): s.take(m, i, 5) for i in s.peers if i != s.D})
        if s.me != s.D:
            return {}
        s.take_rho()
        return {j: s.frame(j, 6, s.opening(j, 0) + s.opening(j, 1)) for j in s.peers}

    def r7(s, m):
        if s.me == s.D:
            return {}
        b = s.take(m, s.D, 6)
        s.got[s.D, 0], s.got[s.D, 1] = b[:32], b[32:]
        s.take_rho()
        return {j: s.frame(j, 7, s.opening(j, 1)) for j in s.peers}

    def echo(s, i, j): return digest(s.one(3 - i - j, b"echo", i), b"nunatak/keygen-echo" + s.sid + s.rho + pack23(s.t) + pack23(s.s[3 - i - j]))
    def seal(s, J): return digest(s.one(J, b"seal", 0), b"nunatak/keygen-seal" + pack23(s.s[J]))

    def r8(s, m):
        s.got.update({(i, 1): s.take(m, i, 7) for i in s.peers if i != s.D})
        s.t = (read23(s.opened(1)) + sum(image(s.rho, s.s[J]) for J in s.K)) % Q
        s.pk = s.rho + pack(power2round(s.t)[0], 10)
        return {j: s.frame(j, 8, s.echo(s.me, j) + s.seal(j)) for j in s.peers}

    def r9(s, m):
        b = {i: s.take(m, i, 8) for i in s.peers}
        need(all(b[i][:64] == s.echo(i, s.me) for i in s.peers), "Mac")
        need(b[s.peers[0]][64:] == b[s.peers[1]][64:], "Key")
        s.stored = b[s.peers[0]][64:]
        return {}


class Process:
    """An honest process as the network meets it: it takes messages and answers, or refuses."""

    def __init__(s, party): s.step, s.show = (lambda r, m: getattr(party, "r%d" % r)(m)), party.show


class Run:
    """One run through a relay. The adversary gets the corrupt party, all messages, and copies of honest processes."""

    def __init__(r, seeds, roles, bad, drop, stop=9):
        signed, ids = set(), [seeds("link", i) for i in range(3)]
        r._p = [Party(i, roles, seeds("keygen", i), seeds("identity", i), 0, ids, signed, drop) for i in range(3)]
        r.bad, r.roles, r.out, r._after = bad, roles, {-1: [{}, {}, {}]}, {}
        r.go(0, stop)

    def to(r, i, k): return {j: r.out[k][j][i] for j in range(3) if i in r.out[k][j]}

    def go(r, a, b, cheat=None):
        """Rounds a to b. cheat(party, input, second signer) plays round 2 of the corrupt party."""
        for k in range(a, b + 1):
            r.out[k] = out = [None] * 3
            for i in reversed(r.roles):
                x, m, ask = r._p[i], r.to(i, k - 1), r._p[r.roles[2]].show
                out[i] = cheat(x, m, ask) if cheat and (i, k) == (r.bad, 2) else x.r2(m, ask) if k == 2 else getattr(x, "r%d" % k)(m)
            r._after[k] = copy.deepcopy(r._p)

    def cheater(r, k): return copy.deepcopy(r._after[k][r.bad])
    def copy(r, i, k): return Process(copy.deepcopy(r._after[k][i]))

    # The judge.
    def key(r):
        """The sum of the pieces that the honest parties store, if both store and agree on the piece that they share."""
        a, b = (x for x in r._p if x.me != r.bad)
        if a.stored and b.stored and a.pk == b.pk and (a.s[r.bad] == b.s[r.bad]).all():
            return centre(sum({**a.s, **b.s}.values()))

    def drawn(r):
        """The key that the digits of the three pair keys define."""
        return lift(sum({J: v for x in r._p for J, v in x.x.items()}.values()) % 3)
