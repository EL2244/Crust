"""A toy of the two-party signer on audited transfers, at full size, under a stock verifier.

Run:  python3 nunatak_two_toy.py          (about two minutes)

Two parties A and B exchange the messages of the protocol: an adder on random bit transfers with no check of products, commitments to
wires and output shares, a coin that audits nonces before their arcs open and audits attempts, tags on the responses, B's proof on digits whose
corrections were committed ahead, and A's lock under the constant term that it expects. Transfers, VOLE and links are ideal and the key
is dealt. Tags lie in an extension of degree 2 (46 bits) and keys of transfers have 63 bits, far under secure sizes. Top bits
of the responses go in one stage of 16 bits. The coin is one draw for each item, marks are two counters, and the token is not played.
A block is fresh for each attempt, the audit of an attempt tests the adder of its nonce again, the lock is a test of the hash with no pad,
and a failed tag, stored value, window or challenge counts toward the stop. Each release is compared with FIPS 204's loop on the same nonce and goes to the ML-DSA-65
verifier of the package cryptography. Each attack runs under all rules and again with the rules dropped that it names. Attacks after the message
run on items that no coin has audited, but for the 16 lives of part 11.
"""
import hashlib
import sys
from types import SimpleNamespace as Box

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from _fips204 import *
from _ntt_layers import intt, ntt

G, B1, B2, NR, DEG = 2 * G2, 17, 14, 5, 24
KAP, KAP2 = -(-Q // 2**B1), -(-Q // 2**B2)
EPS, EPS2 = (KAP + 6) // 2 + 1, max((KAP2 + 6) // 2 + 1, 16 * 2 * 9 + 32)
C0, OFF, SIG, SIG2 = G, 8 * G - 15, KAP // 2, KAP2 // 2
LO, HI, LO2, HI2 = EPS + 8 * BETA, Q - EPS - 8 * BETA, EPS2 + 16 * BETA, Q - EPS2 - 16 * BETA
ALL = frozenset("wires output choices audit-first lock hide-u0 range tag v-check c-check stop spent".split())
assert pow(NR, (Q - 1) // 2, Q) == Q - 1 and (EPS, EPS2, SIG, SIG2) == (36, 320, 32, 256)
bad = []
apply = lambda A, v: intt(mat(A, ntt(v % Q)))
mul = lambda c, v: intt(ntt(c % Q) * ntt(v % Q) % Q)
index = lambda X, B: (X << B) // Q
crt = lambda r, u, k: r + Q * ((u - r) % k)                       # q = 1 modulo 8 and 16
bits = lambda I, n: ((I.reshape(-1)[None, :] >> np.arange(n)[:, None]) & 1).astype(np.uint8)
value = lambda b: (b.astype(np.int64) << np.arange(len(b))[:, None]).sum(0)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def H(*parts, n=48):
    h = hashlib.shake_256()
    for p in parts:
        p = p.encode() if isinstance(p, str) else p if isinstance(p, bytes) else np.ascontiguousarray(p).tobytes()
        h.update(len(p).to_bytes(8, "little") + p)
    return h.digest(n)


stream = lambda *p: np.random.default_rng(int.from_bytes(H(*p, n=16), "little"))
emul = lambda a, b: np.stack([(a[..., 0] * b[..., 0] + NR * (a[..., 1] * b[..., 1] % Q)) % Q, (a[..., 0] * b[..., 1] + a[..., 1] * b[..., 0]) % Q], -1)
smul = lambda s, a: (np.asarray(s)[..., None] % Q) * a % Q


class Caught(Exception):
    """An honest party saw a check fail."""


class Stall(Exception):
    """The cheater went silent."""


def rot(rng, snd, shape):
    """Ideal random transfers of one bit: the sender's part and the receiver's part, with a MAC on each choice under the sender's key."""
    r0, r1, al = (rng.integers(0, 2, shape, dtype=np.uint8) for _ in range(3))
    key = rng.integers(0, 2**63, shape, dtype=np.uint64)
    return Box(r0=r0, r1=r1, key=key), Box(al=al, r=np.where(al == 1, r1, r0), mac=key ^ (al.astype(np.uint64) * snd.dot))


def svole(rng, ver, shape, x=None):
    """Ideal VOLE: the holder gets x and mac = key + x * delta, and the verifier the key. A cheater may name x."""
    x = rng.integers(0, Q, shape) if x is None else x % Q
    key = rng.integers(0, Q, shape + (2,))
    return x, (key + smul(x, ver.delta)) % Q, key


def adder(rng, A, B, ia, ib, n, top, cheat):
    """Ripple adder on n places. A holds ia and B holds ib. Returns each side's record; the top places stay in XOR shares.
    cheat = (party, plan): plan(place, own bit, own carry share) gives the choice, the bit added to the share as sender, and a flip of its next share."""
    a, b = bits(ia, n), bits(ib, n)
    m = a.shape[1]
    s1, r1 = rot(rng, B, (n - 1, m))                               # A chooses by a, and B gives b + cB
    s2, r2 = rot(rng, A, (n - 1, m))                               # B chooses by b, and A gives cA (from place 1 on)
    ca, cb = np.zeros((n, m), np.uint8), np.zeros((n, m), np.uint8)
    d1, d2 = np.zeros((n - 1, m), np.uint8), np.zeros((n - 1, m), np.uint8)
    for i in range(n - 1):
        ach, aadd, afl, bch, badd, bfl = a[i], 0, 0, b[i], b[i], 0
        if cheat and cheat[0] == "A":
            ach, aadd, afl = cheat[1](i, a[i], ca[i])
        if cheat and cheat[0] == "B":
            bch, badd, bfl = cheat[1](i, b[i], cb[i])
        d1[i] = ach ^ r1.al[i]                                     # A -> B
        p0, p1 = np.where(d1[i] == 1, s1.r1[i], s1.r0[i]), np.where(d1[i] == 1, s1.r0[i], s1.r1[i])
        cor1 = p0 ^ p1 ^ badd ^ cb[i]                              # B -> A
        na, nb = (ach & ca[i]) ^ r1.r[i] ^ (ach & cor1) ^ afl, (bch & cb[i]) ^ p0 ^ bfl
        if i:
            d2[i] = bch ^ r2.al[i]                                 # B -> A
            t0, t1 = np.where(d2[i] == 1, s2.r1[i], s2.r0[i]), np.where(d2[i] == 1, s2.r0[i], s2.r1[i])
            cor2 = t0 ^ t1 ^ ca[i] ^ aadd                          # A -> B
            na, nb = na ^ t0, nb ^ r2.r[i] ^ (bch & cor2)
        ca[i + 1], cb[i + 1] = na, nb
    return (Box(i=a, c=ca, mac=r1.mac, key=s2.key[1:], d=d2[1:], first=1, out=a[n - top:] ^ ca[n - top:]),
            Box(i=b, c=cb, mac=r2.mac[1:], key=s1.key, d=d1, first=0, out=b[n - top:] ^ cb[n - top:]))


def carries(a, b):
    c = np.zeros_like(a)
    for i in range(len(a) - 1):
        c[i + 1] = (a[i] & b[i]) ^ (c[i] & (a[i] ^ b[i]))
    return c


def audit_adder(me, rec, theirs, name, com, salt, machash, rules):
    """The checker knows the partner's index bits. It tests the partner's choices by their MACs and its wires by their commitment."""
    if "choices" in rules:
        al = rec.d ^ theirs[rec.first:len(theirs) - 1]
        if H(name, "macs", rec.key ^ (al.astype(np.uint64) * me.dot)) != machash:
            raise Caught("choice")
    want = carries(rec.i, theirs) ^ rec.c
    if "wires" in rules and H(name, "wires", salt, want) != com:
        raise Caught("wire")
    return want


def keygen(rng):
    rho = rng.bytes(32)
    A, s1, s2 = expand_a(rho), rng.integers(-4, 5, (L, 256)), rng.integers(-4, 5, (K, 256))
    t = (apply(A, s1) + s2) % Q
    t1, t0 = power2round(t)
    sa, pk = rng.integers(0, Q, (L, 256)), pk_encode(rho, t1)
    return Box(A=A, t=t, t0=t0, t1=t1, pk=pk, s1=s1, s2=s2, share={"A": sa, "B": (s1 - sa) % Q}, ver=MLDSA65PublicKey.from_public_bytes(pk))


def stock(key, y, mu):
    """One pass of FIPS 204's loop on the nonce y."""
    y = centre(y)
    w = apply(key.A, y)
    w1 = high_bits(w)
    ct = challenge(mu, w1)
    c = sample_in_ball(ct)
    z, v = y + centre(mul(c, key.s1)), (w - mul(c, key.s2)) % Q
    r0 = centre(v - G * high_bits(v))
    r0 = np.where(r0 > G2, r0 - 2 * G2, r0)
    h = high_bits(v + mul(c, key.t0)) != high_bits(v)
    if y.max() > G1 or y.min() <= -G1 or np.abs(z).max() >= G1 - BETA or np.abs(r0).max() >= G2 - BETA or h.sum() > OMEGA:
        return None
    return sig_encode(ct, z, h)


def accepted(key, sig, msg):
    try:
        return sig is not None and key.ver.verify(sig, msg) is None
    except InvalidSignature:
        return False


def session(rng, key, rules, tilt=None):
    """New keys of transfers and tags. Each party binds its share to VOLE values; tilt = (party, D) binds a false share."""
    P = {n: Box(n=n, rng=np.random.default_rng(rng.integers(2**62)), dot=np.uint64(rng.integers(1, 2**63)), delta=rng.integers(1, Q, 2),
                s=key.share[n].copy(), failed=0, pending=0) for n in "AB"}
    if tilt:
        P[tilt[0]].s = (P[tilt[0]].s + tilt[1]) % Q
    for me, you in (("A", "B"), ("B", "A")):
        x, mac, k = svole(rng, P[you], (L, 256))
        P[me].smac, P[you].skey = mac, (k - smul(P[me].s - x, P[you].delta)) % Q      # the correction s - x goes to the partner
    return Box(rng=rng, key=key, rules=rules, A=P["A"], B=P["B"], name=rng.bytes(16), count=0, bytes={"A": 0, "B": 0})


def make_nonce(S, cheat=None, named=None, shift=None):
    """Points, the adder and the commitments to dither, wires and output share. The arcs stay shut. named = (party, xi, u); shift = (party, steps on the index)."""
    S.count += 1
    N = Box(name=S.name + b"n" + S.count.to_bytes(4, "little"), state="new", p={})
    for me, you in ((S.A, S.B), (S.B, S.A)):
        nm = named if named and named[0] == me.n else None
        xi, mac, k = svole(S.rng, you, (L, 256), nm[1] if nm else None)
        u = nm[2] if nm else me.rng.integers(0, 8, (L, 256))
        N.p[me.n] = Box(xi=xi, mac=mac, u=u, X=crt(xi, u, 8), salt=me.rng.bytes(32))
        N.p.setdefault("k", {})[you.n] = k
    I = {n: index((N.p[n].X + SIG * (n == "B")) % (8 * Q), B1) for n in "AB"}
    if shift:
        I[shift[0]] = (I[shift[0]] + shift[1]) % 2**(B1 + 3)
    N.p["A"].rec, N.p["B"].rec = adder(S.rng, S.A, S.B, I["A"], I["B"], B1 + 3, 3, cheat)
    for n in "AB":
        p = N.p[n]
        p.com, p.comu = H(N.name + n.encode(), "wires", p.salt, p.rec.c), H(N.name, n, "dither", p.salt, p.u)
        p.comout = H(N.name, n, "out", H(p.salt, "salt"), p.rec.out)
    return N


def audit_nonce(S, N):
    """Each party shows its point with a hash of its tags, its dither, the salt and a hash of the MACs of its choices."""
    N.state = "dead"
    for me, you in ((S.A, S.B), (S.B, S.A)):
        p, mine = N.p[you.n], N.p[me.n]
        msg = Box(xi=p.xi, u=p.u, salt=p.salt, tags=H(N.name, you.n, "tags", p.mac), macs=H(N.name + you.n.encode(), "macs", p.rec.mac))
        if H(N.name, you.n, "tags", (N.p["k"][me.n] + smul(msg.xi, me.delta)) % Q) != msg.tags or H(N.name, you.n, "dither", msg.salt, msg.u) != p.comu:
            raise Caught("point")
        theirs = bits(index((crt(msg.xi, msg.u, 8) + SIG * (you.n == "B")) % (8 * Q), B1), B1 + 3)
        c = audit_adder(me, mine.rec, theirs, N.name + you.n.encode(), p.com, msg.salt, msg.macs, S.rules)
        if "output" in S.rules and H(N.name, you.n, "out", H(msg.salt, "salt"), theirs[-3:] ^ c[-3:]) != p.comout:
            raise Caught("output")


def open_arcs(N):
    if any(H(N.name, n, "out", H(N.p[n].salt, "salt"), N.p[n].rec.out) != N.p[n].comout for n in "AB"):
        raise Caught("arc")
    N.g = value(N.p["A"].rec.out ^ N.p["B"].rec.out).reshape(L, 256)
    N.state = "free"


def masks(seed, u, wide=0):
    r = stream(seed, "masks")
    m, m2, u2 = r.integers(-252, 252, (L, 256)), r.integers(-9, 9, (K, 256)) + wide, r.integers(0, 16, (K, 256))
    return 8 * m + u, 16 * m2 + u2, u2


pad = lambda seed: bits(stream(seed, "pad").integers(0, 16, K * 256), 4)
public = lambda key, g: (OFF - 16 * apply(key.A, 2 * G * g + C0)) % Q


def make_attempt(S, N, cheat=None, shift=None, wide=0):
    """Masks, the stored value V, the rounding of w on hidden places, and all commitments. wide moves B's mask out of its range."""
    if N.state != "free":
        raise Stall("refused")
    S.count += 1
    T = Box(name=S.name + b"a" + S.count.to_bytes(4, "little"), N=N, p={}, state="new", wide=wide)
    N.state = "locked"
    for me in (S.A, S.B):
        n, seed = me.n, me.rng.bytes(32)
        M, M2, u2 = masks(seed, N.p[n].u, wide * (n == "B"))
        V = (M2 - 2 * apply(S.key.A, M)) % Q
        xi2 = (2 * apply(S.key.A, N.p[n].xi) + V + (n == "B") * public(S.key, N.g)) % Q
        T.p[n] = Box(seed=seed, M=M, M2=M2, u2=u2, V=V, xi2=xi2, X=crt(xi2, u2 + OFF * (n == "B"), 16), salt=[me.rng.bytes(32) for _ in range(5)])
    I = {n: index((T.p[n].X + SIG2 * (n == "B")) % (16 * Q), B2) for n in "AB"}
    if shift:
        I[shift[0]] = (I[shift[0]] + shift[1]) % 2**(B2 + 4)
    a, b = T.p["A"], T.p["B"]
    a.rec, b.rec = adder(S.rng, S.A, S.B, I["A"], I["B"], B2 + 4, 4, cheat)
    for n in "AB":
        p = T.p[n]
        p.com, p.comV = H(T.name + n.encode(), "wires", p.salt[0], p.rec.c), H(T.name, n, "V", p.salt[1], p.V)
    a.zeta = S.A.rng.bytes(32)
    a.comz, a.comm = H(T.name, "zeta", a.zeta), H(T.name, "masks", a.salt[2], a.seed, N.p["A"].u)
    T.hat = a.rec.out ^ pad(a.zeta)                                                    # A -> B, ahead of the commitments
    b.comout = H(T.name, "out", b.salt[2], b.rec.out)
    d = np.stack([(b.M + 2016) % 168, (b.M + 2016) // 168])
    r, b.dmac, T.dkey = svole(S.rng, S.A, (2, L, 256))
    b.cor, b.d = (d - r) % Q, d
    b.comc = H(T.name, "corrections", b.salt[3], b.cor)
    x, mac, key = svole(S.rng, S.A, (DEG - 1, 2))                                      # masks over the extension, each from two values
    lift = lambda v: (v[:, 0] + emul(v[:, 1], np.array([0, 1]))) % Q
    b.rx, b.rmac, T.rkey = x, lift(mac), lift(key)
    return T


def audit_attempt(S, T):
    """The attempt and its nonce open whole, and both end."""
    T.state = "dead"
    audit_nonce(S, T.N)
    for me, you in ((S.A, S.B), (S.B, S.A)):
        p, mine, n = T.p[you.n], T.p[me.n], you.n
        M, M2, u2 = masks(p.seed, T.N.p[n].u)
        V = (M2 - 2 * apply(S.key.A, M)) % Q
        if H(T.name, n, "V", p.salt[1], V) != p.comV:
            raise Caught("V")
        xi2 = (2 * apply(S.key.A, T.N.p[n].xi) + V + (n == "B") * public(S.key, T.N.g)) % Q
        theirs = bits(index((crt(xi2, u2 + OFF * (n == "B"), 16) + SIG2 * (n == "B")) % (16 * Q), B2), B2 + 4)
        c = audit_adder(me, mine.rec, theirs, T.name + n.encode(), p.com, p.salt[0], H(T.name + n.encode(), "macs", p.rec.mac), S.rules)
        out = theirs[-4:] ^ c[-4:]
        if "output" in S.rules and (H(T.name, "out", p.salt[2], out) != p.comout if n == "B" else ((out ^ pad(p.zeta) != T.hat).any() or H(T.name, "zeta", p.zeta) != p.comz)):
            raise Caught("output")


def low_passes(key, c, lo, hi):
    """The low part passes for each value in [lo, hi], and at most 55 places may hint."""
    if (lo < LO2).any() or (hi >= HI2).any():
        return False
    e, up, dn = centre(mul(c, key.t0)), (hi + 15 - OFF) // 16 + 18, -((30 + OFF - lo) // 16) - 16
    return int(((up + e > G2) | (dn + e <= -G2)).sum()) <= OMEGA


def roots(u, u2, wide):
    """The statement: three lists of roots, which read the dithers as this party holds them."""
    return [u.reshape(-1, 1) + 8 * np.arange(21), np.arange(24)[None, :] + np.zeros((L * 256, 1), np.int64), u2.reshape(-1, 1) + 16 * (np.arange(-9, 9) + wide)]


def weights(seed):
    r = stream(seed, "chi")
    return [r.integers(0, Q, (n, 2)) for n in (L * 256, L * 256, K * 256)]


def over_pair(f, v):
    return np.stack([f(v[..., 0]), f(v[..., 1])], -1)


def prove(S, T, chi):
    """B's coefficients U_0 to U_23 of the masked sum, as a polynomial in A's key."""
    b = T.p["B"]
    mM = (b.dmac[0] + 168 * b.dmac[1]) % Q
    vals = [(b.d[0], b.dmac[0]), (b.d[1], b.dmac[1]), (b.M2, over_pair(lambda v: 2 * apply(S.key.A, v) % Q, mM))]
    U = np.zeros((DEG + 1, 2), np.int64)
    for (x, mac), rt, w in zip(vals, roots(T.N.p["B"].u, b.u2, T.wide * ("range" not in S.rules)), chi):
        d, e, mac = rt.shape[1], (rt - x.reshape(-1, 1)) % Q, mac.reshape(-1, 2)
        sig = np.zeros((d + 1, len(e)), np.int64)
        sig[0] = 1
        for k in range(d):
            sig[1:k + 2] = (sig[1:k + 2] + sig[:k + 1] * e[:, k]) % Q
        p = w
        for j in range(d, -1, -1):
            U[j + DEG - d] = (U[j + DEG - d] + smul(sig[j], p).sum(0)) % Q
            p = emul(p, mac)
    U[:DEG - 1] = (U[:DEG - 1] + b.rmac) % Q
    U[1:DEG] = (U[1:DEG] - b.rx) % Q
    return U[:DEG]


def terms(S, T, cor, V, u, u2, chi):
    """A's side: the weighted products of its keys, one for each constraint."""
    D = S.A.delta
    k = (T.dkey - smul(cor, D)) % Q
    kM = (k[0] + 168 * k[1] + smul(2016, D)) % Q
    out = []
    for key, rt, w in zip([k[0], k[1], (over_pair(lambda v: 2 * apply(S.key.A, v) % Q, kM) - smul(V, D)) % Q], roots(u, u2, T.wide * ("range" not in S.rules)), chi):
        p = w
        for j in range(rt.shape[1]):
            p = emul(p, (key.reshape(-1, 2) + smul(rt[:, j], D)) % Q)
        for _ in range(DEG - rt.shape[1]):
            p = emul(p, D)
        out.append(p)
    return out


def expected(S, T, parts, U):
    D, tot, p = S.A.delta, sum(x.sum(0) for x in parts) % Q, np.array([1, 0])
    for j in range(DEG):
        if j < DEG - 1:
            tot = (tot + emul(T.rkey[j], p)) % Q
        if j:
            tot = (tot - emul(U[j], p)) % Q
        p = emul(p, D)
    return tot


def sign(S, T, msg, adv=None):
    """One attempt on a message. Returns what ended it: low, high, or a record of the release. adv holds the moves of a cheater."""
    adv, key, N, a, b, R = adv or {}, S.key, T.N, T.p["A"], T.p["B"], S.rules
    if "stop" in R and (S.A.failed or S.B.failed or S.A.pending or S.B.pending):
        raise Stall("an honest party has stopped")
    if T.state != "ready" or N.state != "free":
        raise Stall("refused")
    T.state, N.state, mu = "used", "locked", message_rep(key.pk, msg)
    if H(T.name, "zeta", a.zeta) != a.comz:                                            # 1. A sends its seed
        raise Caught("zeta")
    w1 = value(T.hat ^ pad(a.zeta) ^ b.rec.out).reshape(K, 256)
    msg = adv.get("message", msg)                                                      # a corrupt B may hash another message
    ct = challenge(message_rep(key.pk, msg), w1)
    c = sample_in_ball(ct)
    psi = {n: (N.p[n].xi + 8 * mul(c, getattr(S, n).s)) % Q for n in "AB"}
    low = {n: (2 * apply(key.A, psi[n]) + T.p[n].V + (n == "B") * (public(key, N.g) - 16 * mul(c, key.t))) % Q for n in "AB"}
    V = Box(c=c, w1=w1, psi=psi, low=low, mu=mu)
    if "lie" in adv:
        adv["lie"](V)
    lo = (low["A"] + (low["B"] >> 7 << 7)) % Q                                          # 2. B sends the hash and top bits; 3. A tests
    if "claim" not in adv and not low_passes(key, c, lo, lo + 127):
        N.state = "free"
        return "low"
    N.state = "spent"                                                                  # 4. both spend the nonce
    if "claim" in adv:                                                                 # a corrupt A claims a pass, asks for all 23 bits and closes
        N.state = "spent" if "spent" in R else "free"
        return Box(kind="closed", c=c, psi=psi["B"])
    lo = (psi["A"] + (psi["B"] >> 7 << 7)) % Q
    if (lo < LO).any() or (lo + 127 >= HI).any():
        return "high"
    p, p2 = (psi["A"] + psi["B"]) % Q, (low["A"] + low["B"]) % Q
    V.p, V.p2, V.T = p, p2, T
    seen = {}
    for me, you in ((S.B, S.A), (S.A, S.B)):                                           # 5 and 6. whole values, tags and V, each way
        n = you.n
        tags = H(T.name, n, "psi", mu, (N.p[n].mac + 8 * over_pair(lambda v: mul(c, v), you.smac)) % Q)
        want = (N.p["k"][me.n] + 8 * over_pair(lambda v: mul(c, v), me.skey) + smul(psi[n], me.delta)) % Q
        seen[n] = (low[n] - 2 * apply(key.A, psi[n]) - (n == "B") * (public(key, N.g) - 16 * mul(c, key.t))) % Q
        if "tag" in R and H(T.name, n, "psi", mu, want) != tags:
            me.failed += 1
            raise Caught("tag")
        if "v-check" in R and H(T.name, n, "V", T.p[n].salt[1], seen[n]) != T.p[n].comV:
            me.failed += 1
            raise Caught("V")
        if "v-check" not in R:
            seen[n] = T.p[n].V
        if not low_passes(key, c, p2, p2) or (p < LO).any() or (p >= HI).any():
            me.failed += 1
            raise Caught("window")
    if "wait" in adv and adv["wait"](V):                                               # the cheater drops the attempt before any test
        return "dropped"
    chi = weights(S.A.rng.bytes(32))                                                   # A's seed went with step 5
    U = prove(S, T, chi)
    if H(T.name, "corrections", b.salt[3], b.cor) != b.comc or H(T.name, "out", b.salt[2], b.rec.out) != b.comout:
        raise Caught("opening")
    if "c-check" in R and challenge(mu, value(a.rec.out ^ b.rec.out).reshape(K, 256)) != ct:
        S.A.failed += 1
        raise Caught("challenge")
    hu, hu2 = (p + N.g - N.p["A"].u) % 8, (p2 + w1 - OFF - a.u2) % 16                  # 7. A locks its seed under the term that it expects
    if "guess" in adv:
        adv["guess"](S, T, seen["B"], hu, hu2, chi, U[1:] if "hide-u0" in R else np.roll(U, -1, 0))      # U_1 to U_23, then U_0 if it is sent
    kA = H(T.name, "lock", mu, expected(S, T, terms(S, T, b.cor, seen["B"], hu, hu2, chi), U), n=64)
    S.A.pending = 1
    kB = H(T.name, "lock", mu, U[0], n=64) if "lock" in R else kA
    V.opened = H(kA, "tag") == H(kB, "tag")
    M, M2, u2 = masks(a.seed, N.p["A"].u)                                              # 8. B opens and checks
    V.true = ((N.p["A"].u + N.p["B"].u - p - N.g) % 8 == 0).all() and ((u2 + b.u2 + OFF - p2 - w1) % 16 == 0).all()
    V.y = (((N.p["A"].X >> 3) + (N.p["B"].X >> 3) - (M >> 3) - (b.M >> 3)) - 2 * G * N.g - C0) % Q
    V.z = centre((p + N.g - M - b.M) * pow(8, -1, Q) - C0)
    if not V.opened:
        if adv.get("corrupt") != "B":
            S.B.failed += 1
        return Box(kind="shut", V=V)
    if adv.get("corrupt") != "B":
        if H(T.name, "masks", a.salt[2], a.seed, N.p["A"].u) != a.comm or ((M2 - 2 * apply(key.A, M) - seen["A"]) % Q).any() or not V.true:
            S.B.failed += 1
            return Box(kind="shut", V=V)
    h = high_bits(apply(key.A, V.z) - mul(c, key.t1 << D)) != w1
    S.A.pending = 0
    sig = sig_encode(ct, V.z, h) if h.sum() <= OMEGA and np.abs(V.z).max() < G1 else None
    plain = stock(key, V.y, mu)
    return Box(kind="released", V=V, sig=sig, good=accepted(key, sig, msg), same=sig is not None and sig == plain, refused=plain is None)


def fresh(S, pool, f=0.0, nonce=None, attempt=None):
    """One attempt that has passed the coin, on a carried nonce or a new one. Audited items end, and the loop goes on."""
    while True:
        while not pool:
            N = make_nonce(S, **(nonce() if nonce else {}))
            if S.rng.random() < f:
                audit_nonce(S, N)
            else:
                open_arcs(N)
                pool.append(N)
        N = pool.pop()
        T = make_attempt(S, N, **(attempt() if attempt else {}))
        if S.rng.random() < f:
            audit_attempt(S, T)
            continue
        T.state, N.state = "ready", "free"
        return T


def releases(S, n, f=0.0, nonce=None, attempt=None, adv=None, most=10**9):
    """Attempts until n of them reach the lock, a party stops, or most have run."""
    pool, out, runs = [], [], 0
    while len(out) < n and runs < most:
        runs += 1
        try:
            T = fresh(S, pool, f, nonce, attempt)
            r = sign(S, T, b"message %d" % S.count, adv)
        except (Caught, Stall) as e:
            out.append(Box(kind=type(e).__name__, why=str(e)))
            if "stop" in S.rules:
                break
            continue
        if r == "low":
            pool.append(T.N)
        elif not isinstance(r, str):
            r.T = T
            out.append(r)
            if r.kind == "shut" and "stop" in S.rules:
                break
    return out, runs


def one(m, j):
    e = np.zeros(m, np.uint8)
    e[j] = 1
    return e


def false_correction(rng, who, m, places):
    """The sender adds 1 at one transfer and guesses the receiver's bit."""
    i0, e, guess = rng.integers(1, places), one(m, rng.integers(m)), rng.integers(2, dtype=np.uint8)
    if who == "A":
        return "A", lambda i, x, c: (x, e * (i == i0), e * guess * (i == i0))
    return "B", lambda i, x, c: (x, x ^ (e * (i == i0)), e * guess * (i == i0))


def caught(step, n):
    got = stalls = 0
    for _ in range(n):
        try:
            step()
        except Caught:
            got += 1
        except Stall:
            stalls += 1
    return got, n - stalls


def low_index(rng, place, steps):
    """B names points whose indices hold the given number below the given place."""
    I = (rng.integers(0, 2**(B1 + 3 - place), (L, 256)) << place) + steps
    X = (-((-I * Q) >> B1) - SIG) % (8 * Q)
    return "B", X % Q, X % 8


def kinds(out):
    return ", ".join("%d %s" % (sum(r.kind == k for r in out), k) for k in sorted({r.kind for r in out}))


rng = np.random.default_rng(204)
key = keygen(rng)
aside = np.random.default_rng(205)                                                     # a second source, for the plays that name it
new = lambda drop=(), source=rng, **k: session(source, key, ALL - set(drop), **k)

print("1. Honest runs, one item in 16 audited")
out, runs = releases(new(), 60, f=1 / 16)
print("   %d attempts took a message: %s" % (runs, kinds(out)))
check("each release is FIPS 204's on the same nonce, and the verifier accepts", len(out) == 60 and all(r.kind == "released" and r.good and r.same for r in out))
for end in (0, 1):
    def ends():
        I = rng.integers(0, 2**(B1 + 3), (L, 256)) + end
        X = (-((-I * Q) >> B1) - end - SIG) % (8 * Q)
        return dict(named=("B", X % Q, X % 8))
    out, runs = releases(new(), 10, f=1 / 16, nonce=ends, adv=dict(corrupt="B"))
    check("the same with B's points at the %s end of their cells: %s" % (("low", "high")[end], kinds(out)), all(r.kind == "released" and r.good and r.same for r in out))
keep = LO2, HI2
LO2, HI2 = EPS2, Q - EPS2
out, runs = releases(new(["stop"]), 12)
LO2, HI2 = keep
n = sum(r.kind == "released" and not r.same for r in out)
check("control, no margin 16 beta on the low part: %d of %d releases differ" % (n, len(out)), n >= 3)

print("2. A false correction by the sender of a transfer, in audited items")
for who in "AB":
    for drop, source in (((), rng), (("wires",), aside), (("wires", "output"), rng)):
        S = new(drop, source)
        got, n = caught(lambda: audit_nonce(S, make_nonce(S, cheat=false_correction(source, who, L * 256, B1 + 2))), 300)

        def step():
            N = make_nonce(S)
            open_arcs(N)
            audit_attempt(S, make_attempt(S, N, cheat=false_correction(source, who, K * 256, B2 + 3)))
        got2, n2 = caught(step, 60)
        name = "%s cheats, %s: caught in %d of %d nonces and %d of %d attempts" % (who, ("all rules", "wires not checked", "wires and output shares not checked")[len(drop)], got, n, got2, n2)
        check(name, (120 <= got <= 180 and 18 <= got2 <= 42, 15 <= got <= 60 and 2 <= got2 <= 20, (got, got2) == (0, 0))[len(drop)])

print("3. A false choice bit, at a place where a carry comes in once in 256 runs")
for drop in ((), ("choices",)):
    S = new(drop)
    plan = lambda e: ("B", lambda i, x, c: (x ^ (e * (i == B1 - 1)), x, 0))
    got, n = caught(lambda: audit_nonce(S, make_nonce(S, cheat=plan(one(L * 256, rng.integers(L * 256))), named=low_index(rng, B1 - 1, 256))), 200)
    check("%s: caught in %d of %d" % ("choices not checked" if drop else "all rules", got, n), got <= 5 if drop else got == n)

print("4. A false correction at the first top place, and a stall if the arcs show that the guess is wrong")
for drop in ((), ("audit-first",)):
    S = new(drop)

    def step():
        j, guess = rng.integers(L * 256), rng.integers(2, dtype=np.uint8)
        e = one(L * 256, j)
        N = make_nonce(S, cheat=("B", lambda i, x, c: (x, x ^ (e * (i == B1)), e * guess * (i == B1))), named=low_index(rng, B1, 256))
        if drop and N.p["A"].rec.out[0, j] ^ N.p["B"].rec.c[B1, j] != guess:      # A's bit, if no carry came in
            raise Stall
        audit_nonce(S, N)
    got, n = caught(step, 300)
    check("%s: caught in %d of the %d runs that reach the audit" % ("arcs open first" if drop else "all rules", got, n), got <= 5 if drop else 120 <= got <= 180)

print("5. B bends every carry of the nonce, so that the arcs have many edges")
for drop in ((), ("lock", "stop")):
    plans, cuts, held, out = {}, 0, True, []

    def bent():
        opt = rng.integers(0, 4, (B1, L * 256))
        ch, ad, fl = (np.array(t, np.uint8)[opt] for t in ((0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 0, 1)))
        plans["last"] = ch, ad, fl
        return dict(cheat=("B", lambda i, x, c: (ch[i], ad[i], fl[i]) if i < B1 else (x, x, 0)))
    for _ in range(5):
        S, pool = new(drop), []
        while True:
            N = make_nonce(S, **bent())
            open_arcs(N)
            T = make_attempt(S, N)
            T.state, N.state = "ready", "free"
            r = sign(S, T, b"bent %d" % S.count, dict(corrupt="B"))
            if not isinstance(r, str):
                break
        out.append(r)
        if r.V.opened:                                                                 # B holds psi_A and u_A, and knows its own circuit
            (ch, ad, fl), V, b = plans["last"], r.V, N.p["B"].rec.i
            Z, d = (crt(V.psi["A"], N.p["A"].u, 8) + 8 * mul(V.c, S.B.s)).reshape(-1, 1), np.arange(-54, 55)
            a = index((Z - 8 * d) % (8 * Q), B1)
            c, g = np.zeros(a.shape, np.int64), np.zeros(a.shape, np.int64)
            for i in range(B1 + 3):
                x = (a >> i) & 1
                if i >= B1:
                    g += (x ^ b[i][:, None] ^ c) << (i - B1)
                u, v, w = ((ch[i] * (i > 0), ad[i], fl[i]) if i < B1 else (b[i], b[i], 0 * b[i]))
                c = (x & c) ^ (x & v[:, None]) ^ (u[:, None] & c) ^ w[:, None]
            fits, true = g == N.g.reshape(-1, 1), centre(mul(V.c, key.s1)).reshape(-1)
            inside = np.abs(true) <= 54
            cuts += int((~fits.all(1)).sum())
            held &= bool(fits[np.nonzero(inside)[0], true[inside] + 54].all())
    if drop:
        check("no lock: %s, none FIPS 204's; B reads %d bounds on c s1 inside three deviations, all true" % (kinds(out), cuts), cuts >= 3 and held and not any(r.same for r in out))
    else:
        check("all rules: %s, and A's mark stands" % kinds(out), all(r.kind == "shut" for r in out) and S.A.pending == 1)

print("6. A moves indices by half an arc, and tests candidates for B's dithers offline")


def masked(S, T, V, chi, sent):
    """U_1 to U_23 each differ from the term with no mask, the 23 masks differ, and other masks under A's keys give a true proof with any drawn terms."""
    b, want = T.p["B"], stream(T.name, "terms").integers(0, Q, (DEG, 2))
    keep, b.rx, b.rmac = (b.rx, b.rmac), 0 * b.rx, 0 * b.rmac
    bare = prove(S, T, chi)
    for k in range(DEG - 1, 0, -1):
        b.rx[k - 1] = (bare[k] + (b.rmac[k] if k < DEG - 1 else 0) - want[k]) % Q
        b.rmac[k - 1] = (T.rkey[k - 1] + emul(b.rx[k - 1], S.A.delta)) % Q
    U = prove(S, T, chi)
    b.rx, b.rmac = keep
    true = (expected(S, T, terms(S, T, b.cor, V, T.N.p["B"].u, b.u2, chi), U) == U[0]).all()
    return true and (U[1:] == want[1:]).all() and (sent[:DEG - 1] != bare[1:]).any(1).all() and len(np.unique(b.rx, axis=0)) == DEG - 1


for drop in ((), ("hide-u0",)):
    found, hidden, marks, steps = [], [], 0, np.zeros((L, 256), np.int64)
    steps[0, :10] = 2**(B1 - 1)

    def search(S, T, V, hu, hu2, chi, sent):
        """A forms the constant term for each of 1,024 candidates, and looks for it among all the terms that B has sent."""
        base = terms(S, T, T.p["B"].cor, V, hu, hu2, chi)
        diff = (terms(S, T, T.p["B"].cor, V, (hu - (steps > 0)) % 8, hu2, chi)[0] - base[0])[:10] % Q
        e = bits(np.arange(1024), 10).T.astype(np.int64)
        U0 = (expected(S, T, base, np.vstack([0 * sent[:1], sent])) + e @ diff) % Q
        hit = np.nonzero((U0[:, None] == sent[None]).all(2).any(1))[0]
        found.append(len(hit) == 1 and ((hu[0, :10] - e[hit[0]] - T.N.p["B"].u[0, :10]) % 8 == 0).all())
        hidden.append(masked(S, T, V, chi, sent))
        raise Stall
    for _ in range(5):
        S = new(drop)
        releases(S, 1, nonce=lambda: dict(shift=("A", steps)), adv=dict(corrupt="A", guess=search))
        marks += S.B.failed
    check("%s, ten indices: a sent term confirms one of 1,024 candidates in %d of %d attempts, the terms U_1 to U_23 are masked in %d, and B holds %d marks" % ("B sends its constant term" if drop else "all rules", sum(found), len(found), sum(hidden), marks),
          marks == 0 and len(found) == sum(hidden) == 5 and sum(found) == (5 if drop else 0))
out = [releases(new(), 1, nonce=lambda: dict(shift=("A", steps)), adv=dict(corrupt="A"))[0][0] for _ in range(4)]
check("all rules, A sends its lock: %s" % kinds(out), all(r.kind == "shut" for r in out))


def aimed(V):
    """With an index of A moved by half an arc, B's dither lies one under the expected one exactly if c s1 <= th. So psi gives it, but where th is small.
    A closes each attempt that has no such place."""
    p = V.T.N.p["A"]
    V.T.c, V.T.th = V.c, ((V.p - (p.X - SIG + Q - (value(p.rec.i).reshape(L, 256) * Q >> B1)) % (8 * Q)) // 8).reshape(-1)
    return not (np.abs(V.T.th) <= 54).any()


for drop in ((), ("hide-u0",)):
    near, marks = [], 0

    def search(S, T, V, hu, hu2, chi, sent):
        """A forms the constant term for each choice at the places that psi leaves open."""
        at = np.nonzero(np.abs(T.th) <= BETA)[0]
        high = (hu - (T.th > BETA).reshape(L, 256)) % 8
        base = terms(S, T, T.p["B"].cor, V, high, hu2, chi)
        diff = (terms(S, T, T.p["B"].cor, V, (high - 1) % 8, hu2, chi)[0] - base[0])[at] % Q
        e = bits(np.arange(2**len(at)), len(at)).T.astype(np.int64)
        U0 = (expected(S, T, base, np.vstack([0 * sent[:1], sent])) + e @ diff) % Q
        hit, true = np.nonzero((U0[:, None] == sent[None]).all(2).any(1))[0], centre(mul(T.c, key.s1)).reshape(-1) <= T.th
        near.extend((len(hit) == 1, len(hit) == 1 and e[hit[0], k] == true[j], (T.th[j] >= 0) == true[j]) for k, j in enumerate(at) if abs(T.th[j]) <= 54)
        raise Stall
    while len(near) < 20:
        S = new(drop, aside)
        releases(S, 1, nonce=lambda: dict(shift=("A", 2**(B1 - 1))), adv=dict(corrupt="A", wait=aimed, guess=search))
        marks += S.B.failed
    read, right, guessed = np.sum(near, 0)
    check("%s, all indices: of %d bounds on c s1 inside three deviations A reads %d, %d of them true, where a guess from psi is right for %d, and B holds %d marks"
          % ("B sends its constant term" if drop else "all rules", len(near), read, right, guessed, marks), marks == 0 and read == right == (len(near) if drop else 0) and guessed < len(near))

print("7. B's mask of w lies 300 outside its range")
for drop, n in (((), 1), (("range",), 8)):
    out = sum((releases(new(drop), n, attempt=lambda: dict(wide=300), adv=dict(corrupt="B"))[0] for _ in range(4 if n == 1 else 1)), [])
    differ = sum(r.kind == "released" and r.refused for r in out)
    check("%s: %s, %d on a nonce that FIPS 204's loop refuses" % ("B names the range" if drop else "all rules", kinds(out), differ), differ >= 2 if drop else all(r.kind == "shut" for r in out))

print("8. A moves its responses into the window after it has seen B's top bits (under all rules a release is an attempt that needed no move)")


def inward(mine, theirs, lo, hi):
    s = (mine + theirs) % Q
    mine += 8192 * ((s < lo + 256).astype(np.int64) - (s >= hi - 256))
    mine %= Q


def lie_both(V):
    inward(V.low["A"], V.low["B"], LO2, HI2)
    inward(V.psi["A"], V.psi["B"], LO, HI)


def lie_nonce(V):
    """A picks another response, and keeps the relation with its committed V."""
    old = V.psi["A"].copy()
    V.psi["A"][0, 0] = (old[0, 0] + 8192) % Q
    V.low["A"] += 2 * apply(key.A, V.psi["A"] - old)
    V.low["A"] %= Q


for name, drop, lie, works in (("both parts, all rules", (), lie_both, 0), ("both parts, no tag", ("tag",), lie_both, 0),
                               ("both parts, no tag and no check of V", ("tag", "v-check"), lie_both, 1),
                               ("the low part, all rules", (), lambda V: inward(V.low["A"], V.low["B"], LO2, HI2), 0),
                               ("the low part, no check of V", ("v-check",), lambda V: inward(V.low["A"], V.low["B"], LO2, HI2), 1),
                               ("another response that fits V, all rules", (), lie_nonce, 0), ("the same with no tag", ("tag",), lie_nonce, 0)):
    out = releases(new(drop + ("stop",)), 10 if works else 4, adv=dict(corrupt="A", lie=lie))[0]
    differ = [r for r in out if r.kind == "released" and not r.same]
    check("%s: %s; %d releases are not FIPS 204's, whose loop refuses %d of these nonces, and the verifier accepts %d" % (name, kinds(out), len(differ), sum(r.refused for r in differ), sum(r.good for r in differ)),
          len(differ) >= 4 if works else not differ)

print("9. B hashes a message that A did not take")
for drop in ((), ("c-check",)):
    out = [releases(new(drop), 1, adv=dict(corrupt="B", message=b"not approved"))[0][0] for _ in range(3)]
    n = sum(r.kind == "released" and r.good for r in out)
    check("%s: %s, %d forgeries" % ("A does not check the hash" if drop else "all rules", kinds(out), n), n == (3 if drop else 0))

print("10. B binds a false share, one coefficient off by 1")
off = np.zeros((L, 256), np.int64)
off[2, 7] = 1
for drop in ((), ("lock",)):
    out = [releases(new(drop, tilt=("B", off)), 1, adv=dict(corrupt="B"))[0][0] for _ in range(4)]
    refused = sum(r.kind == "released" and r.refused for r in out)
    check("%s: %s, %d on a nonce that FIPS 204's loop refuses" % ("no lock" if drop else "all rules", kinds(out), refused),
          refused >= 1 and all(r.kind == "released" for r in out) if drop else all(r.kind == "shut" for r in out))

print("11. B moves all its indices a little, so that a test of the lock reads the key")
moved = dict(nonce=lambda: dict(shift=("B", -33)), attempt=lambda: dict(shift=("B", -9)), adv=dict(corrupt="B"))


def bounds(r):
    """What B knows ahead of the lock: it opens exactly if c s1 <= th and c s2 >= th2 at each place."""
    T, N, V = r.T, r.T.N, r.V
    i1, i2 = value(N.p["B"].rec.i).reshape(L, 256), value(T.p["B"].rec.i).reshape(K, 256)
    a0 = centre(-((i1 * Q) >> B1) + N.p["B"].X, 8 * Q)
    a2 = centre(-((i2 * Q) >> B2) + T.p["B"].X, 16 * Q)
    return (V.p - a0) // 8, -((V.p2 - a2) // 16)


def reads(r):
    th, th2 = bounds(r)
    return int((np.abs(th) <= 54).sum() + (np.abs(th2) <= 54).sum())


out, runs = releases(new(["stop"]), 30, **moved)
agree = sum(r.V.opened == bool((centre(mul(r.V.c, key.s1)) <= bounds(r)[0]).all() and (centre(mul(r.V.c, key.s2)) >= bounds(r)[1]).all()) for r in out)
check("no audit and no stop: %s in %d attempts; %d verdicts are those that the bounds predict; %d bounds lie inside three deviations, in %d verdicts" % (kinds(out), runs, agree, sum(map(reads, out)), sum(reads(r) > 0 for r in out)),
      agree == len(out) == 30 and sum(map(reads, out)) >= 6 and 0 < sum(r.V.opened for r in out) < 30)
ends, tests = [], []
for _ in range(16):
    out, runs = releases(new(), 10**6, f=1 / 16, **moved)
    ends.append(out[-1].kind)
    tests.append(sum(reads(r) > 0 for r in out if r.kind in ("released", "shut")))
check("all rules, 16 lives with no mark at the start: %d end at an audit and %d at a shut lock, after %.2f such tests in the mean and %d at most" % (ends.count("Caught"), ends.count("shut"), np.mean(tests), max(tests)),
      ends.count("Caught") + ends.count("shut") == 16 and max(tests) <= 6)


def regress(n, s):
    """The tests on one polynomial of s1, drawn directly: a row of the challenge, a bound and the verdict. A logistic fit guesses s."""
    X = np.zeros((n, 257), np.float32)
    X[np.arange(n)[:, None], np.argsort(rng.random((n, 256), dtype=np.float32), 1)[:, :TAU]] = rng.integers(0, 2, (n, TAU)) * 2 - 1
    th = rng.integers(-56, 54, n)
    y = (X[:, :256] @ s.astype(np.float32) <= th).astype(np.float32)
    X[:, 256], w = (th + 0.5) / 16, np.zeros(257)
    for _ in range(12):
        p = 1 / (1 + np.exp(-np.clip(X @ w.astype(np.float32), -30, 30)))
        near = np.nonzero(p * (1 - p) > 1e-6)[0]
        Xn = X[near]
        w += np.linalg.solve((Xn * (p * (1 - p))[near, None]).T.astype(np.float64) @ Xn + 1e-3 * np.eye(257), X.T @ (y - p) - 1e-3 * w)
    return int((np.rint(-16 * w[:256] / w[256]) == s).sum())


rate = 1280 * 8 * 110 / Q * 0.17 / 5
got, few = regress(30000, key.s1[0]), regress(40, key.s1[0])
check("a model of the tests with no stop: 30,000 give %d of 256 coefficients (about %.0f million attempts), and 40 give under 60" % (got, 30000 / rate / 1e6), got >= 250 and few < 60)

print("12. One nonce under two challenges: A claims a pass, takes all bits of B's response and closes")
for drop in ((), ("spent",)):
    shares = forged = refused = 0
    for _ in range(3):
        S, seen = new(drop), []
        N = make_nonce(S)
        open_arcs(N)
        try:
            for msg in (b"first", b"second"):
                T = make_attempt(S, N)
                T.state, N.state = "ready", "free"
                seen.append(sign(S, T, msg, dict(corrupt="A", claim=True)))
        except Stall:
            refused += 1
            continue
        inv = np.array([pow(int(x), -1, Q) for x in ntt(8 * (seen[0].c - seen[1].c) % Q)])
        share = intt(ntt(seen[0].psi - seen[1].psi) * inv % Q)
        s1 = centre(S.A.s + share)
        found, mu = Box(A=key.A, s1=s1, s2=centre(key.t - apply(key.A, s1)), t0=key.t0), message_rep(key.pk, b"not approved")
        tries = (stock(found, rng.integers(1 - G1, G1 + 1, (L, 256)), mu) for _ in range(200))
        shares, forged = shares + (share == key.share["B"]).all(), forged + accepted(key, next((x for x in tries if x), None), b"not approved")
    check("%s: B refuses a second attempt in %d of 3 runs; one division gives its share in %d, and a forgery in %d" % ("a close frees a spent nonce" if drop else "all rules", refused, shares, forged),
          (refused, shares, forged) == ((0, 3, 3) if drop else (3, 0, 0)))
print("all checks hold" if not bad else "FAILED: %d" % len(bad))
sys.exit(1 if bad else 0)
