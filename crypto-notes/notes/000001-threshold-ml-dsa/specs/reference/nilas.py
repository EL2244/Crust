#!/usr/bin/env python3
"""Nilas in Python: a reference written from the text of the specification alone.
It holds cSHAKE256 on a small Keccak, ML-DSA (FIPS 204), and each function of the specification under its
own name. A file whose list is of ML-DSA-87 keys is read with the constants of the appendix. It is slow and not constant-time. It needs numpy and mpmath.
  python3 nilas.py VECTORS          recompute each line from the seeds (the "transcript" lines have none)
  python3 nilas.py VECTORS --plant  change one constant or step at a time, and show a line that fails
"""
import bisect, functools, hashlib, io, struct, sys
from types import SimpleNamespace as Obj
import mpmath, numpy as np

# ---------- Keccak, cSHAKE256 and G ----------
M64, MOVES, RC, NEXT, x, y, r = (1 << 64) - 1, [], [0] * 24, [i - i % 5 + (i + 1) % 5 for i in range(25)], 1, 0, 1
for t in range(24):  # the lane moves and rotations of rho and pi, and the round constants
    MOVES.append((y + 5 * ((2 * x + 3 * y) % 5), x + 5 * y, (t + 1) * (t + 2) // 2 % 64))
    x, y = y, (2 * x + 3 * y) % 5
    for j in range(7):
        r = ((r << 1) ^ ((r >> 7) * 0x71)) % 256
        RC[t] |= (r >> 1 & 1) << ((1 << j) - 1)

def keccak_f(a):
    for rc in RC:
        c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        d = [c[x - 1] ^ ((c[x - 4] << 1 | c[x - 4] >> 63) & M64) for x in range(5)]
        b = [a[0] ^ d[0]] * 25
        for dst, src, r in MOVES:
            v = a[src] ^ d[src % 5]
            b[dst] = (v << r | v >> (64 - r)) & M64
        a = [b[i] ^ (~b[n] & b[NEXT[n]]) for i, n in enumerate(NEXT)]
        a[0] ^= rc
    return a

class Sponge:  # the output stream of Keccak at a given rate; read(n) returns the next n bytes
    def __init__(self, rate, data, suffix):
        data = bytearray(data) + bytes([suffix]) + bytes(-(len(data) + 1) % rate)
        data[-1] |= 0x80
        self.rate, self.state, self.left = rate, [0] * 25, b""
        for o in range(0, len(data), rate):
            lanes = struct.unpack("<25Q", data[o:o + rate] + bytes(200 - rate))
            self.state = keccak_f([s ^ v for s, v in zip(self.state, lanes)])
    def read(self, n):
        while len(self.left) < n:
            self.left += struct.pack("<25Q", *self.state)[:self.rate]
            self.state = keccak_f(self.state)
        out, self.left = self.left[:n], self.left[n:]
        return out
def cshake(rate, custom, data):  # empty function name; a customization string of 1 to 31 bytes
    head = bytes([1, rate, 1, 0, 1, 8 * len(custom)]) + custom
    return Sponge(rate, head + bytes(rate - len(head)) + data, 0x04)
PREFIX = b"nilas/"
def G(label, x): return cshake(136, PREFIX + label.encode(), x)
def H(x, n): return hashlib.shake_256(x).digest(n)

# ---------- ML-DSA-65. Polynomials are int64 arrays of coefficients, and products are convolutions. ----------
Q, D, TAU, GAMMA1, GAMMA2, ETA, BETA, OMEGA, K, L = 8380417, 13, 49, 1 << 19, 261888, 4, 196, 55, 6, 5
SET, CT, PK, SIG = 65, 48, 1952, 3309  # the set, and bytes of ctilde, a public key and a signature
ZETA, BLOCK = np.array([pow(1753, int(f"{k:08b}"[::-1], 2), Q) for k in range(256)]), 168
def intt(w):
    for n in (128, 64, 32, 16, 8, 4, 2, 1):
        v = w.reshape(n, 2, -1)
        w = np.stack([v[:, 0] + v[:, 1], -ZETA[n:2 * n][::-1, None] * (v[:, 0] - v[:, 1])], 1) % Q
    return w.reshape(256) * 8347681 % Q
def mul(a, v):  # a times each polynomial of v in Z[X]/(X^256 + 1); exact while the sums fit 63 bits
    full = np.array([np.append(np.convolve(a, p), 0) for p in v])
    return full[:, :256] - full[:, 256:]
def matvec(A, v): return np.array([sum(mul(a, [p % Q])[0] for a, p in zip(row, v)) for row in A]) % Q
def size(v): return int(np.abs(v).max())
def centre(v, m): return (v + (m - 1) // 2) % m - (m - 1) // 2  # mod+-: into (-m/2, m/2]
def pack(v, bits):  # SimpleBitPack on all coefficients in order
    b = (np.asarray(v).reshape(-1, 1) >> np.arange(bits)) & 1
    return np.packbits(b.astype(np.uint8), bitorder="little").tobytes()
def unpack(data, bits):
    b = np.unpackbits(np.frombuffer(data, np.uint8), bitorder="little").reshape(-1, bits)
    return (b.astype(np.int64) @ (1 << np.arange(bits))).reshape(-1, 256)
def rej_q(st):  # the reading of RejNTTPoly, in whole blocks
    out = []
    while len(out) < 256:
        b = st.read(BLOCK)
        out += [v for i in range(0, BLOCK, 3) if (v := int.from_bytes(b[i:i + 3], "little") & 0x7FFFFF) < Q]
    return np.array(out[:256])
@functools.cache
def ExpandA(rho):  # returned in the coefficient domain
    entry = lambda r, s: intt(rej_q(io.BytesIO(hashlib.shake_128(rho + bytes([s, r])).digest(1680))))
    return np.array([[entry(r, s) for s in range(L)] for r in range(K)])
def Decompose(r):
    r0 = centre(r % Q, 2 * GAMMA2)
    top = r % Q - r0 == Q - 1
    return np.where(top, 0, (r % Q - r0) // (2 * GAMMA2)), r0 - top
def Power2Round(t): t0 = centre(t % Q, 1 << D); return (t % Q - t0) >> D, t0
def HighBits(r): return Decompose(r)[0]
def LowBits(r): return Decompose(r)[1]
def UseHint(h, r): r1, r0 = Decompose(r); return (r1 + h * np.where(r0 > 0, 1, -1)) % 16
def mu_of(tr, ctx, M): return H(tr + bytes([0, len(ctx)]) + ctx + M, 64)
def SampleInBall(ctilde):
    signs, st, c = int.from_bytes(H(ctilde, 8), "little"), iter(H(ctilde, 1088)[8:]), np.zeros(256, np.int64)
    for i in range(256 - TAU, 256):
        j = next(b for b in st if b <= i)
        c[i], c[j] = c[j], 1 - 2 * (signs >> (i + TAU - 256) & 1)
    return c
def sigEncode(ctilde, z, h):
    spots, ends = bytes(int(j) for row in h for j in np.flatnonzero(row)), np.cumsum(h.sum(1))
    return ctilde + pack(GAMMA1 - z, 20) + spots + bytes(OMEGA - len(spots)) + bytes(ends.tolist())

def KeyGen_internal(xi):
    seed = H(xi + bytes([K, L]), 128)
    rho, rho1, key = seed[:32], seed[32:96], seed[96:]
    halves = lambda r: [v for b in H(rho1 + bytes([r, 0]), 1088) for v in (b & 15, b >> 4) if v < (9 if ETA == 4 else 15)]
    s = np.array([[ETA - v % (2 * ETA + 1) for v in halves(r)[:256]] for r in range(L + K)])
    t1, t0 = Power2Round(matvec(ExpandA(rho), s[:L]) + s[L:])
    return Obj(pk=rho + pack(t1, 10), key=key, s1=s[:L], s2=s[L:], t0=t0)  # both keys, the secret one decoded

def MLDSA_Sign(sk, M, ctx, rnd):
    mu = mu_of(H(sk.pk, 64), ctx, M)
    rho2 = H(sk.key + rnd + mu, 64)
    for kappa in range(0, 65536 - L, L):
        y = GAMMA1 - unpack(b"".join(H(rho2 + struct.pack("<H", kappa + r), 640) for r in range(L)), 20)
        w = matvec(ExpandA(sk.pk[:32]), y)
        c = SampleInBall(ctilde := H(mu + pack(HighBits(w), 4), CT))
        z, r, ct0 = y + mul(c, sk.s1), w - mul(c, sk.s2), mul(c, sk.t0)
        h = (HighBits(r + ct0) != HighBits(r)).astype(np.int64)
        if size(z) < GAMMA1 - BETA and size(LowBits(r)) < GAMMA2 - BETA and size(ct0) < GAMMA2 and h.sum() <= OMEGA:
            return sigEncode(ctilde, z, h)

def MLDSA_Verify(pk, M, sig, ctx):
    if len(pk) != PK or len(sig) != SIG or len(ctx) > 255: return False
    ctilde, z, y = sig[:CT], GAMMA1 - unpack(sig[CT:CT + 640 * L], 20), sig[CT + 640 * L:]
    h, ends = np.zeros((K, 256), np.int64), [0, *y[OMEGA:]]
    for i in range(K):
        if not ends[i] <= ends[i + 1] <= OMEGA: return False
        h[i, list(y[ends[i]:ends[i + 1]])] = 1
    if sigEncode(ctilde, z, h) != sig: return False  # each hint has one valid encoding
    w = matvec(ExpandA(pk[:32]), z) - mul(SampleInBall(ctilde), unpack(pk[32:], 10) << D)
    return size(z) < GAMMA1 - BETA and ctilde == H(mu_of(H(pk, 64), ctx, M) + pack(UseHint(h, w), 4), CT)

# ---------- Nilas: parameters, draws and encodings ----------
NAMES = "Tmax us2 uy1 uy2 bw bz B L R zsup zpoly esup enorm v0 vs".split()
ROWS = [Obj(**dict(zip(NAMES, r))) for r in [
    (3, (1, 5), (346, 949), (277,), 9, 18, 227400, 4640, 46818, 130955, 304752, 62205, 276280, 35304265, 4260),
    (5, (1, 5), (346, 949), (277,), 10, 18, 227400, 4640, 46030, 130955, 304752, 45219, 200888, 18557069, 4260),
    (9, (1, 5), (346, 949), (277,), 11, 18, 227400, 4640, 48312, 130955, 304752, 39857, 177089, 14369588, 4260),
    (17, (1, 4), (346, 631), (195,), 11, 18, 115500, 2357, 48762, 93513, 217625, 29829, 132575, 8028325, 2786),
    (33, (1, 3), (346, 363), (133,), 12, 17, 56400, 1151, 47824, 65488, 152423, 20161, 89663, 3649264, 1639),
    (67, (1, 3), (346,), (85,), 12, 17, 27100, 553, 48537, 45657, 106325, 14821, 65996, 1934842, 1639),
    (128, (1, 2), (243,), (51,), 13, 16, 13600, 277, 47776, 32707, 76345, 10207, 45497, 915272, 820)]]
ROWS87 = [Obj(**dict(zip(NAMES, r[:7] + (r[6] // 60,) + r[7:]))) for r in [
    (3, (1, 2), (246,), (154,), 9, 16, 237800, 48923, 32715, 76052, 54045, 270655, 26618615, 820),
    (9, (1, 2), (246,), (154,), 10, 16, 237800, 49466, 32715, 76052, 32964, 165116, 9871419, 820),
    (17, (1, 2), (246,), (154,), 11, 16, 237800, 49940, 32715, 76052, 25060, 125546, 5683938, 820),
    (33, (1, 2), (156,), (93,), 11, 16, 100800, 50527, 21474, 49954, 18911, 94766, 3215361, 820),
    (67, (1, 1), (113,), (64,), 12, 15, 57400, 49889, 16321, 38042, 12569, 63009, 1422186, 328),
    (128, (1, 1), (66,), (21,), 12, 15, 25400, 50535, 11168, 26491, 9611, 48209, 823351, 328)]]
for row in ROWS + ROWS87: row.uy1, row.uy2 = (1, 7, 49) + row.uy1, (1, 7, 49) + row.uy2  # all nonce weights open alike
LARGER = dict(SET=87, TAU=60, ETA=2, BETA=120, OMEGA=75, K=8, L=7, CT=64, PK=2592, SIG=4627, ROWS=ROWS87, US1=(1, 3),
              SLACK=31, WORST=3602, ROOT=157, PREFIX=b"nilas-87/", VOUCH=b"nilas-87/vouch")
mpmath.mp.prec = 400
COS = np.array([int(mpmath.nint(65536 * mpmath.cospi(mpmath.mpf(k) / 256))) for k in range(512)])
ROOTS = np.outer(np.arange(256), 2 * np.arange(128) + 1)  # k (2j + 1)
US1, SLACK, TRIES, TURN, VOUCH, NEGATIVE, WORST, ROOT = (1, 7), 25, 16, 512, b"nilas/vouch", 1, 2402, 147
def thresholds(num):  # thr_143, ..., thr_1, which rise
    r = [mpmath.exp(-mpmath.mpf(num * k * k) / 8192) for k in range(1, 144)]
    m = [int(mpmath.floor(2 ** 128 * v / (1 + 2 * sum(r)))) for v in r]
    return [sum(m[k:]) for k in range(142, -1, -1)]
THR = thresholds(25)
class Abort(Exception): pass
def need(ok, why):
    if not ok: raise Abort(why)
def Draw(st, u, n):
    def base(b):
        v = int.from_bytes(b, "little")
        return (len(THR) - bisect.bisect_right(THR, v >> 1)) * (-1 if v & 1 == NEGATIVE else 1)
    return np.array([sum(w * np.array([base(st.read(16)) for _ in range(256)]) for w in u) for _ in range(n)])
def Enc(w, bw): return ((w << (bw + 1)) + Q) // (2 * Q) % (1 << bw)
def Dec(x, bw): return (2 * Q * x + (1 << bw)) >> (bw + 1)
def X(e, v): return np.concatenate([v, -v, v], -1)[..., 512 - e:768 - e]  # X^e v for e in [0, 512)
def exponents(st, T): return [int.from_bytes(st.read(2), "little") % TURN for _ in range(T)]
def rises(S, N): return all(a < b for a, b in zip(b"\0" + S, S)) and S[-1] <= N
def digests(F): return [F[o:o + 64] for o in range(0, len(F), 64)]
def padded(label, x, bw):  # (cm, pad): the pad is modulo q for a share and modulo 2^bw for a nonce
    st = G(label, x)
    return st.read(64), np.array([rej_q(st) for _ in range(K)]) if label == "share" else unpack(st.read(32 * K * bw), bw)
def parse_list(raw):  # identity keys in the set of the group's keys only
    T, N = raw[1], raw[2]
    need(raw[0] == SET and 2 <= T <= N <= 128 and len(raw) == 11 + PK * N, "bad list")
    need(len({raw[11 + PK * i:11 + PK * (i + 1)] for i in range(N)}) == N, "a key stands twice")
    return Obj(T=T, N=N, not_after=int.from_bytes(raw[3:11], "little"), lid=G("list", raw).read(64),
        key={i + 1: raw[11 + PK * i:11 + PK * (i + 1)] for i in range(N)}, row=next(r for r in ROWS if T <= r.Tmax))
def filled(pk): return np.isin(unpack(pk[32:], 10), (0, 1023)).sum() <= 96  # the test for blank keys on a listed key
def dates(terms): return struct.unpack("<QQ", terms[:16])
def fit(t, lst): return len(t) > 16 and len(t) == 17 + t[16] and dates(t)[0] <= dates(t)[1] <= lst.not_after
CONFIG = Obj(domain=bytes(32))  # the value that a deployment draws once
@functools.cache
def seed_of(prefix, domain): return G("rho", domain).read(32)
def rho(): return seed_of(PREFIX, CONFIG.domain)
def key_id(lst, S, F, salt, terms): return G("key", lst.lid + bytes([lst.T]) + S + b"".join(F) + salt + terms).read(64)

# ---------- Nilas: shared functions ----------
def OpenSum(label, scope, S, F, ops, e, total, bw):
    need(len(ops) == len(S), "bad length")
    for j in range(len(S)):
        cm, pad = padded(label, scope + S[j:j + 1] + ops[j], bw)
        need(len(ops[j]) == 48 and cm == F[j], "opening does not match its digest")
        total = total - X(e[j], pad)
    return total % (Q if label == "share" else 1 << bw)
def Challenge(w, mu, row):
    shifted = [w + X(kappa, ExpandA(rho())[:, 0]) for kappa in range(TRIES)]
    score = [int((np.maximum(0, row.R + np.abs(LowBits(v)) - GAMMA2) ** 2).sum()) for v in shifted]
    kappa = score.index(min(score))
    w1 = HighBits(shifted[kappa])
    ctilde = H(mu + pack(w1, 4), CT)
    return kappa, w1, ctilde, SampleInBall(ctilde)
def Charge(c):
    re, im = c @ COS[ROOTS % 512], c @ COS[(ROOTS + 384) % 512]
    return (np.abs(re) + SLACK) ** 2 + (np.abs(im) + SLACK) ** 2

# ---------- Nilas: a party p = (sk, lasting, lst, i) and one run. Its application accepts all. ----------
def Offer(p, seed):
    st = G("draw-share", seed + p.lasting + p.lst.lid + bytes([p.i]))
    op, hedge, s1, s2 = st.read(48), st.read(64), Draw(st, US1, L), Draw(st, p.lst.row.us2, K)
    cm, pad = padded("share", p.lst.lid + bytes([p.i]) + op, 0)
    p.offer = (s1, hedge, op, cm)
    return cm + pack((matvec(ExpandA(rho()), s1) + s2 + pad) % Q, 23)

def Open(p, request, terms):
    need(hasattr(p, "offer"), "no offer")
    (s1, hedge, op, cm), T = vars(p).pop("offer"), p.lst.T
    need(request[:len(terms)] == terms, "the request holds other terms")
    request = request[len(terms):]
    need(len(request) == 65 * T + 32 + 736 * K, "bad length")
    S, F, salt, total = request[:T], digests(request[T:65 * T]), request[65 * T:][:32], unpack(request[-736 * K:], 23)
    need(rises(S, p.lst.N) and p.i in S and F[S.index(p.i)] == cm and total.max() < Q and fit(terms, p.lst), "refused")
    p.S, p.p, p.hedge, p.made, p.tr, p.kid = S, S.index(p.i), hedge, 0, None, key_id(p.lst, S, F, salt, terms)
    a = exponents(G("turn", p.kid), T)
    p.opened, p.s1 = (F, total, terms, a), X(a[p.p], s1)
    return op

def Finish(p, ops, rnd):
    need(hasattr(p, "opened"), "no opened offer")
    F, total, terms, a = vars(p).pop("opened")
    try:
        pk = rho() + pack(Power2Round(OpenSum("share", p.lst.lid, p.S, F, ops, a, total, 0))[0], 10)
        need(p.lst.key[p.i] == p.sk.pk, "the list does not hold this identity key")
    except Abort:  # the run ends here
        del p.s1, p.hedge, p.made
        raise
    vouch = MLDSA_Sign(p.sk, p.lst.lid + bytes([p.lst.T]) + p.S + pk + terms, VOUCH, rnd)
    p.tr, p.revealed, p.answered, p.ledger = H(pk, 64), 0, 0, np.zeros(128, np.int64)
    return vouch

def Commit(p, seed):  # returns the reply and the nonce, a list that Reveal empties
    need(hasattr(p, "made") and p.made < p.lst.row.L, "no nonces left")
    row, st = p.lst.row, G("draw-nonce", seed + p.hedge + p.kid + struct.pack("<I", p.made))
    p.made += 1
    op, y1, y2 = st.read(48), Draw(st, row.uy1, L), Draw(st, row.uy2, K)
    cm, pad = padded("nonce", p.kid + bytes([p.i]) + op, row.bw)
    body = (Enc((matvec(ExpandA(rho()), y1) + y2) % Q, row.bw) + pad) % (1 << row.bw)
    return cm + pack(body, row.bw), [(p, p.kid, y1, op, cm)]

def Reveal(p, nonce, request, ctx, M):  # returns the reply and the bound nonce, a list that Answer empties
    need(nonce, "the nonce is spent")
    (maker, kid, y1, op, cm), T, row = nonce.pop(), p.lst.T, p.lst.row
    end = 32 + 64 * T + 32 * K * row.bw
    need(len(ctx) <= 255 and request[end:] == bytes([len(ctx)]) + ctx + M, "the request holds another message")
    salt, F, total = request[:32], digests(request[32:32 + 64 * T]), unpack(request[32 + 64 * T:end], row.bw)
    need(p.tr and maker is p and kid == p.kid and F[p.p] == cm and p.revealed < row.L, "refused")
    p.revealed += 1
    return op, [(p, kid, y1, mu_of(p.tr, ctx, M), salt, F, total)]
def challenge_of(lst, kid, S, mu, salt, F, total, ops):  # steps 2 to 4 of Answer, which the coordinator runs too
    g = exponents(G("spin", kid + mu + salt + b"".join(F)), lst.T)
    w = Dec(OpenSum("nonce", kid, S, F, ops, g, total, lst.row.bw), lst.row.bw)
    return g, Challenge(w, mu, lst.row)

def fits(ledger, e, waiting, row): return int((ledger + e).max()) + (WORST << 32) * waiting <= row.B << 32
def Answer(p, bound, ops):
    need(bound, "the nonce is spent")
    (maker, kid, y1, mu, salt, F, total), row = bound.pop(), p.lst.row
    need(maker is p and kid == p.kid, "another run bound this nonce")
    g, (_, _, _, c) = challenge_of(p.lst, p.kid, p.S, mu, salt, F, total, ops)
    e, waiting = Charge(c), p.revealed - p.answered - 1
    need(fits(p.ledger, e, waiting, row), "budget spent")
    p.ledger, p.answered = p.ledger + e, p.answered + 1
    return pack((X(g[p.p], y1) + mul(c, p.s1) + (1 << row.bz - 1)) % (1 << row.bz), row.bz)

# ---------- Nilas: the coordinator and the verifier ----------
def TestResponse(z, g, opened, c, t, row):  # opened is body - pad of the nonce, and t the rotated public share
    return within(z, centre(X(g, Dec(opened % (1 << row.bw), row.bw)) + mul(c, t) - matvec(ExpandA(rho()), z), Q), c, row)
def within(z, z2, c, row):  # the five parts of the test
    if size(z) > row.zsup or (z ** 2).sum(1).max() > row.zpoly ** 2: return False
    if size(z2) > row.esup or (z2 ** 2).sum() > row.enorm ** 2: return False
    a, b = [(z2 @ COS[(ROOTS + s) % 512] + (1 << 15)) >> 16 for s in (0, 384)]
    return bool(((a ** 2 + b ** 2).sum(0) <= ROOT * 128 * (row.v0 + row.vs * -(-Charge(c) >> 32))).all())

def Combine(zs, pk, challenge, S, passes):  # passes(j) runs TestResponse; returns a signature, a party or None
    (kappa, w1, ctilde, c), z = challenge, sum(zs)
    z[0, kappa] += 1
    w = (matvec(ExpandA(rho()), z) - mul(c, unpack(pk[32:], 10) << D)) % Q
    h = (HighBits(w) != w1).astype(np.int64)
    if size(z) < GAMMA1 - BETA and h.sum() <= OMEGA and (UseHint(h, w) == w1).all(): return sigEncode(ctilde, z, h)
    return next((S[j] for j in range(len(S)) if not passes(j)), None)

def CheckCertificate(lst, cert):
    T, at = lst.T, 1 + lst.T + PK  # the terms start at byte "at"
    need(len(cert) >= at + 17 and cert[0] == T, "bad certificate")
    end = at + 17 + cert[at + 16]
    S, pk, terms = cert[1:1 + T], cert[1 + T:at], cert[at:end]
    need(len(cert) == end + SIG * T and rises(S, lst.N) and fit(terms, lst), "bad certificate")
    for j in range(T):
        need(filled(lst.key[S[j]]) and MLDSA_Verify(lst.key[S[j]], lst.lid + cert[:end], cert[end + SIG * j:][:SIG], VOUCH), "bad vouch")
    return pk, terms

def Verify(pk, terms, now, ctx, M, sig):
    return dates(terms)[0] <= now <= dates(terms)[1] and MLDSA_Verify(pk, M, sig, ctx)

# ---------- The vector file ----------
def run(path):  # yields (name, passed) in the order of the file
    lines = iter([l.strip().split(" =") for l in open(path) if l[0] != "#"])
    def text(name): got, value = next(lines); assert got == name, got; return value.strip()
    def take(name): return bytes.fromhex(text(name))
    def line(name, value): return name, take(name) == (H(value, 32) if name.endswith("digest") else value)
    yield "Keccak gives SHAKE256", all(Sponge(136, bytes(n), 0x1F).read(300) == H(bytes(n), 300) for n in (0, 135, 136, 300))
    yield "cSHAKE128 gives the first NIST sample", cshake(168, b"Email Signature", bytes(range(4))).read(32).hex() == \
        "c1c36925b6409a04f1b504fcbca9d82b4017277cb5ed2b2065fc1d3814d5aaf5"
    sk = {i: KeyGen_internal(take(f"identity seed {i}")) for i in (1, 2, 3)}
    lst = parse_list(take("list head") + b"".join(k.pk for k in sk.values()))
    yield line("list hash", lst.lid)
    CONFIG.domain = take("domain")
    yield line("rho", rho())
    terms, S, row, J = take("terms"), bytes([1, 3]), lst.row, (0, 1)
    seeds = [(take(f"share seed {i}"), take(f"lasting {i}")) for i in S]
    party = [Obj(sk=sk[i], lasting=s[1], lst=lst, i=i) for i, s in zip(S, seeds)]
    offers = [Offer(p, s[0]) for p, s in zip(party, seeds)]
    for j in J: yield line(f"offer {S[j]}", offers[j])
    F, body, salt = [o[:64] for o in offers], [unpack(o[64:], 23) for o in offers], bytes([1] * 32)
    kid = key_id(lst, S, F, salt, terms)
    a = exponents(G("turn", kid), 2)
    request = terms + S + b"".join(F) + salt + pack(sum(X(a[j], body[j]) for j in J) % Q, 23)
    yield line("open request", request)
    ops = [Open(p, request, terms) for p in party]
    for j in J: yield line(f"share opening {S[j]}", ops[j])
    t = [X(a[j], body[j] - padded("share", lst.lid + S[j:j + 1] + ops[j], 0)[1]) % Q for j in J]
    pk = rho() + pack(Power2Round(sum(t))[0], 10)
    yield line("public key", pk)
    yield line("statement digest", lst.lid + bytes([2]) + S + pk + terms)
    cert = bytes([2]) + S + pk + terms + b"".join(Finish(p, ops, bytes(32)) for p in party)
    yield line("certificate with zero rnd digest", cert)
    yield "certificate passes", CheckCertificate(lst, cert) == (pk, terms)
    try: yield "a changed certificate aborts", not CheckCertificate(lst, cert[:9] + bytes([cert[9] ^ 1]) + cert[10:])
    except Abort: yield "a changed certificate aborts", True
    for s in (0, 1):
        ctx, M, salt = take("context"), take("message"), bytes([2 + s] * 32)
        made = [Commit(p, take(f"nonce seed {s} {p.i}")) for p in party]
        for j in J: yield line(f"commitment {S[j]}", made[j][0])
        F, body = [m[0][:64] for m in made], [unpack(m[0][64:], row.bw) for m in made]
        mu = mu_of(H(pk, 64), ctx, M)
        g = exponents(G("spin", kid + mu + salt + b"".join(F)), 2)
        total = sum(X(g[j], body[j]) for j in J) % (1 << row.bw)
        request = salt + b"".join(F) + pack(total, row.bw) + bytes([len(ctx)]) + ctx + M
        yield line("reveal request", request)
        ops, bound = zip(*[Reveal(party[j], made[j][1], request, ctx, M) for j in J])
        for j in J: yield line(f"nonce opening {S[j]}", ops[j])
        replies = [Answer(party[j], bound[j], ops) for j in J]
        for j in J: yield line(f"response {S[j]}", replies[j])
        z = [unpack(reply, row.bz) - (1 << row.bz - 1) for reply in replies]
        _, ch = challenge_of(lst, kid, S, mu, salt, F, total, ops)
        opened = [body[j] - padded("nonce", kid + S[j:j + 1] + ops[j], row.bw)[1] for j in J]
        test = lambda z: lambda j: TestResponse(z[j], g[j], opened[j], ch[3], t[j], row)
        sig = Combine(z, pk, ch, S, test(z))
        yield line("signature", sig)
        yield "signature verifies", Verify(pk, terms, 150, ctx, M, sig)
        yield "another message or date fails", not any(Verify(pk, terms, n, ctx, m, sig) for n, m in ((150, b""), (201, M)))
        for j in J: yield f"response {S[j]} passes TestResponse", test(z)(j)
        bad = [z[0], z[1] + (np.arange(256 * L).reshape(L, 256) == 7)]
        yield "a changed response names its party", Combine(bad, pk, ch, S, test(bad)) == 3
    yield line("charge", struct.pack("<128Q", *Charge(SampleInBall(take("commitment hash")))))
    yield line("thresholds at 16 bytes digest", b"".join(v.to_bytes(16, "little") for v in THR[::-1]))
    yield line("cosines 0 to 511 at 4 bytes digest", struct.pack("<512i", *COS))
    charges = [Charge(SampleInBall(struct.pack("<H", k) + bytes(CT - 2))) for k in range(4641)]
    for row in ROWS:
        same = lambda what, value: (f"row {row.Tmax} {what}", text(f"row {row.Tmax} {what}") == str(value))
        yield same("weights", [list(u) + [0] * (6 - len(u)) for u in (US1, row.us2, row.uy1, row.uy2)])
        yield same("numbers", [vars(row)[n] for n in NAMES[4:]])
        yield line(f"row {row.Tmax} Dec of all values at 8 bytes digest", Dec(np.arange(1 << row.bw), row.bw).astype("<u8").tobytes())
        yield same("offset for 5455 times the place", Challenge(5455 * np.arange(256 * K).reshape(K, 256) % Q, bytes(64), row)[0])
        for waiting in (0, 1, 3):  # challenge k is SampleInBall on the two bytes of k and then zeros
            ledger, k = np.zeros(128, np.int64), 0
            while fits(ledger, charges[k], waiting, row): ledger, k = ledger + charges[k], k + 1
            yield same(f"challenges that fit with {waiting} open", k)
        one, flat, none = np.arange(256 * K) == 0, np.arange(256 * K) < 256, np.zeros(256 * K, np.int64)
        wave = lambda s: np.tile(np.sign(COS[:256]) * (s * np.abs(COS[:256]) >> 16), K)
        for what, z, z2 in (("value of z", lambda s: s * one, lambda s: none), ("value of the gap", lambda s: none, lambda s: s * one),
                            ("flat polynomial", lambda s: s * flat, lambda s: none), ("wave", lambda s: none, wave)):
            fails = lambda s: not within(z(s)[:256 * L].reshape(L, 256), z2(s).reshape(K, 256), SampleInBall(bytes(CT)), row)
            yield same(f"largest {what}", bisect.bisect_left(range(1 << 18), True, key=fails) - 1)
    yield from large_run(line, terms)

def large_run(line, terms):  # party i has seeds of equal bytes: i (identity, share), i + 100 (lasting), i + 200 (nonces)
    S, salt = bytes(range(1, 18)), bytes(32)
    sk = [KeyGen_internal(bytes([i] * 32)) for i in S]
    lst = parse_list(bytes([SET, 17, 17]) + struct.pack("<Q", 1000) + b"".join(k.pk for k in sk))
    party, row = [Obj(sk=k, lasting=bytes([i + 100] * 64), lst=lst, i=i) for i, k in zip(S, sk)], lst.row
    offers = [Offer(p, bytes([p.i] * 64)) for p in party]
    F = [o[:64] for o in offers]
    kid = key_id(lst, S, F, salt, terms)
    total = sum(X(a, unpack(o[64:], 23)) for a, o in zip(exponents(G("turn", kid), 17), offers)) % Q
    yield line("17 of 17 open request digest", request := terms + S + b"".join(F) + salt + pack(total, 23))
    ops = [Open(p, request, terms) for p in party]
    pk = rho() + pack(Power2Round(OpenSum("share", lst.lid, S, F, ops, exponents(G("turn", kid), 17), total, 0))[0], 10)
    yield line("17 of 17 public key digest", pk)
    for p in party: Finish(p, ops, bytes(32))
    for M in (b"\0", b"\1", b"\2"):  # the empty context and a salt of zeros
        made, mu = [Commit(p, bytes([p.i + 200] * 64)) for p in party], mu_of(H(pk, 64), b"", M)
        F = [m[0][:64] for m in made]
        g = exponents(G("spin", kid + mu + salt + b"".join(F)), 17)
        total = sum(X(e, unpack(m[0][64:], row.bw)) for e, m in zip(g, made)) % (1 << row.bw)
        yield line("17 of 17 reveal request digest", request := salt + b"".join(F) + pack(total, row.bw) + b"\0" + M)
        ops, bound = zip(*[Reveal(p, m[1], request, b"", M) for p, m in zip(party, made)])
        replies = [Answer(p, b, ops) for p, b in zip(party, bound)]
        yield line("17 of 17 responses digest", b"".join(replies))
        z = [unpack(r, row.bz) - (1 << row.bz - 1) for r in replies]
        yield line("17 of 17 signature digest", Combine(z, pk, challenge_of(lst, kid, S, mu, salt, F, total, ops)[1], S, None))

PLANTS = [("the customization string opens with another word", "PREFIX", b"Nilas/"),
          ("the base draw has 24 in place of 25 in its exponent", "THR", thresholds(24)),
          ("the sign bit of a draw is read the other way", "NEGATIVE", 0),
          ("a pad modulo q keeps the rest of its last block", "BLOCK", 3),
          ("exponents are reduced modulo 256", "TURN", 256),
          ("vouches are signed under another context", "VOUCH", b"nilas/vouch2"),
          ("Enc rounds down", "Enc", lambda w, bw: (w << bw) // Q),
          ("Dec adds a whole step", "Dec", lambda x, bw: Q * (x + 1) >> bw),
          ("Challenge always takes kappa = 0", "TRIES", 1),
          ("Charge adds 24", "SLACK", 24),
          ("Dec rounds down", "Dec", lambda x, bw: Q * x >> bw),
          ("an open session holds back 2,300", "WORST", 2300),
          ("the test at each root takes 140", "ROOT", 140)]
if __name__ == "__main__":
    if len(sys.argv) < 2: sys.exit(__doc__)
    if "list head = 57" in open(sys.argv[1]).read(): globals().update(LARGER)
    good, planted = [], "--plant" in sys.argv
    for name, passed in run(sys.argv[1]):  # before plants this run is the control
        good.append(passed)
        if not (planted and passed): print("pass" if passed else "FAIL", name, flush=True)
    for what, name, value in PLANTS if planted and all(good) else []:
        old, globals()[name] = globals()[name], value
        good.append(next((n for n, passed in run(sys.argv[1]) if not passed), None))
        globals()[name] = old
        print(f"{what}:", f"fails at '{good[-1]}'" if good[-1] else "NO LINE FAILS", flush=True)
    sys.exit("some result is not as expected" if not all(good) else print("all as expected"))
