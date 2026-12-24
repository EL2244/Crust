#!/usr/bin/env python3
"""Helped Whiteout in Python: a reference written from the text of the specification alone.
It takes the arithmetic of ML-DSA-65 and the shared functions from the reference of Nilas beside it. It is not
constant-time. It needs numba, and the package cryptography as a second verifier.
  python3 whiteout_helped.py                          sign in four groups, compare the stored vectors and run the controls
  python3 whiteout_helped.py write                    write the vectors anew, then do the same
  python3 whiteout_helped.py T N f m row COUNT NAME   run COUNT sessions under the key of NAME and count the passes
"""
import bisect, collections, copy, functools, hashlib, io, itertools, math, os, struct, sys
from fractions import Fraction
import numba, numpy as np, nilas as R
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from nilas import Obj, Q, H, X, pack, unpack, mul, matvec, centre, need, Abort, Enc, Dec, Charge

# ---------- G on a compiled Keccak, draws and the bounded readers ----------
PREFIX, ENTRY, BALL, CANDIDATES, PEAK = b"helped-whiteout/", 1008, 256, 1312, 640
DST, SRC, ROT = (np.array(v, t) for v, t in zip(zip(*R.MOVES), (np.int64, np.int64, np.uint64)))
RC, NEXT, NONE, ONE, TOP = np.array(R.RC, np.uint64), np.array(R.NEXT), np.zeros((0, 17), np.uint64), np.uint64(1), np.uint64(64)
@numba.njit
def sponge(a, blocks, out):  # absorbs the rows of blocks, then fills the rows of out
    b, c = np.empty(25, np.uint64), np.empty(5, np.uint64)
    for n in range(len(blocks) + len(out)):
        if n < len(blocks): a[:17] ^= blocks[n]
        else: out[n - len(blocks)] = a[:17]
        for rc in RC:
            for x in range(5): c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]
            for i in range(25): a[i] ^= c[(i + 4) % 5] ^ (c[(i + 1) % 5] << ONE | c[(i + 1) % 5] >> TOP - ONE)
            b[0] = a[0]
            for t in range(24): b[DST[t]] = a[SRC[t]] << ROT[t] | a[SRC[t]] >> TOP - ROT[t]
            for i in range(25): a[i] = b[i] ^ (~b[NEXT[i]] & b[NEXT[NEXT[i]]])
            a[0] ^= rc
class G:  # the output stream of cSHAKE256; read(n) returns the next n bytes
    def __init__(self, label, x):
        head = bytes([1, 136, 1, 0, 1, 8 * len(PREFIX + label.encode())]) + PREFIX + label.encode()
        data = bytearray(head.ljust(136, b"\0") + x + b"\4" + bytes(-(len(x) + 1) % 136))
        data[-1] |= 0x80
        self.a, self.left = np.zeros(25, np.uint64), b""
        sponge(self.a, np.frombuffer(data, np.uint64).reshape(-1, 17), NONE)
    def read(self, n):
        sponge(self.a, NONE, out := np.empty((max(0, -((len(self.left) - n) // 136)), 17), np.uint64))
        data = self.left + out.tobytes()
        self.left = data[n:]; return data[:n]
HIGH = np.array([t >> 63 for t in R.THR], np.uint64)
def Draw(st, u, n):  # Nilas's Draw; the high eight bytes decide the size unless they tie with a threshold
    x = np.frombuffer(raw := st.read(4096 * len(u) * n), np.uint64).reshape(-1, 2)
    size = 143 - np.searchsorted(HIGH, x[:, 1], "right")
    for k in np.flatnonzero(np.isin(x[:, 1], HIGH)):
        size[k] = 143 - bisect.bisect_right(R.THR, int.from_bytes(raw[16 * k:16 * k + 16], "little") >> 1)
    return (np.where(x[:, 0] & ONE, -size, size).reshape(n, len(u), 256) * np.array(u)[:, None]).sum(1)
def below(raw, bits, modulus, n):  # the first n values that pass, at three bytes per candidate
    v = np.frombuffer(raw, np.uint8).reshape(-1, 3).astype(np.int64) @ [1, 256, 65536] & (1 << bits) - 1
    need(len(v := v[v < modulus]) >= n, "too few candidates pass"); return v[:n].reshape(-1, 256)
def Rp(st, g): return below(st.read(3 * CANDIDATES), g.bp, g.p, 1280)  # each vector reads all its candidates
@functools.cache
def ExpandA(rho):  # as coefficients
    entry = lambda r, s: R.intt(below(hashlib.shake_128(rho + b(s, r)).digest(ENTRY), 23, Q, 256)[0])
    return np.array([[entry(r, s) for s in range(5)] for r in range(6)])
def SampleInBall(ctilde):  # the bound counts the eight bytes of signs
    signs, st, c = number(H(ctilde, 8)), iter(H(ctilde, BALL)[8:]), np.zeros(256, np.int64)
    for i in range(207, 256):
        need((j := next((v for v in st if v <= i), None)) is not None, "SampleInBall passes its bound")
        c[i], c[j] = c[j], 1 - 2 * (signs >> i - 207 & 1)
    return c
def Assemble(pk, ctilde, z, w1):
    need(R.size(z := centre(z, Q)) < R.GAMMA1 - R.BETA, "z is too long")
    v = matvec(ExpandA(pk[:32]), z) - mul(SampleInBall(ctilde), unpack(pk[32:], 10) << 13)
    h = (R.HighBits(v) != w1).astype(np.int64)
    need((R.UseHint(h, v) == w1).all(), "a hint does not mend its value")
    need(h.sum() <= R.OMEGA, "too many hints"); return R.sigEncode(ctilde, z, h)

# ---------- Sections 1 and 2: encodings and parameters ----------
def b(*v): return bytes(v)
def number(x): return int.from_bytes(x, "little")
def cut(x, n): return [x[o:o + n] for o in range(0, len(x), n)]
def split(x, *lengths):  # the fields and then the rest
    need(len(x) >= sum(lengths), "bad length")
    return [x[o - n:o] for o, n in zip(itertools.accumulate(lengths), lengths)] + [x[sum(lengths):]]
def read(x, *lengths): need(len(x) == sum(lengths), "bad length"); return split(x, *lengths)[:-1]
def enc(S): return sum(1 << j - 1 for j in S).to_bytes(16, "little")
def members(x, g): need(number(x) >> g.N == 0, "a party above N"); return b(*[j for j in g.all if number(x) >> j - 1 & 1])
def without(S, T): return b(*[j for j in S if j not in T])
def values(x, bits, modulus): v = unpack(x, bits); need(v.max() < modulus, "a value out of range"); return v
def ledger(U, O): return struct.pack("<128QI", *[min(u, 2 ** 64 - 1) for u in U], len(O)) + b"".join(sorted(O))
def parse(raw, g):  # returns the sums, as integers that do not wrap, and the triples
    sums, count, rest = split(raw, 1024, 4)
    need(len(rest) == 81 * number(count), "bad length")
    need(all(x < y for x, y in itertools.pairwise(cut(rest, 81))), "the triples do not rise")
    for t in cut(rest, 81): members(t[64:80], g), need(1 <= t[80] <= g.Kmax, "a triple has a bad size")
    return np.array(struct.unpack("<128Q", sums), object), cut(rest, 81)
def lagrange(i, S, p): return math.prod(j * pow(j - i, -1, p) for j in S if j != i) % p
def tag(label, x, sender, receiver, key): return G(label, x + b(sender, receiver) + key).read(32)
def hand(g, rid, k, helper, signer, key): return Rp(G("hand", rid + b(k, helper, signer) + key), g)
def com(g, rid, k, i, op): st = G("com", rid + b(k, i) + op); return st.read(64), unpack(st.read(192 * g.bw), g.bw)

ROWS = {1: (2, 50, 28000, 18000, (1, 5), (1, 5), "8.9", "6", 2 ** 18 - 5, 18),
        2: (51, 100, 56000, 18000, (1, 5), (1, 5), "8.9", "6", 2 ** 19 - 1, 19),
        3: (2, 128, 117000, 18000, (1, 5), (1,), "8.48", "1.299", 2 ** 20 - 3, 20)}
def sq(u): return sum(v * v for v in u)
def var(u): return Fraction(4096 * sq(u), 25)
def weights(n):
    first = (1, 7, 49) if n <= 122167 else (1, 7, 49, 346) if n <= 6105083 else (1, 7, 49, 346, 2446)
    return first + (math.isqrt(n - sq(first)),)
def rules(row, m):
    _, _, W1, W2, us1, us2, a1, a2, p, bp = ROWS[row]
    d = max(d for d in range(13) if 100 * m * (4 ** d // 12) <= 2 * W2 ** 2)
    uy1 = weights((25 * W1 ** 2 - 4096 * 49 * sq(us1)) // (4096 * m))
    uy2 = weights((12 * (25 * W2 ** 2 - 4096 * 49 * sq(us2)) - 25 * m * 4 ** d) // (12 * 4096 * m))
    B = min(math.ceil((var(uy) - 4) * (1 / Fraction(a) ** 2 - 1 / var(us))) - 1 for uy, a, us in ((uy1, a1, us1), (uy2, a2, us2)))
    return Obj(us1=us1, us2=us2, uy1=uy1, uy2=uy2, bw=23 - d, p=p, bp=bp, B=B)
def group(head):
    T, N, f, m, row, Kmax = head
    need(2 <= T <= m <= N <= 128 and f < T and 2 * m > N + f and 1 <= Kmax <= 102, "the group is not valid")
    need(row in ROWS and ROWS[row][0] <= m <= ROWS[row][1], "the row does not serve m")
    r = rules(row, m)
    return Obj(T=T, N=N, f=f, m=m, row=row, Kmax=Kmax, E=PEAK << 32, L=(m - f) * r.B << 32, all=b(*range(1, N + 1)), **vars(r))

# ---------- Section 3: keys, disks and processes. fresh() returns 64 fresh bytes. ----------
def public(record):  # what follows from the record, for parties and the coordinator
    head, rho, t = read(record, 6, 32, 4416)
    pk = rho + pack(R.Power2Round(values(t, 23, Q))[0], 10)
    return dict(g=group(head), rho=rho, A=ExpandA(rho), kid=G("key", record).read(64), pk=pk, tr=H(pk, 64))
def check(stored): return G("check", stored).read(32)
def sealed(stored): return stored + check(stored)
def first(kid): empty = ledger([0] * 128, []); return G("link", kid + empty).read(64) + empty  # the first state
def Dealer(head, fresh):  # returns the record and the first disk of each party
    g, st = group(head), G("dealer", fresh() + head)
    A, key = ExpandA(rho := st.read(32)), {(i, j): st.read(32) for j in g.all for i in g.all[:j]}
    s1, s2 = Draw(st, g.us1, 5), Draw(st, g.us2, 6)
    a = [s1] + [Rp(st, g) for _ in range(g.T - 1)]
    record = head + rho + pack((matvec(A, s1) + s2) % Q, 23)
    share = lambda i: functools.reduce(lambda v, coefficient: (v * i + coefficient) % g.p, a[::-1])
    fixed = lambda i: record + b(i) + pack(share(i), g.bp) + b"".join(key[min(i, j), max(i, j)] for j in g.all)
    return record, {i: sealed(fixed(i) + first(G("key", record).read(64))) for i in g.all}
class Disk:
    def __init__(self, data): self.data = data
    def swap(self, at, old, new):  # the atomic step; old and new are states with their checks
        if self.data[at:] != old: return False
        self.data = self.data[:at] + new; return True
def Start(disk, fresh):
    data = disk.data
    need(len(data) >= 38 and check(data[:-32]) == data[-32:], "the check fails")
    g = group(data[:6])
    record, (i,), share, keys, link, rest = split(data[:-32], 4454, 1, 160 * g.bp, 32 * g.N, 64)
    need(1 <= i <= g.N, "a value out of range"), parse(rest, g)
    return Obj(**public(record), i=i, share=values(share, g.bp, g.p), K=dict(zip(g.all, cut(keys, 32))), disk=disk, fresh=fresh,
               fixed=record + b(i) + share + keys, link=link, ledger=rest, count=0, nonce=None, held={})
def First(disk, fresh):
    p = Start(disk, fresh)
    need(bytes(32) not in p.K.values(), "a pair key of zeros"), need(p.link + p.ledger == first(p.kid), "not the first state"); return p
def Write(p, new):
    link, at = G("link", p.link + new).read(64), len(p.fixed)
    try: done = p.disk.swap(at, sealed(p.fixed + p.link + p.ledger)[at:], sealed(p.fixed + link + new)[at:])
    except OSError: done = False
    if not done: vars(p).clear(); raise Abort("the process ends")
    p.link, p.ledger = link, new
def step(f): return functools.wraps(f)(lambda p, *args: (need(vars(p), "the process has ended"), f(p, *args))[1])

# ---------- Section 4: a batch. Arguments after the request come from the application. ----------
@step
def Hello(p):
    p.nonce = G("hello", p.fresh() + p.kid + b(p.i) + p.link + struct.pack("<Q", p.count) + p.K[p.i]).read(64)
    p.count += 1; return p.kid + b(p.i) + p.nonce + p.ledger
@step
def Deal(p, request, S0, K0, keep):
    g, i, (kid, M, S, (K,), rest) = p.g, p.i, split(request, 64, 16, 16, 1)
    M, S = members(M, g), members(S, g)
    n, new = split(rest, 64 * len(M))
    (U, O), (U1, O1) = parse(p.ledger, g), parse(new, g)
    for ok, why in ((kid == p.kid, "another key"), (len(M) == g.m, "not m makers"), (len(S) >= g.T, "under T signers"),
                    (set(S) <= set(M), "a signer is no maker"), (i in M, "the party is no maker"), (1 <= K <= g.Kmax, "a bad size"),
                    ((S, K) == (S0, K0), "the application wants another batch"), (p.nonce, "no nonce"),
                    (cut(n, 64)[M.find(i):][:1] == [p.nonce], "another nonce"), ((U1 >= U).all(), "a sum is lower"),
                    (set(O1) >= set(O), "a triple is missing")): need(ok, why)
    p.nonce, rid = None, G("request", request).read(64)
    if (U1 + g.E * (K + sum(t[80] for t in O1)) > g.L).any():
        if keep: Write(p, new)
        raise Abort("over the limit")
    Write(p, ledger(U1, O1 + [rid + enc(S) + b(K)]))
    reply, tokens = b"", {}
    for k in range(K):
        st = G("token", p.fresh() + rid + b(k, i) + p.K[i]) if i in S else G("piece", rid + b(k, i) + p.K[i])
        op = st.read(48 if i in S else 0)
        y1, y2 = Draw(st, g.uy1, 5), Draw(st, g.uy2, 6)
        v = Enc((matvec(p.A, y1) + y2) % Q, g.bw)
        if i in S:
            cm, pad = com(g, rid, k, i, op)
            reply += cm + pack((v + pad) % (1 << g.bw), g.bw)
            tokens[k] = Obj(y1=y1, op=op, cm=cm, rq=None)
        else: reply += pack(v, g.bw) + pack((y1 - sum(hand(g, rid, k, i, l, p.K[l]) for l in S)) % g.p, g.bp)
    p.held[rid] = Obj(M=M, S=S, K=K, ready=0, tokens=tokens, report=np.zeros(128, object))
    return reply + b"".join(tag("dealt", rid, i, j, p.K[j]) for j in without(M, b(i)))
def dealt(p, rid, tags, senders):
    need(read(tags, *[32] * len(senders)) == [tag("dealt", rid, j, p.i, p.K[j]) for j in senders], "a tag is false")
def batch(p, rid, signer=True):
    need(rid in p.held, "no such batch"), need(p.i in p.held[rid].S or not signer, "the party is no signer"); return p.held[rid]
@step
def Admit(p, request):
    rid, tags = split(request, 64)
    dealt(p, rid, tags, without((h := batch(p, rid)).M, h.S)); h.ready = 1
@step
def Confirm(p, request):  # returns what the operator is told
    rid, tags = split(request, 64)
    dealt(p, rid, tags, without((h := batch(p, rid, False)).M, b(p.i))); h.ready = 1; return rid

# ---------- Section 5: signing ----------
@step
def Reveal(p, request, ctx0, msg0):
    rid, (k,), rest = split(request, 64, 1)
    F, total, (n,), rest = split(rest, 64 * len((h := batch(p, rid, False)).S), 192 * p.g.bw, 1)
    (ctx, msg), t = split(rest, n), h.tokens.get(k)
    need(h.ready, "the batch is not admitted"), need(t, "no such token"), need(not t.rq, "the token is bound")
    need(cut(F, 64)[h.S.index(p.i)] == t.cm, "another digest"), need((ctx, msg) == (ctx0, msg0), "not approved")
    t.rq = rid + b(k) + R.mu_of(p.tr, ctx, msg) + F + total; return t.op
def challenge(p, S, rq, ops):  # lines 2 to 4 of Answer, which the coordinator runs too
    rid, (k,), mu, F, total = split(rq, 64, 1, 64, 64 * len(S))
    got = [com(p.g, rid, k, j, op) for j, op in zip(S, cut(ops, 48))]
    need([cm for cm, _ in got] == cut(F, 64), "an opening is false")
    s, w1 = Steer(p.rho, Dec((unpack(total, p.g.bw) - sum(pad for _, pad in got)) % (1 << p.g.bw), p.g.bw))
    return s, w1, (ctilde := H(mu + pack(w1, 4), 48)), SampleInBall(ctilde)
@step
def Answer(p, request):
    g, i, (rid, (k,), ops) = p.g, p.i, split(request, 64, 1)
    need(len(ops) == 48 * len((h := batch(p, rid, False)).S), "bad length")
    need(k in h.tokens, "no such token"), need(h.tokens[k].rq, "the token is not bound")
    t = h.tokens.pop(k)
    try: _, _, ctilde, c = challenge(p, h.S, t.rq, ops)
    except Abort: h.report += g.E; raise
    need((e := Charge(c)).max() <= g.E, "the peak test")
    h.report += e.astype(object)
    x = lambda l: Rp(G("mask", t.rq + ctilde + b(min(i, l), max(i, l)) + p.K[l]), g) * (1 if l > i else -1)
    lent = sum(hand(g, rid, k, j, i, p.K[j]) for j in without(h.M, h.S))
    return pack((t.y1 + mul(c, lagrange(i, h.S, g.p) * p.share % g.p) + lent + sum(map(x, without(h.S, b(i))))) % g.p, g.bp)
def phase(x): return (65536 * x + Q // 2) // Q % 65536
def place(v): return ((v + 8) % 65536 // 16 % 256).ravel().astype(np.uint8)
@functools.cache
def turns(rho):  # place(rot(P0, a)) for each a, and rot(P1, b) for each b
    P0, P1 = phase(ExpandA(rho)[:, 0]), phase(ExpandA(rho)[:, 1])
    return np.array([place(X(a, P0) % 65536) for a in range(512)]), [X(e, P1) % 65536 for e in range(16)]
@numba.njit
def scores(first, second):
    out = np.zeros(8192, np.int64)
    for s in range(8192):
        x, y, total = first[s // 512], second[s % 512], 0
        for r in range(1536): total += max(29 - abs(np.int32(np.int8(x[r] + y[r]))), 0) ** 2
        out[s] = total
    return out
def Steer(rho, w):
    (second, P1), A = turns(rho), ExpandA(rho)
    s = int(scores(np.array([place((phase(w) + r) % 65536) ^ 128 for r in P1]), second).argmin())
    return s, R.HighBits((w + X(s % 512, A[:, 0]) + X(s // 512, A[:, 1])) % Q)
def Combine(C, zs, deltas, s, w1, ctilde):
    z = centre(sum(values(*read(x, 160 * C.g.bp), C.g.bp, C.g.p) for x in zs + deltas), C.g.p)
    one = np.eye(1, 256, dtype=np.int64)[0]
    z[:2] += X(s % 512, one), X(s // 512, one)
    return Assemble(C.pk, ctilde, z % Q, w1)

# ---------- Section 6: closing a batch ----------
@step
def Close(p, request):
    h = batch(p, rid := read(request, 64)[0])
    rep = struct.pack("<128I", *-(-(h.report + p.g.E * sum(1 for t in h.tokens.values() if t.rq)) >> 16))
    del p.held[rid]
    return p.kid + b(p.i) + rep + b"".join(tag("report", rid + rep, p.i, j, p.K[j]) for j in p.g.all)
@step
def Settle(p, request, triple0):
    g, (triple, who, rest), (U, O) = p.g, split(request, 81, 16), parse(p.ledger, p.g)
    reports = read(rest, *[544] * len(who := members(who, g)))
    need(triple in O, "no such triple")
    rid, S, K = triple[:64], members(triple[64:80], g), triple[80]
    if not who: need(triple == triple0, "not approved"); add = g.E * K
    else:
        need(len(who) >= g.f + 1, "too few reports"), need(set(who) <= set(S), "a reporter is no signer")
        need(all(r[512:] == tag("report", rid + r[:512], l, p.i, p.K[l]) for l, r in zip(who, reports)), "a tag is false")
        add = np.minimum(np.array([struct.unpack("<128I", r[:512]) for r in reports], object).max(0) << 16, g.E * K)
    Write(p, ledger(U + add, [t for t in O if t != triple]))

# ---------- Section 7: an honest coordinator. C.sizes collects (message, bytes, bytes by section 10). ----------
def coins(name):  # seed n is SHAKE256 on the name and n in eight bytes
    count = itertools.count(); return lambda: H(name.encode() + struct.pack("<Q", next(count)), 64)
def World(head, name):
    record, messages = Dealer(head, fresh := coins(name))
    return Obj(**public(record), sizes=set()), {i: First(Disk(m), fresh) for i, m in messages.items()}
def ask(C, M, S, K, nonces, merged): return C.kid + enc(M) + enc(S) + b(K) + b"".join(nonces) + merged
def own(C, j, reply): head, rest = split(reply, 65); need(head == C.kid + b(j), "a misfiled reply"); return rest
def merge(C, M, hellos):
    seen = [parse(split(own(C, j, h), 64)[1], C.g) for j, h in zip(M, hellos)]
    return ledger(np.array([U for U, _ in seen]).max(0), set().union(*[O for _, O in seen]))
def Batch(C, P, M, S, K, admit=True):
    g, J, hellos = C.g, without(M, S), [Hello(P[j]) for j in M]
    request = ask(C, M, S, K, [h[65:129] for h in hellos], merged := merge(C, M, hellos))
    reply, rid = {j: Deal(P[j], request, S, K, 0) for j in M}, G("request", request).read(64)
    part = {j: (64, 192 * g.bw) if j in S else (192 * g.bw, 160 * g.bp) for j in M}
    got = {j: read(reply[j], *part[j] * K, *[32] * (g.m - 1)) for j in M}
    tags = {(j, i): t for j in M for i, t in zip(without(M, b(j)), got[j][2 * K:])}
    for i in S if admit else []: Admit(P[i], rid + b"".join(tags[j, i] for j in J))
    C.sizes |= {("Hello reply", len(h), 129 + 1028 + 81 * number(h[1153:1157])) for h in hellos}
    C.sizes |= {("Deal request", len(request), 97 + 64 * g.m + 1028 + 81 * number(merged[1024:1028]))}
    C.sizes |= {(f"Deal reply per place, less tags, of a {'signer' if j in S else 'helper'}", (len(reply[j]) - 32 * (g.m - 1)) / K,
                 64 + 192 * g.bw if j in S else 192 * g.bw + 160 * g.bp) for j in M}
    total = lambda k: pack(sum(unpack(got[j][2 * k + (j in S)], g.bw) for j in M) % (1 << g.bw), g.bw)
    return Obj(kid=C.kid, rid=rid, M=M, S=S, J=J, K=K, triple=rid + enc(S) + b(K), hellos=hellos, request=request, reply=reply, tags=tags, charge=0,
               F=[b"".join(got[i][2 * k] for i in S) for k in range(K)], total=[total(k) for k in range(K)],
               delta=[[got[j][2 * k + 1] for j in J] for k in range(K)])
def reveal(B, k, ctx, msg): return B.rid + b(k) + B.F[k] + B.total[k] + b(len(ctx)) + ctx + msg
def bound(C, B, k, ctx, msg): return B.rid + b(k) + R.mu_of(C.tr, ctx, msg) + B.F[k] + B.total[k]
def attempt(f, *args):
    try: return f(*args), None
    except Abort as why: return None, str(why)
def Session(C, P, B, k, ctx, msg):  # returns the signature or the cause of the failure, and what passed on the way
    need(B.kid == C.kid, "a batch of another key")
    first = lambda whys: next((why for why in whys if why), None)
    ops, whys = zip(*[attempt(Reveal, P[i], reveal(B, k, ctx, msg), ctx, msg) for i in B.S])
    if any(whys): return Obj(sig=None, why=first(whys), lost=True)
    found, why = attempt(lambda: challenge(C, B.S, bound(C, B, k, ctx, msg), b"".join(read(op, 48)[0] for op in ops)))
    if why: return Obj(sig=None, why=why, lost=False)
    s, w1, ctilde, c = found
    zs, whys = zip(*[attempt(Answer, P[i], B.rid + b(k) + b"".join(ops)) for i in B.S])
    gone = [why for why in whys if why != "the peak test"]
    if any(whys): return Obj(sig=None, why=first(gone) or first(whys), lost=any(gone))
    B.charge += Charge(c).astype(object)
    C.sizes |= {("Reveal reply", len(op), 48) for op in ops} | {("Answer reply", len(z), 160 * C.g.bp) for z in zs}
    sig, why = attempt(Combine, C, list(zs), B.delta[k], s, w1, ctilde)
    return Obj(sig=sig, why=why, lost=False, ops=ops, s=s, w1=w1, ctilde=ctilde, zs=zs)
def settle(B, reports, who, i):  # the request to holder i
    return B.triple + enc(who) + b"".join(reports[l][65:577] + cut(reports[l][577:], 32)[i - 1] for l in who)
def Finish(C, P, B):  # returns the replies of this key, place and length, and the holders that do not settle
    got = {l: attempt(lambda l: C.kid + b(l) + read(own(C, l, Close(P[l], B.rid)), 512 + 32 * C.g.N)[0], l)[0] for l in B.S}
    reports = {l: x for l, x in got.items() if x}
    return reports, [i for i in C.g.all if attempt(Settle, P[i], settle(B, reports, b(*reports)[:C.g.f + 1], i), b"")[1]]
def stock(pk, msg, sig, ctx):
    try: MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg, ctx); return True
    except InvalidSignature: return False
def sign_all(C, P, B, tally):  # one session on each place until a signer is lost; a message that fails takes the next place
    for k in range(B.K):
        out = Session(C, P, B, k, b"context", msg := b"message %d" % tally["pass"])
        if out.sig and [stock(C.pk, x, out.sig, b"context") for x in (msg, msg + b"!")] != [True, False]: out.why = "NOT VERIFIED"
        tally[out.why or "pass"] += 1
        if out.lost: break
def show(p):
    U, O = parse(p.ledger, p.g); return f"{min(U) / 2 ** 32:.2f}..{max(U) / 2 ** 32:.2f} +{len(O)}"

# ---------- Runs. Each yields (line, passed). ----------
TABLE1 = {3: (11, (5, 1213, 5, 726, 2929806), (6, 4663, 5, 726, 62379012)),
    5: (12, (5, 913, 5, 520, 1771517), (6, 3256, 5, 520, 37421646)),
    13: (12, (5, 495, 5, 166, 675647), (6, 567, 5, 166, 14387789)), 19: (13, (5, 360, 4, 317, 464532), (5, 2067, 4, 317, 9843718)),
    25: (13, (5, 263, 4, 275, 352329), (5, 1794, 4, 275, 7482714)), 50: (13, (4, 305, 4, 191, 175686), (5, 1244, 4, 191, 3740016)),
    100: (14, (5, 263, 4, 131, 88501), (5, 844, 4, 131, 1869227))}
def basics():
    plain = lambda label, x: R.cshake(136, PREFIX + label.encode(), x)
    yield "G agrees with the plain Keccak", all(G("key", bytes(n)).read(300) == plain("key", bytes(n)).read(300) for n in (0, 134, 135, 136, 500))
    yield "Draw agrees with Nilas's", (Draw(G("piece", b""), (1, 7, 49), 2) == R.Draw(plain("piece", b""), (1, 7, 49), 2)).all()
    ties = b"".join((2 * t + e).to_bytes(16, "little") for t in R.THR for e in (-2, -1, 0, 1)).ljust(12288, b"\0")
    yield "Draw agrees at each threshold", (Draw(io.BytesIO(ties), (1,), 3) == R.Draw(io.BytesIO(ties), (1,), 3)).all()
    x, y = np.split(np.frombuffer(hashlib.shake_128(b"scores").digest(528 * 1536), np.uint8).astype(np.int64).reshape(528, 1536), [16])
    want = [int((np.maximum(29 - np.abs((x[s // 512] + y[s % 512] + 128) % 256 - 128), 0) ** 2).sum()) for s in range(0, 8192, 97)]
    yield "the compiled scores agree with the formula", want == list(scores(x.astype(np.uint8), y.astype(np.uint8))[::97])
    for m, (bw, *want) in TABLE1.items():
        got = [(len(r.uy1), r.uy1[-1], len(r.uy2), r.uy2[-1], r.B) for r in (rules(1 + (m > 50), m), rules(3, m))]
        yield f"Table 1 at m = {m}", got == want and rules(3, m).bw == bw
def signing(head, plan):  # plan lists (M, S, K); a batch is closed after the next one is dealt, so ledgers merge open triples
    (C, P), tally, last, spent, each = World(head, "sign"), collections.Counter(), None, 0, []
    for M, S, K in plan + [(None, None, None)]:
        B = M and Batch(C, P, b(*M), b(*S), K)
        if last: Finish(C, P, last); spent += last.charge
        if B: before = tally["pass"]; sign_all(C, P, B, tally); each.append(2 * (tally["pass"] - before) > K)
        last = B
    g, U = C.g, np.array([parse(p.ledger, C.g)[0] for p in P.values()]).max(0)
    yield f"{g.T} of {g.N}, f = {g.f}, m = {g.m}, row {g.row}: bw {g.bw}, bp {g.bp}, limit {g.L >> 32}; sessions {dict(tally)}, " \
          f"rate {tally['pass'] / tally.total():.3f}", all(each) and not tally["NOT VERIFIED"]
    yield "  lengths: " + ", ".join(f"{name} {got:g}" for name, got, _ in sorted(C.sizes)), all(got == want for _, got, want in C.sizes)
    kinds = "; ".join(f"{x} at {n}" for x, n in collections.Counter(map(show, P.values())).items())
    yield "  ledgers after Settle (least..largest sum +open triples, at so many holders): " + kinds, \
          all(0 <= d < len(plan) << 16 for d in U - spent) and not any(parse(p.ledger, g)[1] for p in P.values())
def vectors():
    C, P = World(head := b(3, 5, 2, 4, 1, 4), "vectors")
    six = lambda u: (*u, 0, 0)[:6]
    yield "rules digest", b"".join(struct.pack("<14I", (r := rules(row, m)).bw, *six(r.uy1), *six(r.uy2), r.B)
                                   for row in ROWS for m in range(ROWS[row][0], ROWS[row][1] + 1))
    yield "rows digest", b"".join(struct.pack("<14I", (r := rules(row, ROWS[row][0])).p, r.bp, *(*r.us1, 0, 0, 0, 0, 0)[:6], *(*r.us2, 0, 0, 0, 0, 0)[:6]) for row in ROWS)
    yield from [("head", head), ("reserve and limit", struct.pack("<QQ", C.g.E, C.g.L)), ("seed 0", coins("vectors")()), ("public key digest", C.pk), ("kid", C.kid), ("first link", P[1].link)]
    yield "shift for 5455 times the place", struct.pack("<H", Steer(C.rho, 5455 * np.arange(1536).reshape(6, 256))[0])
    yield "shifts digest", b"".join(struct.pack("<H", Steer(C.rho, unpack(H(b"shift" + b(n), 4608), 24) % Q)[0]) for n in range(64))
    yield from [(f"disk {i} digest", P[i].disk.data) for i in P]
    B = Batch(C, P, b(1, 2, 4, 5), b(1, 2, 4), 2)
    yield from [("nonce 1", B.request[97:161]), ("Hello reply 1 digest", B.hellos[0]), ("request digest", B.request), ("rid", B.rid), ("link 1 after Deal", P[1].link)]
    yield from [("reply of helper 5 digest", B.reply[5]), ("reply of signer 1 digest", B.reply[1]), ("cm of signer 1 at place 0", B.F[0][:64])]
    yield from [("tag from 5 to 1", B.tags[5, 1]), ("reveal request digest", reveal(B, 0, b"ctx", b"message"))]
    out = Session(C, P, B, 0, b"ctx", b"message")
    yield from [("mu", R.mu_of(C.tr, b"ctx", b"message")), ("openings digest", b"".join(out.ops)), ("shift", struct.pack("<H", out.s))]
    yield from [("ctilde", out.ctilde), ("response 1 digest", out.zs[0]), ("signature digest", out.sig)]
    need(stock(C.pk, b"message", out.sig, b"ctx"), "the signature does not verify")
    Reveal(P[4], reveal(B, 1, b"", b""), b"", b"")
    reports, _ = Finish(C, P, B)
    yield from [("report 1 digest", reports[1][65:577]), ("report 4 digest", reports[4][65:577]), ("Close reply 1 digest", reports[1])]
    yield from [("settle request 5 digest", settle(B, reports, B.S, 5)), ("ledger 5 after Settle digest", P[5].ledger)]
    yield "link 5 after Settle", P[5].link
NOTE = """# Helped Whiteout. One run at 3 of 5 with f = 2, m = 4, row 1 and Kmax = 4. Seed n is the first 64 bytes of SHAKE256 on
# the word vectors and then n in eight bytes. The dealer takes seed 0, the Hellos of parties 1, 2, 4 and 5 take seeds
# 1 to 4, and the Deals of signers 1, 2 and 4 take two seeds each, in this order. The batch has K = 2 and the helper 5.
# Place 0 signs the word message under the context ctx. Party 4 alone reveals place 1, on the empty context and message.
# All signers close, and each maker settles on the three reports. In the dealer's stream each vector modulo p reads
# 3,936 bytes. A name that ends in digest holds the first 32 bytes of SHAKE256 on the value. The rules are listed for
# each row and each m that it serves, in rising order: bw, u_y1 and u_y2 filled with zeros to six weights, and B, at four
# bytes each. A shift has two bytes, and the first is that of the vector whose values are 5,455 times their place.
# The reserve and the limit have eight bytes each. The rows list p, bp, u_s1 and u_s2 in the same way. The 64 further
# shifts are those of vectors whose values are three bytes each, modulo q, of SHAKE256 on the word shift and n in one byte.
"""
def rate(T, N, f, m, row, count, name):  # the first m parties make batches of 50 for the first T
    (C, P), tally, spent = World(b(T, N, f, m, row, 50), name), collections.Counter(), 0
    for done in range(0, count, 50):
        sign_all(C, P, B := Batch(C, P, C.g.all[:m], C.g.all[:T], min(50, count - done)), tally)
        Finish(C, P, B)
    print(f"{T} of {N}, m = {m}, row {row}, key {name}: {dict(tally)}, rate {tally['pass'] / count:.4f}, ledger {show(P[1])}")

# ---------- Controls. A step that is given a party runs on a copy of its process and disk, and the line names the parts in view that changed, up to process or batch. On an empty Obj only the cause counts. ----------
def view(p, disk):
    held = vars(p).get("held", {})
    each = lambda f: [f(h) for h in held.values()]
    return dict(disk=disk.data, process=bool(vars(p)), count=vars(p).get("count"), nonce=vars(p).get("nonce"), batch=set(held),
                ready=each(lambda h: h.ready), token=each(lambda h: {k: t.rq for k, t in h.tokens.items()}), report=each(lambda h: list(h.report)))
def control(name, why, changes, f, p, *args, then=None):  # why = None: the step passes
    p = copy.deepcopy(p); disk = vars(p).get("disk") or Disk(b""); before = view(p, disk)
    got, after = attempt(f, p, *args)[1], view(p, disk)
    seen = [k for k in before if before[k] != after[k]]
    seen = " ".join(seen[:seen.index(last) + 1] if (last := next((k for k in seen if k in ("process", "batch")), 0)) else seen)
    good = (got, seen) == (why, changes) and (not then or then(p))
    return f"{name}: {'refused, ' + got if got else 'passes'}; changes: {seen or 'nothing'}", good
def flip(x, at): return x[:at] + b(x[at] ^ 1) + x[at:][1:]
def planted(name, value, *args, **more):  # a bound that no input reaches is lowered for one control
    old, globals()[name] = globals()[name], value
    try: return control(*args, **more)
    finally: globals()[name] = old
def controls():
    for what, *head in (("T = 1", 1, 3, 0, 3, 1, 1), ("T > m", 4, 5, 0, 3, 1, 1), ("m > N", 2, 3, 1, 4, 1, 1), ("N = 129", 2, 129, 1, 128, 3, 1),
            ("f = T", 2, 3, 2, 3, 1, 1), ("2m = N + f", 2, 5, 1, 3, 1, 1), ("Kmax = 0", 2, 3, 1, 3, 1, 0), ("Kmax = 103", 2, 3, 1, 3, 1, 103),
            ("row 1 at m = 51", 2, 51, 1, 51, 1, 1), ("row 2 at m = 50", 2, 50, 1, 50, 2, 1), ("row 4", 2, 3, 1, 3, 4, 1)):
        yield f"Dealer, {what}: refused, {(why := attempt(Dealer, b(*head), coins(''))[1])}", why == ("the row does not serve m" if what.startswith("row") else "the group is not valid")
    C, P = World(b(3, 5, 2, 4, 1, 4), "control")
    g, E, M, S, one, at = C.g, C.g.E, b(1, 2, 4, 5), b(1, 2, 4), P[1], len(P[1].fixed)
    put = lambda x, o, v: x[:o] + v + x[o + len(v):]
    for what, data in (("a changed bit", flip(one.disk.data, 4500)), ("a torn write", one.disk.data[:-40])):
        yield control("Start, " + what, "the check fails", "", lambda _: Start(Obj(data=data), None), Obj())
    for what, why, o, v in (("f = T", "the group is not valid", 2, b(3)), ("t of q or more", "a value out of range", 38, b(255) * 3),
            ("party 0", "a value out of range", 4454, b(0)), ("party N + 1", "a value out of range", 4454, b(6)),
            ("a share of p or more", "a value out of range", 4455, b(255) * 3), ("a false count", "bad length", at + 1088, b(1))):
        yield control(f"Start, {what} under a true check", why, "", lambda _: Start(Disk(sealed(put(one.disk.data[:-32], o, v))), None), Obj())
    def begin(what, why, data, later=None):  # First refuses for the cause why, and Start for the cause later
        yield from [control(f"{f.__name__}, {what}", x, "", lambda _: f(Disk(data), None), Obj()) for f, x in ((First, why), (Start, later))]
    dealt_to, body, worn = one.disk.data, one.disk.data[:-32], ledger([g.L - E] * 128, [])
    yield from begin("the dealer's message", None, dealt_to)
    for what, x in (("a sector of zeros", put(dealt_to, 7168, bytes(512))), ("no check", body), ("a changed check", flip(dealt_to, -1))):
        yield from begin(what, "the check fails", x, "the check fails")
    for what, x in (("a worn ledger", put(body, at + 64, worn)), ("a worn ledger with its link", body[:at] + G("link", C.kid + worn).read(64) + worn),
            ("a triple", body[:at + 64] + ledger([0] * 128, [bytes(64) + enc(S) + b(1)])), ("the first state of another key", body[:at] + first(bytes(64))),
            ("another Kmax", put(body, 5, b(3))), *[(f"a changed bit at byte {o} of the state", flip(body, at + o)) for o in (0, 63, 64, 1087)]):
        yield from begin(what + " under a true check", "not the first state", sealed(x))
    for j in g.all:
        yield from begin(f"zeros for pair key {j} under a true check", "a pair key of zeros", sealed(put(body, at - 32 * (6 - j), bytes(32))))
    yield from begin("31 zeros in a pair key under a true check", None, sealed(put(body, at - 32, bytes(31))))
    Finish(C, P, Batch(C, P, M, S, 1))
    yield from begin("a disk whose batch was closed unused", "not the first state", one.disk.data)
    yield "  its ledger is empty", one.ledger == first(C.kid)[64:]
    A = Batch(C, P, M, S, 1)  # a first batch is settled, and a second stays open, so that ledgers hold sums and a triple
    Session(C, P, A, 0, b"", b"first"), Finish(C, P, A)
    B = Batch(C, P, M, S, 4, admit=False)
    old, hellos = Hello(one)[65:129], [Hello(P[j]) for j in M]
    n, (U, O), zero = [h[65:129] for h in hellos], parse(merged := merge(C, M, hellos), g), np.zeros(128, object)
    good, room, other = ask(C, M, S, 2, n, merged), g.L - E * 6, lambda k, S=S, rid=bytes(64): rid + enc(S) + b(k)
    def deal(what, why, changes, request, S=S, K=2, keep=0, p=one, **more):
        return control("Deal, " + what, why, changes, Deal, p, request, S, K, keep, **more)
    yield control("Hello", None, "count nonce", Hello, one)
    foreign = Hello((far := World(b(3, 5, 2, 4, 1, 4), "another key"))[1][5])
    yield control("the coordinator, a batch under another key", "a batch of another key", "", lambda _: Session(far[0], P, B, 0, b"", b""), Obj())
    for what, why, x in (("of this key", None, hellos[3]), ("of another key", "a misfiled reply", foreign), ("with no nonce", "bad length", hellos[3][:65]),
            ("of 64 bytes", "bad length", foreign[:64]), ("of 65 bytes", "a misfiled reply", foreign[:65]), ("of another place", "a misfiled reply", hellos[2]),
            *[(f"with another byte {o}", "a misfiled reply", flip(hellos[3], o)) for o in (0, 63, 64)]):
        yield control("the coordinator, a Hello " + what, why, "", lambda _: merge(C, M, hellos[:3] + [x]), Obj())
    yield deal("an honest request", None, "disk nonce batch", good)
    yield deal("another kid", "another key", "", flip(good, 0))
    yield deal("three makers", "not m makers", "", ask(C, S, S, 2, n[:3], merged))
    yield deal("five makers", "not m makers", "", ask(C, g.all, S, 2, n + n[:1], merged))
    yield deal("a maker numbered N + 1", "a party above N", "", ask(C, S + b(6), S, 2, n, merged))
    yield deal("two signers", "under T signers", "", ask(C, M, S[:2], 2, n, merged), S[:2])
    yield deal("a signer outside M", "a signer is no maker", "", ask(C, M, b(1, 2, 3), 2, n, merged), b(1, 2, 3))
    yield deal("a party outside M", "the party is no maker", "", ask(C, M, S, 2, [Hello(P[3])[65:129]] * 4, merged), p=P[3])
    for K in (0, 5): yield deal(f"K = {K}", "a bad size", "", ask(C, M, S, K, n, merged), K=K)
    yield deal("other signers than approved", "the application wants another batch", "", good, b(1, 2, 5))
    yield deal("another K than approved", "the application wants another batch", "", good, K=1)
    yield deal("the nonce of an earlier Hello", "another nonce", "", ask(C, M, S, 2, [old] + n[1:], merged))
    yield deal("a restarted process", "no nonce", "", good, p=Start(one.disk, one.fresh))
    yield deal("a lower sum at one root", "a sum is lower", "", ask(C, M, S, 2, n, ledger(U - (np.arange(128) == 77), O)))
    yield deal("a missing triple", "a triple is missing", "", ask(C, M, S, 2, n, ledger(U, [])))
    yield deal("a false triple in place of the true one", "a triple is missing", "", ask(C, M, S, 2, n, ledger(U, [other(1, S, B.rid)])))
    for what, why, tail in (("triples that fall", "the triples do not rise", O[0] + other(1)), ("a false count", "bad length", O[0]),
            ("a triple twice", "the triples do not rise", O[0] * 2), ("a triple with K = 0", "a triple has a bad size", other(0) + O[0]),
            ("a triple with K = 5", "a triple has a bad size", other(5) + O[0]),
            ("a triple with party N + 1", "a party above N", other(1, b(1, 6)) + O[0])):
        yield deal(what, why, "", ask(C, M, S, 2, n, merged[:1024] + struct.pack("<I", 2) + tail))
    for what, x in (("short", good[:-1]), ("long", good + b(0)), ("empty", b"")): yield deal(what + " request", "bad length", "", x)
    yield deal("a ledger that just fits", None, "disk nonce batch", ask(C, M, S, 2, n, ledger(zero + room, O)))
    yield deal("one unit over at one root", "over the limit", "nonce", ask(C, M, S, 2, n, ledger(zero + room + (np.arange(128) == 5), O)))
    yield deal("a false triple too many", "over the limit", "nonce", ask(C, M, S, 2, n, ledger(zero + room, O + [other(1)])))
    request = ask(C, M, S, 2, n, full := ledger(zero + 2 ** 64 - 1, O))
    yield deal("over the limit with keep", "over the limit", "disk nonce", request, keep=1, then=lambda p: p.ledger == full)
    yield planted("CANDIDATES", 1279, "Deal, a planted bound on candidates", "too few candidates pass", "disk nonce", Deal, P[5], good, S, 2, 0)
    twin, used = Start(one.disk, one.fresh), copy.deepcopy(one)
    Deal(used, good, S, 2, 0)
    yield deal("the same request twice", "no nonce", "", good, p=used)
    twin_ask, backup = ask(C, M, S, 2, [Hello(twin)[65:129]] + n[1:], merged), one.disk.data
    twin.disk = used.disk  # the twin started on this disk before the write
    yield deal("a second process on one disk", "the process ends", "process", twin_ask, p=twin)
    attempt(Deal, twin, twin_ask, S, 2, 0)
    yield control("Hello, a process that has ended", "the process has ended", "", Hello, twin)
    used.disk.data = backup
    yield control("Settle, a process from before a restore", "the process ends", "process", Settle, used, B.triple + bytes(16), B.triple)
    (beside := copy.deepcopy(one)).disk = P[2].disk
    yield "two makers hold one link and one ledger", one.disk.data[at:-32] == P[2].disk.data[at:-32]
    yield deal("on the disk of another maker", "the process ends", "process", good, p=beside)
    class Unknown(Disk):
        def swap(self, *args): super().swap(*args); raise OSError
    (lost := copy.deepcopy(one)).disk.__class__ = Unknown
    yield deal("a write with no known outcome", "the process ends", "disk process", good, p=lost)
    worn = copy.deepcopy(one); worn.disk.data = flip(worn.disk.data, 4500); Deal(worn, good, S, 2, 0)
    yield control("Start, a share that changed on disk before a write", "the check fails", "", lambda _: Start(worn.disk, None), Obj())

    admit = lambda what, why, changes, request, p=one: control("Admit, " + what, why, changes, Admit, p, request)
    yield admit("the true tag", None, "ready", B.rid + B.tags[5, 1])
    for what, t in (("a false tag", flip(B.tags[5, 1], 31)), ("a reflected tag", B.tags[1, 5]), ("a tag for another signer", B.tags[5, 2]),
                    ("a tag of a signer", B.tags[2, 1]), ("a tag of another batch", A.tags[5, 1])): yield admit(what, "a tag is false", "", B.rid + t)
    yield admit("no tag", "bad length", "", B.rid)
    yield admit("a closed batch", "no such batch", "", A.rid + A.tags[5, 1])
    yield admit("at a helper", "the party is no signer", "", B.rid + B.tags[1, 5], P[5])
    yield admit("a restarted process", "no such batch", "", B.rid + B.tags[5, 1], Start(one.disk, one.fresh))
    tags = b"".join(B.tags[j, 5] for j in S)
    yield control("Confirm, all tags at a helper", None, "ready", Confirm, P[5], B.rid + tags)
    yield control("Confirm, a false tag", "a tag is false", "", Confirm, P[5], B.rid + flip(tags, 40))
    yield control("Confirm, the helpers' tags only", "bad length", "", Confirm, one, B.rid + B.tags[5, 1])
    yield control("Confirm, a restarted process", "no such batch", "", Confirm, Start(P[5].disk, None), B.rid + tags)
    request = reveal(B, 0, b"c", b"m")
    opens = lambda what, why, changes, x, ctx=b"c", msg=b"m", p=one: control("Reveal, " + what, why, changes, Reveal, p, x, ctx, msg)
    yield opens("before Admit", "the batch is not admitted", "", request)
    for i in S: Admit(P[i], B.rid + B.tags[5, i])
    Confirm(P[5], B.rid + tags)
    yield opens("an honest request", None, "token", request)
    yield opens("place K", "no such token", "", put(request, 64, b(4)))
    yield opens("at a helper", "no such token", "", request, p=P[5])
    yield opens("another digest at the own place", "another digest", "", flip(request, 65))
    yield opens("the digests of another place", "another digest", "", put(request, 64, b(1)))
    yield opens("another message", "not approved", "", request, msg=b"n")
    yield opens("another context", "not approved", "", request, ctx=b"d")
    yield opens("a moved border of context and message", "not approved", "", request, b"cm", b"")
    yield opens("a context past the end", "bad length", "", put(request, len(request) - 3, b(3)))
    yield opens("an unknown batch", "no such batch", "", flip(request, 0))
    yield control("Answer, before Reveal", "the token is not bound", "", Answer, one, B.rid + b(0) + bytes(144))
    ops = b"".join(Reveal(P[i], request, b"c", b"m") for i in S)
    yield opens("a second time", "the token is bound", "", request)
    yield opens("a second time on another message", "the token is bound", "", reveal(B, 0, b"c", b"n"), msg=b"n")
    charged = lambda v: lambda p: list(p.held[B.rid].report) == list(zero + v)
    answer = lambda what, why, changes, x, k=0, p=one, **more: control("Answer, " + what, why, changes, Answer, p, B.rid + b(k) + x, **more)
    yield answer("true openings", None, "token report", ops, then=charged(Charge(challenge(C, S, bound(C, B, 0, b"c", b"m"), ops)[3])))
    yield answer("a false opening (costs E)", "an opening is false", "token report", flip(ops, 50), then=charged(E))
    yield answer("all openings false (costs E once)", "an opening is false", "token report", bytes(144), then=charged(E))
    yield answer("openings in another order (costs E)", "an opening is false", "token report", ops[48:] + ops[:48], then=charged(E))
    yield answer("a short request", "bad length", "", ops[:-1])
    yield answer("at a helper", "no such token", "", ops, p=P[5])
    yield planted("BALL", 40, "Answer, a planted bound on SampleInBall (costs E)", "SampleInBall passes its bound", "token report",
                  Answer, one, B.rid + b(0) + ops, then=charged(E))
    zs = [Answer(P[i], B.rid + b(0) + ops) for i in S]
    yield answer("a second time", "no such token", "", ops)
    found = challenge(C, S, bound(C, B, 0, b"c", b"m"), ops)[:3]
    combine = lambda what, why, zs, deltas: control("Combine, " + what, why, "", lambda _: Combine(C, zs, deltas, *found), Obj())
    yield combine("all parts", None, zs, B.delta[0])
    yield combine("a value of p or more", "a value out of range", [put(zs[0], 0, b(255) * 3)] + zs[1:], B.delta[0])
    yield combine("no correction", "a hint does not mend its value", zs, [])
    yield combine("the correction of another place", "a hint does not mend its value", zs, B.delta[1])
    peek = lambda k: b"".join(P[i].held[B.rid].tokens[k].op for i in S)  # a test may read the openings early
    w1 = pack(challenge(C, S, bound(C, B, 1, b"", b""), ops := peek(1))[1], 4)
    msg = next(m for m in map(b"%d".__mod__, itertools.count()) if Charge(SampleInBall(H(R.mu_of(C.tr, b"", m) + w1, 48))).max() > E)
    for i in S: Reveal(P[i], reveal(B, 1, b"", msg), b"", msg)
    yield answer(f"a challenge over the peak, on message {msg.decode()} (costs nothing)", "the peak test", "token", ops, 1)
    for i in S: attempt(Answer, P[i], B.rid + b(1) + ops)
    rq, ops = bound(C, B, 2, b"", b""), peek(2)  # signer 1 binds a sum that is one step off and gives the same challenge
    for i in S: Reveal(P[i], flip(reveal(B, 2, b"", b""), 257) if i == 1 else reveal(B, 2, b"", b""), b"", b"")
    found = challenge(C, S, rq, ops)[:3]
    yield "a sum that is one step off keeps the challenge", challenge(C, S, flip(rq, 321), ops)[2] == found[2]
    yield combine("responses to two requests", "a hint does not mend its value", [Answer(P[i], B.rid + b(2) + ops) for i in S], B.delta[2])

    Reveal(P[4], reveal(B, 3, b"", b""), b"", b"")
    yield control("Close, at a helper", "the party is no signer", "", Close, P[5], B.rid)
    yield control("Close, a restarted process", "no such batch", "", Close, Start(one.disk, None), B.rid)
    yield control("Close, a long request", "bad length", "", Close, one, B.rid + b(0))
    yield control("Close, at a signer", None, "batch", Close, one, B.rid)
    true, reports = one.held[B.rid].report, {l: Close(P[l], B.rid) for l in S}
    rep = lambda l: np.array(struct.unpack("<128I", reports[l][65:577]), object) << 16
    yield "Close rounds up, and a bound token costs E", all(0 <= d < 2 ** 16 for d in rep(1) - true) and list(rep(4) - rep(2)) == list(zero + E)
    yield control("Close, a second time", "no such batch", "", Close, one, B.rid)
    yield control("Reveal, after Close", "no such batch", "", Reveal, one, reveal(B, 3, b"", b""), b"", b"")
    yield control("Answer, after Close", "no such batch", "", Answer, P[4], B.rid + b(3) + bytes(144))
    forge = lambda l, x: C.kid + b(l) + x + b"".join(tag("report", B.rid + x, l, j, P[l].K[j]) for j in g.all)  # what a corrupt party can make
    adds = lambda v: lambda p: p.ledger == ledger(U + v, [])
    five, good = P[5], settle(B, reports, S, 5)
    done = lambda what, why, changes, x, ok=b"", p=five, **more: control("Settle, " + what, why, changes, Settle, p, x, ok, **more)
    yield done("f + 1 reports add the largest", None, "disk", good, then=adds(rep(4)))
    yield done("at a signer, with its own report", None, "disk", settle(B, reports, S, 1), p=one, then=adds(rep(4)))
    zeros = reports | {l: forge(l, bytes(512)) for l in (2, 4)}
    yield done("f reports of zero beside a true one", None, "disk", settle(B, zeros, S, 5), then=adds(rep(1)))
    yield done("a report over the reserve adds E K", None, "disk", settle(B, reports | {2: forge(2, b(255) * 512)}, S, 5), then=adds(4 * E))
    yield done("f reports", "too few reports", "", settle(B, reports, S[:2], 5), B.triple)
    yield done("a reporter outside S", "a reporter is no signer", "", settle(B, reports | {5: forge(5, bytes(512))}, b(1, 2, 5), 5))
    yield done("a reporter numbered N + 1", "a party above N", "", put(good, 81, enc(b(1, 2, 6))))
    yield done("a false tag", "a tag is false", "", flip(good, -1))
    yield done("a changed report", "a tag is false", "", flip(good, 97))
    yield done("tags for another holder", "a tag is false", "", settle(B, reports, S, 1))
    yield done("a report under another reporter's place", "a tag is false", "", good[:97] + good[97:641] * 3)
    yield done("a short request", "bad length", "", good[:-1])
    yield done("a triple with another K", "no such triple", "", put(good, 80, b(1)))
    yield done("a triple with another S", "no such triple", "", put(good, 64, enc(M)))
    yield done("a holder that lacks the triple", "no such triple", "", settle(B, reports, S, 3), p=P[3])
    yield done("no report, not approved", "not approved", "", B.triple + bytes(16))
    yield done("no report, approved, adds E K", None, "disk", B.triple + bytes(16), B.triple, then=adds(4 * E))
    Write(both := copy.deepcopy(five), ledger(U, O + [false := other(1, M, B.rid), named := other(1)]))
    yield done("a false triple with the true name leaves the true one", None, "disk", false + good[81:], p=both,
               then=lambda p: p.ledger == ledger(U + np.minimum(rep(4), E), [named, B.triple]))
    yield done("reports on another name", "a tag is false", "", named + good[81:], p=both)
    Write(high := copy.deepcopy(five), ledger(zero + 2 ** 64 - 2, O))
    yield done("a sum stops at 2^64 - 1", None, "disk", good, p=high, then=lambda p: p.ledger == ledger(zero + 2 ** 64 - 1, []))
    for i in M[1:]: Settle(P[i], settle(B, reports, S, i), b"")
    yield done("a second time", "no such triple", "", good)
    yield deal("a request from before the party's Settle", "a sum is lower", "", ask(C, M, S, 2, n, merged), p=five)
    Finish(C, P, Batch(C, P, M, S, 1))  # party 1 has not settled
    for i in M: Settle(P[i], settle(B, reports, S, i), b"")
    yield "a triple that one maker still holds returns and is charged again", all(P[i].ledger == ledger(U + 2 * rep(4), []) for i in M)
    same = {i: Start(P[i].disk, lambda: bytes(64)) for i in M}  # a source that repeats its seed
    yield "two Hellos on one seed differ", Hello(same[1])[65:129] != Hello(same[1])[65:129]
    same[1], stale, before = Start(one.disk, same[1].fresh), Start(one.disk, same[1].fresh), same[1].ledger
    Finish(C, same | {3: P[3]}, D := Batch(C, same, M, S, 1))
    yield "a batch closed unused leaves the ledger as it was", same[1].ledger == before
    Hello(stale), Hello(again := Start(one.disk, same[1].fresh))
    yield deal("the old request at a process from before, on an equal ledger", "the process ends", "process", D.request, K=1, p=stale)
    yield deal("the old request after a restart on the same seed", "another nonce", "", D.request, K=1, p=again)
def wider():  # a group with f + 1 < T, two helpers and K < Kmax. Each test meets its edge, each end and each place.
    C, P = World(b(3, 6, 1, 5, 1, 4), "wider")
    g, E, M, S, J, one, at = C.g, C.g.E, b(1, 2, 3, 5, 6), b(1, 3, 6), b(2, 5), P[1], len(P[1].fixed)
    put, unit = lambda x, o, v: x[:o] + v + x[o + len(v):], lambda r: np.eye(128, dtype=np.int64)[r].astype(object)
    swap = lambda x, o, n: x[:o] + x[o + n:o + 2 * n] + x[o:o + n] + x[o + 2 * n:]  # two neighbours of n bytes change places
    last = lambda x, bits, v: pack(np.append(unpack(x, bits).ravel()[:-1], v), bits)
    yield "the reserve is 640 and the limit (m - f) B of Table 1", (E, g.L) == (640 << 32, 4 * TABLE1[5][1][4] << 32)
    start = lambda what, why, disk: control("Start, " + what, why, "", lambda _: Start(disk, None), Obj())
    for o in (-32, -1): yield start(f"a changed bit at byte {o}", "the check fails", Obj(data=flip(one.disk.data, o)))
    yield start("no bytes under a true check", "the check fails", Disk(sealed(b"")))
    yield start("a short link under a true check", "bad length", Disk(sealed(one.disk.data[:at + 63])))
    for what, o, n, bits, v in (("t", 38, 4416, 23, Q), ("the share", 4455, 160 * g.bp, g.bp, g.p)):
        for d, why in ((0, "a value out of range"), (1, None)):
            yield start(f"the modulus less {d} last in {what}", why, Disk(sealed(put(x := one.disk.data[:-32], o, last(x[o:o + n], bits, v - d)))))
    Session(C, P, A := Batch(C, P, M, S, 1), 0, b"", b""), Finish(C, P, A)
    A, B = Batch(C, P, M, S, 2), Batch(C, P, M, S, 3, admit=False)  # two triples stay open
    for o in (at, at + 63, at + 64, -33, -32, -1):
        (p := copy.deepcopy(one)).disk.data = flip(one.disk.data, o)
        yield control(f"Write, a disk that differs at byte {o}", "the process ends", "process", Settle, p, B.triple + bytes(16), B.triple)
    n, (U, O) = [Hello(P[j])[65:129] for j in M], parse(one.ledger, g)
    good, room, high = ask(C, M, S, 2, n, one.ledger), g.L - E * 7, lambda k, S=S: b(255) * 64 + enc(S) + b(k)
    def deal(what, why, request, S=S, K=2, **more):
        return control("Deal, " + what, why, {None: "disk nonce batch", "over the limit": "nonce"}.get(why, ""), Deal, one, request, S, K, 0, **more)
    request = ask(C, M, S, 2, n, ledger(U + unit(9), O + [high(1)]))
    yield deal("the merged ledger is written with the new triple", None, request,
               then=lambda p: p.ledger == ledger(U + unit(9), O + [high(1), G("request", request).read(64) + enc(S) + b(2)]))
    yield "Deal, a helper's reply follows from the request", len({Deal(copy.deepcopy(P[5]), good, S, 2, 0) for _ in "ab"}) == 1
    yield deal("a kid with another last byte", "another key", flip(good, 63))
    for what, o in (("maker", 64), ("signer", 80)):
        for j in (7, 128): yield deal(f"a further {what} numbered {j}", "a party above N", put(good, o, enc(members(good[o:o + 16], g) + b(j))))
    yield deal("f + 1 signers", "under T signers", ask(C, M, S[:2], 2, n, one.ledger), S[:2])
    yield deal("T signers in M and one outside", "a signer is no maker", ask(C, M, b(1, 3, 4, 6), 2, n, one.ledger), b(1, 3, 4, 6))
    yield deal("a smaller K than approved", "the application wants another batch", good, K=3)
    yield deal("fewer signers than approved", "the application wants another batch", good, b(1, 2, 3, 6))
    yield deal("more signers than approved", "the application wants another batch", ask(C, M, b(1, 2, 3, 6), 2, n, one.ledger))
    yield deal("the own nonce at another place", "another nonce", swap(good, 97, 64))
    for o in (0, 63): yield deal(f"the own nonce with another byte {o}", "another nonce", flip(good, 97 + o))
    for r in (0, 127):
        yield deal(f"a lower sum at root {r} and a higher one beside", "a sum is lower", ask(C, M, S, 2, n, ledger(U - unit(r) + unit(64), O)))
        yield deal(f"one unit over at root {r}", "over the limit", ask(C, M, S, 2, n, ledger(room + unit(r), O)))
    for e in (0, 1): yield deal(f"only triple {e} of two", "a triple is missing", ask(C, M, S, 2, n, ledger(U, [O[e], high(1)])))
    yield deal("a true name and K with another S", "a triple is missing", ask(C, M, S, 2, n, ledger(U, [O[0], put(O[1], 64, enc(M))])))
    for what, why, count, tail in (("a count that is 256 too high", "bad length", 259, high(1)), ("a last triple that falls", "the triples do not rise", 3, O[0]),
            ("a last triple with K = 0", "a triple has a bad size", 3, high(0)), ("a last triple with party 128", "a party above N", 3, high(1, b(128)))):
        yield deal(what, why, ask(C, M, S, 2, n, one.ledger[:1024] + struct.pack("<I", count) + O[0] + O[1] + tail))

    for f, senders in ((Admit, J), (Confirm, M[1:])):
        tags = B.rid + b"".join(B.tags[j, 1] for j in senders)
        yield control(f"{f.__name__}, all tags at a signer", None, "ready", f, one, tags)
        for o in range(64, len(tags), 32):
            for d in (0, 31): yield control(f"{f.__name__}, a changed bit at byte {o + d}", "a tag is false", "", f, one, flip(tags, o + d))
        yield control(f"{f.__name__}, two tags change places", "a tag is false", "", f, one, swap(tags, 64, 32))
        yield control(f"{f.__name__}, a long request", "bad length", "", f, one, tags + tags[-32:])
    request = reveal(A, 0, b"c", b"mm")
    opens = lambda what, why, x, msg=b"mm": control("Reveal, " + what, why, "", Reveal, one, x, b"c", msg)
    yield opens("the own digest at another place", "another digest", swap(request, 65, 64))
    yield opens("the own digest with another last byte", "another digest", flip(request, 128))
    for msg in (b"m", b"mmm"): yield opens(f"the approval of {len(msg)} bytes for 2", "not approved", request, msg)
    yield opens("a short request", "bad length", request[:300])
    ops, charged = b"".join(P[i].held[A.rid].tokens[0].op for i in S), lambda v: lambda p: list(p.held[A.rid].report) == list(v + 0 * unit(0))
    answer = lambda what, why, changes, x, p=one, **more: control("Answer, " + what, why, changes, Answer, p, A.rid + b(0) + x, **more)
    for what, x in (("first byte", flip(request, 129)), ("last byte", flip(request, 256)), ("order", swap(request, 129, 64))):
        Reveal(p := copy.deepcopy(one), x, b"c", b"mm")
        yield answer(f"true openings on digests with another {what}", "an opening is false", "token report", ops, p, then=charged(E))
    for i in S: Reveal(P[i], request, b"c", b"mm")
    for o in (0, 48, 96): yield answer(f"a false opening at byte {o}", "an opening is false", "token report", flip(ops, o), then=charged(E))
    yield answer("a long request", "bad length", "", ops + ops[:48])
    for r in (0, 127):
        for d, why, changes in ((0, None, "token report"), (1, "the peak test", "token")):
            yield planted("Charge", lambda c: (E + d) * unit(r), f"Answer, a planted charge of E + {d} at root {r}", why, changes, Answer, one, A.rid + b(0) + ops)
    (p := copy.deepcopy(one)).held[A.rid].report += unit(3)
    yield answer("a false opening adds to the report", "an opening is false", "token report", bytes(144), p, then=charged(E + unit(3)))
    yield answer("a charge adds to the report", None, "token report", ops, p,
                 then=charged(unit(3) + Charge(challenge(C, S, bound(C, A, 0, b"c", b"mm"), ops)[3])))
    Reveal(one, reveal(A, 1, b"", b""), b"", b"")
    yield "Close, two bound tokens cost 2 E", Close(one, A.rid)[65:577] == struct.pack("<I", 2 * E >> 16) * 128

    forge = lambda l, v: C.kid + b(l) + (x := struct.pack("<128I", *v)) + b"".join(tag("report", B.rid + x, l, j, P[l].K[j]) for j in g.all)
    reports = {l: forge(l, l * unit(l) + unit(0)) for l in M}  # no report is the largest at all roots
    adds, good = lambda v: lambda p: p.ledger == ledger(U + v, [A.triple]), settle(B, reports, S, 1)
    done = lambda what, why, x, ok=b"", **more: control("Settle, " + what, why, "" if why else "disk", Settle, one, x, ok, **more)
    yield done("f + 1 reports, under T", None, settle(B, reports, S[1:], 1), then=adds(unit(0) + 3 * unit(3) + 6 * unit(6) << 16))
    yield done("the largest at each root", None, good, then=adds(unit(0) + unit(1) + 3 * unit(3) + 6 * unit(6) << 16))
    yield done("a report over the reserve adds E K", None, settle(B, reports | {3: forge(3, [2 ** 32 - 1] * 128)}, S, 1), then=adds(3 * E))
    yield done("no report, approved, adds E K", None, B.triple + bytes(16), B.triple, then=adds(3 * E))
    for what, meant in (("another open triple", A.triple), ("80 bytes", B.triple[:80]), *[(f"a changed bit at byte {o}", flip(B.triple, o)) for o in (0, 64, 79, 80)]):
        yield done(f"no report, the approval of {what}", "not approved", B.triple + bytes(16), meant)
    yield done("one report", "too few reports", settle(B, reports, S[:1], 1))
    yield done("f + 1 signers and a helper", "a reporter is no signer", settle(B, reports, b(1, 3, 5), 1))
    yield done("a further reporter numbered 128", "a party above N", put(good, 81, enc(S + b(128))))
    yield done("another name, approved", "no such triple", flip(B.triple, 63) + bytes(16), flip(B.triple, 63))
    yield done("a long request", "bad length", good + good[-544:])
    for o in range(97, len(good), 544):
        for d in (0, 511, 512, 543): yield done(f"a changed bit at byte {o + d}", "a tag is false", flip(good, o + d))

    z, top = np.zeros((5, 256), np.int64), R.GAMMA1 - R.BETA
    def build(what, why, size, hints, off=0):  # w1 is chosen to fit z, with so many hints and one value further off
        z[4, 255], h = size, (np.arange(1536) < hints).reshape(6, 256)
        w1 = R.UseHint(h, matvec(C.A, z) - mul(SampleInBall(bytes(48)), unpack(C.pk[32:], 10) << 13))
        w1[5, 255] = (w1[5, 255] + off) % 16
        return control("Assemble, " + what, why, "", lambda _: Assemble(C.pk, bytes(48), z % Q, w1), Obj())
    yield from [build("the longest z and 55 hints", None, 1 - top, 55), build("z at the bound", "z is too long", -top, 0),
                build("56 hints", "too many hints", 0, 56), build("one value off by 8", "a hint does not mend its value", 0, 0, 8)]
def faulty():  # one signer changes its reply to one step; the coordinator goes on, or stops if the signer refuses
    def changed(step, who, change, run):
        C, P = World(b(3, 6, 1, 5, 1, 4), "faulty")
        B, old = Batch(C, P, b(1, 2, 3, 5, 6), b(1, 3, 6), 2), globals()[step]
        globals()[step] = lambda p, *args: change(old(p, *args)) if p.i == who else old(p, *args)
        try: return run(C, P, B)
        finally: globals()[step] = old
    def signs(C, P, B): sign_all(C, P, B, tally := collections.Counter()); return dict(tally)
    def refuse(x): raise Abort("refused")
    for what, step, who, change, why in (("no change", "Reveal", 3, lambda x: x, "pass"),
            ("a false opening", "Reveal", 3, lambda x: flip(x, 0), "an opening is false"), ("a short opening", "Reveal", 3, lambda x: x[1:], "bad length"),
            *[(f"signer {i} refuses {step}", step, i, refuse, "refused") for step in ("Reveal", "Answer") for i in (1, 6)],
            *[(f"a response of {n} bytes", "Answer", 3, lambda x, n=n: (x + x)[:n], "bad length") for n in (0, 576, 2879, 3456)]):
        yield f"the coordinator, {what}: {(got := changed(step, who, change, signs))}", got == {why: 1 if why == "refused" else 2}
    for what, change, used in (("no change", lambda x: x, [1, 3, 6]), ("a lost signer", refuse, [3, 6]), ("a short reply", lambda x: x[:577], [3, 6]),
            *[(f"another byte {o}", lambda x, o=o: flip(x, o), [3, 6]) for o in (0, 63, 64)]):
        got = changed("Close", 1, change, Finish)
        yield f"the coordinator, Close with {what}: all makers settle", (list(got[0]), got[1]) == (used, [4])
def pinned(want):  # the vectors against the text of their file
    lines = [f"{name} = {(H(v, 32) if name.endswith('digest') else v).hex()}\n" for name, v in vectors()]
    yield from [(line[:-1], line in want.splitlines(True)) for line in lines]
    yield "the file holds the note and these vectors only", want == NOTE + "".join(lines)
def guarded(run):  # a fault of the program is a failed line too
    try: yield from run
    except Exception as why: yield f"the run stops: {why!r}", False
def runs(want): return [guarded(run) for run in (
    basics(), signing(b(2, 3, 1, 3, 1, 64), [((1, 2, 3), (1, 3), 16), ((1, 2, 3), (2, 3), 16), ((1, 2, 3), (1, 2, 3), 8)]),
    signing(b(3, 5, 2, 4, 1, 64), [((1, 2, 3, 4), (1, 2, 4), 12), ((2, 3, 4, 5), (2, 3, 5), 12), ((1, 3, 4, 5), (1, 3, 4, 5), 12)]),
    signing(b(7, 13, 6, 13, 3, 64), [(range(1, 14), range(1, 14, 2), 12), (range(1, 14), range(6, 14), 12)]),
    signing(b(13, 25, 12, 25, 1, 64), [(range(1, 26), range(1, 26, 2), 10), (range(1, 26), range(13, 26), 10)]),
    pinned(want), controls(), wider(), faulty())]

if __name__ == "__main__":
    if len(sys.argv) == 8: sys.exit(rate(*map(int, sys.argv[1:7]), sys.argv[7]))
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "whiteout_helped_vectors.txt")
    if sys.argv[1:] == ["write"]:  # the text is whole before the file opens
        text = NOTE + "".join(line + "\n" for line, _ in list(pinned(""))[:-1])
        with open(path, "w") as file: file.write(text)
    good = [(print("pass" if passed else "FAIL", line, flush=True), passed)[1] for run in runs(open(path).read()) for line, passed in run]
    sys.exit("some result is not as expected" if not all(good) else print(f"all {len(good)} lines as expected"))
