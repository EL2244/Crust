# python3 prototype.py [WORK_BITS]    (default: the work bits of each parameter set)
"""Ticket KEM: address, packing, quantizer, sender, validator and decryption, with tests.

Every hash is SHAKE256 with a domain tag. Proofs are predicates on the witness. The underlying
transaction is the pair (cm, ac). All values are integers; ring products go through a
floating-point transform and are rounded, with a check on the rounding distance.
"""
import hashlib, sys
from collections import Counter
from multiprocessing import Pool
import numpy as np

Q, p = 1 << 24, 1 << 14
SETS = {64: (5, 22, 1 << 21, 1 << 13, 24), 128: (6, 23, 1 << 22, 1 << 13, 24), 256: (7, 23, 1 << 22, 1 << 14, 25)}
RECORDS = {64: 8, 128: 4, 256: 2}
MEMO = 64
I64 = np.int64


def enc(a):
    if isinstance(a, (bytes, bytearray)): b = bytes(a)
    elif isinstance(a, (int, np.integer)): b = int(a).to_bytes(8, 'little', signed=True)
    elif isinstance(a, np.ndarray): b = a.astype('<i8').tobytes()
    else: b = b''.join(enc(x) for x in a)
    return len(b).to_bytes(4, 'little') + b


def H(dom, *a, n=32): return hashlib.shake_256(enc(dom.encode()) + b''.join(enc(x) for x in a)).digest(n)
def xor(a, b): return bytes(x ^ y for x, y in zip(a, b, strict=True))
def cen(a, M): return (a + M // 2) % M - M // 2
def words(b, M, shape): return (np.frombuffer(b, '<u4').astype(I64) % M).reshape(shape)
def unif(dom, seed, M, shape): return words(H(dom, seed, n=4 * int(np.prod(shape))), M, shape)


def cbd(b, shape):
    t = np.unpackbits(np.frombuffer(b, np.uint8)).astype(I64)
    return (t[0::2] - t[1::2]).reshape(shape)


def pack(a, bits):
    t = (a.reshape(-1, 1) >> np.arange(bits)) & 1
    return np.packbits(t.astype(np.uint8).ravel(), bitorder='little').tobytes()


TW = {n: np.exp(1j * np.pi * np.arange(n) / n) for n in (64, 256)}
def fw(a): return np.fft.fft(a * TW[a.shape[-1]], axis=-1)


def bw(f):
    r = (np.fft.ifft(f, axis=-1) / TW[f.shape[-1]]).real
    z = np.rint(r)
    assert np.abs(r - z).max() < 1 / 64
    return z.astype(I64)


def dot(a, b): return bw((fw(a) * fw(b)).sum(axis=-2))


def school(a, b):
    n = a.shape[-1]
    r = [0] * n
    for x, y in zip(a, b):
        c = np.convolve(x, y)
        for t in range(n): r[t] += int(c[t]) - (int(c[t + n]) if t + n < len(c) else 0)
    return np.array(r, dtype=I64)


def up(a):
    r = np.zeros(a.shape[:-1] + (256,), I64)
    r[..., ::4] = a
    return r


def dig(a):
    lo = cen(a, 128)
    return np.concatenate([lo, cen((a - lo) // 128, 128)], axis=-2)


COL = np.arange(64) | 64
def syn(y): return int(np.bitwise_xor.reduce(COL * (y & 1)))


def is_prime(n):
    d, s = n - 1, 0
    while d % 2 == 0: d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True


class Challenge:
    def __init__(s, seed, m0):
        def draws():
            j = 0
            while True:
                yield int.from_bytes(H('Ex', seed, j, n=6), 'little') % (1 << 42)
                j += 1
        d = draws()
        s.l, s.c, s.g = [], [], []
        for _ in range(4):
            l = next(x for x in ((1 << 41) + 512 * (y % (1 << 32)) + 1 for y in d) if is_prime(x))
            c = next(x for x in (pow(y, (l - 1) // 512, l) for y in d if y < l) if pow(x, 256, l) == l - 1)
            s.l.append(l); s.c.append(c); s.g.append([next(y for y in d if y < l) for _ in range(m0)])
        s.pows = np.array([[pow(c, a, l) for a in range(256)] for l, c in zip(s.l, s.c)], I64)
        s.pw = [[l, [pow(c, a, l) for a in range(16)], [pow(c, 16 * a, l) for a in range(16)]] for l, c in zip(s.l, s.c)]
        s.gd = H('F.gamma', s.g)
        s.vp = H('F.pw', s.pw, s.gd)

    def ev(s, f):
        """Values at the four points, shape (..., 4); coefficients below 2^25 in size."""
        l = np.array(s.l, I64)
        hi, lo = (f @ (s.pows >> 21).T) % l, (f @ (s.pows & (1 << 21) - 1).T) % l
        return ((hi << 21) % l + lo) % l

    def ev_big(s, f):
        lo = f & (1 << 24) - 1
        a, b = s.ev(f >> 24), s.ev(lo)
        l = np.array(s.l, I64)
        return ((((a << 12) % l) << 12) % l + b) % l

    def inner(s, a, b): return [sum(int(x) * int(y) for x, y in zip(a[:, t], b[:, t])) % s.l[t] for t in range(4)]
    def phi(s, u): return s.inner(np.array(s.g, I64).T, s.ev(up(u)))


class Params:
    def __init__(s, N, lt, work, seed):
        s.N, s.lt = N, lt
        s.L, s.m0, s.q0, s.pU, s.w = SETS[N]
        if work is not None: s.w = work
        s.A = unif('A', seed, s.q0, (s.m0, s.m0, 64))
        s.Af = fw(s.A)
        s.D = [cen(unif('D', [seed, j], Q, (6, 24 if j else 2 * s.m0, 256)), Q) for j in range(s.L)]
        s.Df = [fw(d) for d in s.D]
        s.cuts = np.cumsum([2 * s.m0] + [24] * (s.L - 2))

    def prefix(s, i, j): return (i >> 2) & ((1 << j) - 1)

    def dither(s, salt):
        return (unif('Es.0', salt, s.q0, (s.m0, 256)), unif('Es.j', salt, Q, (s.L, 2, 6, 256)), unif('Es.L', salt, Q, (6, 256)))

    def note(s, pk, v, rn): return H('F.cm', pk, v, rn), (H('F.ac', pk, v, rn) if s.lt == 128 else b'')
    def tag(s, key, a): return H('F.key', key, b'tag', a)[:s.lt // 8]

    def omega(s, Wc):
        o = b''
        for j, part in enumerate(np.split(Wc, s.cuts)): o = H('F.omega', j, o, part)
        return o

    def leaves(s, tickets, z):
        uh = np.zeros((s.N // 4, s.m0, 256), I64)
        for k in range(4): uh[:, :, k::4] = tickets[k::4]
        return dig((uh + z[0]) % s.q0 * p // s.q0)

    def inner_digits(s, Pi, z, j):
        y = (Pi.reshape(-1, 2, 6, 256) + z[1][j]) % Q
        return dig(y * p // Q).reshape(-1, 24, 256)

    def top(s, Pi, z): return (Pi[0] + z[2]) % Q * s.pU // Q

    def pack_tree(s, tickets, salt):
        """Digit vectors and integer products of each level, and the stored vector."""
        z = s.dither(salt)
        xs, Pis = [s.leaves(tickets, z)], []
        for j in range(s.L):
            Pis.append(bw(np.einsum('rcn,gcn->grn', s.Df[j], fw(xs[j]))))
            if j + 1 < s.L: xs.append(s.inner_digits(Pis[j], z, j + 1))
        return xs, Pis, s.top(Pis[-1], z)

    def path(s, xs, i): return np.concatenate([xs[j][i >> (2 + j)] for j in range(s.L)])


def tree_root(dom, lv):
    while len(lv) > 1:
        lv = [H(dom, lv[t], lv[t + 1]) for t in range(0, len(lv), 2)]
    return lv[0]


class Entry:
    """Public data of an address: (nonce, b, stored words, pk). The address is its hash."""
    def __init__(s, pp, nonce, b, st, pk):
        s.pp, s.b, s.pk = pp, b, pk
        raw = nonce + pack(b % pp.q0, pp.q0.bit_length() - 1) + b''.join(pack(t, 21) for t in st) + pk
        s.size = len(raw)
        s.addr = H('Hr', raw)
        s.W = [(-1) ** j * cen(2 * (8 * t - rho_t(nonce, j, t.shape)) + 7, 2 * Q) for j, t in enumerate(st)]
        s.bf = fw(b)
        s.cache = (None, None)

    def key_path(s, i, W=None): return np.concatenate([w[s.pp.prefix(i, j)] for j, w in enumerate(W or s.W)])

    def path_values(s, i, ch):
        if s.cache[0] != ch.vp: s.cache = (ch.vp, [ch.ev(w) for w in s.W])
        return s.key_path(i, s.cache[1])

    def ticket(s, rho, ctr):
        pp = s.pp
        n = 16 * (2 * pp.m0 + 1)
        o = H('G', s.addr, rho, ctr, n=n + 32)
        c = cbd(o[:n], (2 * pp.m0 + 1, 64))
        rf = fw(c[:pp.m0])
        u = (bw((pp.Af * rf).sum(axis=1)) + c[pp.m0:-1]) % pp.q0
        return u, (bw((s.bf * rf).sum(axis=0)) + c[-1]) % pp.q0, o[n:]


def rho_t(nonce, j, shape):
    return (np.frombuffer(H('Et', nonce, j, n=int(np.prod(shape))), np.uint8) & 7).astype(I64).reshape(shape)


def G0(rho):
    o = H('G0', rho, n=64 + MEMO)
    return o[:32], o[32:64], o[64:]


def HK(k, rid, i, hint): return H('HK', k, rid, i, hint, n=41)
def pbar(P, kap): return (P[kap::4] % (1 << 25)) >> 19
def com_p(key, salt, P): return H('F.key', key, b'inj', n=96) + xor(pack(P, 48), H('F.key', key, b'prg', salt, n=1536))
def digest(cp, salt, xc, ph, vp, i): return H('F.dg', cp, salt, xc, ph, vp, i)


def quant(pp, tau, P, kap):
    V = (64 * tau // pp.q0 - pbar(P, kap)) % 64
    return V >> 2, (V & 3, syn(V >> 2))


def chase(w, sy):
    """w in units of 2^-22."""
    one = 1 << 22
    h = (w + one // 2) >> 22
    d = w - h * one
    h2 = h + np.where(d >= 0, 1, -1)
    t1, t2 = np.argsort(-np.abs(d), kind='stable')[:2]
    best, out = None, h
    for sub in ((), (t1,), (t2,), (t1, t2)):
        y = h.copy()
        for t in sub: y[t] = h2[t]
        e = syn(y) ^ sy
        if e & 64: y[e & 63] = h[e & 63] + h2[e & 63] - y[e & 63]
        elif e: continue
        dist = int(((w - y * one) ** 2).sum())
        if best is None or dist < best: best, out = dist, y
    return out


class Wallet:
    def __init__(s, pp, seed):
        s.pp = pp
        c = cbd(H('gen.0', seed, n=32 * pp.m0), (2, pp.m0, 64))
        s.s0 = c[0]
        b = cen(bw((pp.Af * fw(c[0])[:, None]).sum(axis=0)) + c[1], pp.q0)
        s.s = [up(s.s0)[None]] + [cbd(H('gen.j', seed, j, n=384 << (j - 1)), (1 << (j - 1), 6, 256)) for j in range(1, pp.L + 1)]
        nonce, st, s.fJ = H('gen.nonce', seed), [], []
        for j in range(pp.L):
            w = bw(np.einsum('rcn,hrn->hcn', pp.Df[j], fw(s.s[j + 1])))
            for h in range(1 << j):
                k = s.s[j][h & ((1 << (j - 1)) - 1)] if j else s.s[0][0]
                o = 12 * (h >> (j - 1)) if j else 0
                w[h, o:o + 2 * len(k)] += Q // p * np.concatenate([k, 128 * k])
            y = (w + rho_t(nonce, j, w.shape)) % Q
            st.append(y >> 3)
            f = (7 - 2 * (y & 7)).sum(axis=1, keepdims=True)
            s.fJ.append(dot(f, np.ones_like(f)))
        s.entry = Entry(pp, nonce, b, st, H('gen.pk', seed))
        s.cache = {}

    def key(s, i, j): return s.s[j][s.pp.prefix(i, j - 1) if j else 0]

    def pad(s, rec, i):
        """The pad in units of 2^-26."""
        pp, (salt, _, _, U) = s.pp, rec
        name = (salt, U.tobytes(), i >> 2)
        if name not in s.cache:
            z, L = pp.dither(salt), pp.L
            a = -dot(s.key(i, 0), 2 * z[0] - (pp.q0 // p - 1)) * ((1 << 25) // pp.q0)
            for j in range(1, L): a -= (-1) ** j * 2 * dot(s.key(i, j), 2 * z[1][j][(i >> (1 + j)) & 1] - (Q // p - 1))
            a += (-1) ** L * (dot(s.key(i, L), U) * ((1 << 26) // pp.pU) - 2 * dot(s.key(i, L), 2 * z[2] - (Q // pp.pU - 1)))
            for j in range(L): a += (-1) ** j * s.fJ[j][pp.prefix(i, j)]
            s.cache[name] = a % (1 << 26)
        return s.cache[name][i & 3::4]

    def dec(s, rec, ch, ctx, tag):
        _, i, (h, sy), _, _, _ = ctx
        return chk(s.entry, ch, ctx, tag, chase(s.pad(rec, i) - (h << 20), sy) % 16)


def chk(e, ch, ctx, tag, k):
    pp, (rid, i, hint, ct, _, ac) = e.pp, ctx
    m = xor(ct, HK(k, rid, i, hint))
    rho, ctr, v = m[:32], m[32], m[33:]
    cm, ac2 = pp.note(e.pk, v, G0(rho)[0])
    u, tau, key = e.ticket(rho, ctr)
    a = ((64 * tau // pp.q0 - 4 * k - hint[0]) % 64, pp.omega(e.path_values(i, ch)), ch.phi(u), ch.vp, cm, ctx)
    ok = syn(k) == hint[1] and ac2 == ac and tag == pp.tag(key, a)
    return (rho, v) if ok else None


def rel_s(pp, dg, ctx, tag, tx, wit):
    key, P, salt, Wc, xc, ph, pw, gd, pk, v, rn = wit
    vp, i = H('F.pw', pw, gd), ctx[1]
    if Wc.shape != xc.shape: return False
    if P.min() < -(1 << 47) or P.max() >= 1 << 47 or dg != digest(com_p(key, salt, P), salt, xc, ph, vp, i): return False
    for t, (l, lo, hi) in enumerate(pw):
        left = sum(hi[a] * sum(lo[b] * int(P[16 * a + b]) for b in range(16)) for a in range(16))
        if (left - sum(int(x) * int(y) for x, y in zip(Wc[:, t], xc[:, t]))) % l: return False
    cm, ac = pp.note(pk, v, rn)
    return ac == ctx[5] and tx == (cm, ac) and tag == pp.tag(key, (pbar(P, i & 3), pp.omega(Wc), ph, vp, cm, ctx))


def retag(pp, rid, i, hint, ct, ctm, wit):
    """The output that a holder of the witness can make for chosen hint, ct and memo ciphertext."""
    key, P, _, Wc, _, ph, pw, gd, pk, v, rn = wit
    cm, ac = pp.note(pk, v, rn)
    ctx = (rid, i, hint, ct, H('Hg', ctm), ac)
    tag = pp.tag(key, (pbar(P, i & 3), pp.omega(Wc), ph, H('F.pw', pw, gd), cm, ctx))
    return dict(i=i, hint=hint, ct=ct, ctm=ctm, ac=ac, tag=tag, tx=(cm, ac), wit=wit)


def context(rid, o): return (rid, o['i'], o['hint'], o['ct'], H('Hg', o['ctm']), o['ac'])


class Sender:
    """kind names the one step at which the sender departs from the rules."""
    def __init__(s, e, kind, seed):
        s.e, s.kind = e, kind
        s.rho, s.v, s.memo = H('coin.rho', seed), H('coin.v', seed, n=8), H('coin.memo', seed, n=MEMO)
        s.ctr, s.pos = H('coin.ctr', seed, n=2)
        s.pos %= 64
        s.rn, s.K, stream = G0(s.rho)
        s.ctm = xor(s.memo, stream)
        s.u, s.tau, s.key = e.ticket(s.rho, s.ctr)
        if kind == 'shifted ticket': s.u[0, s.pos] = (s.u[0, s.pos] + 1) % e.pp.q0
        if kind == 'free key': s.key = H('coin.key', seed)

    def product(s, i, salt, x):
        assert x.min() >= -64 and x.max() <= 63
        s.i, s.salt, s.x = i, salt, x
        s.P = dot(s.e.key_path(i), x)
        if s.kind in ('patched values', 'shifted product'): s.P[4 * s.pos + (i & 3)] += 1 << 19
        s.cp = com_p(s.key, salt, s.P)
        return s.cp

    def output(s, seed, U, sibs, ch):
        pp, i = s.e.pp, s.i
        xc, ph, Wc = ch.ev(s.x), ch.phi(s.u), s.e.path_values(i, ch)
        rt = digest(s.cp, s.salt, xc, ph, ch.vp, i)
        for j, y in enumerate(sibs): rt = H('F.node', *((y, rt) if i >> j & 1 else (rt, y)))
        s.rid = H('Hid', s.salt, seed, rt, U)
        if s.kind == 'patched values':
            for t, l in enumerate(ch.l):
                Wc[0, t] = (int(Wc[0, t]) + (int(ch.pows[t, 4 * s.pos + (i & 3)]) << 19) * pow(int(xc[0, t]), -1, l)) % l
        k, hint = quant(pp, s.tau, s.P, i & 3)
        if s.kind == 'false hint':
            hint[0][s.pos] ^= 1
        v = xor(s.v, b'\1' + bytes(7)) if s.kind == 'other value' else s.v
        ct = xor(s.rho + bytes([s.ctr]) + v, HK(k, s.rid, i, hint))
        return retag(pp, s.rid, i, hint, ct, s.ctm, (s.key, s.P, s.salt, Wc, xc, ph, ch.pw, ch.gd, s.e.pk, s.v, s.rn))


def seed_of(pre, nc): return hashlib.shake_256(b'Hx' + pre + nc.to_bytes(8, 'little')).digest(32)
def has_work(seed, w): return int.from_bytes(seed, 'big') >> (256 - w) == 0


def grind(pre, w):
    sh, head, bound, nc = hashlib.shake_256, b'Hx' + pre, (1 << (32 - w)).to_bytes(4, 'big'), 0
    while sh(head + nc.to_bytes(8, 'little')).digest(4) >= bound: nc += 1
    return nc


def digests(pp, tickets, cps, salt, xs, ch):
    xc = [ch.ev(x) for x in xs]
    return [digest(cps[i], salt, pp.path(xc, i), ch.phi(tickets[i]), ch.vp, i) for i in range(pp.N)]


def check_record(pp, rec, tickets, cps, nc):
    """Validity of a record, with recomputed packing: the list of digests, or None."""
    salt = H('Hs', tickets)
    seed = seed_of(H('Hy', salt, b'', cps), nc)
    if tickets.min() < 0 or tickets.max() >= pp.q0 or salt != rec[0] or seed != rec[1] or not has_work(seed, pp.w): return None
    xs, _, U = pp.pack_tree(tickets, salt)
    dgs = digests(pp, tickets, cps, salt, xs, Challenge(seed, pp.m0))
    return dgs if tree_root('F.node', dgs) == rec[2] and np.array_equal(U, rec[3]) else None


def valid(pp, rec, dgs, o): return 0 <= o['i'] < len(dgs) and rel_s(pp, dgs[o['i']], context(H('Hid', *rec), o), o['tag'], o['tx'], o['wit'])


def rel_a(pp, tickets, salt, xs, Pis, U, ch):
    """The aggregator's relation: ranges, rounding steps, and each product at the four points."""
    z = pp.dither(salt)
    ok = np.array_equal(xs[0], pp.leaves(tickets, z)) and np.array_equal(U, pp.top(Pis[-1], z))
    for j in range(pp.L):
        ok = ok and np.abs(Pis[j]).max() <= 1 << 43
        if j: ok = ok and np.array_equal(xs[j], pp.inner_digits(Pis[j - 1], z, j))
        Dc, xc, Pc = ch.ev(pp.D[j]), ch.ev(xs[j]), ch.ev_big(Pis[j])
        ok = ok and all(ch.inner(Dc[r], xc[g]) == list(Pc[g, r]) for g in range(len(xc)) for r in range(6))
    return ok


def lll(b):
    """Textbook integer LLL with factor 3/4; vanishing_shift uses it on a 15-dimensional basis."""
    n, ip = len(b), lambda x, y: sum(s * t for s, t in zip(x, y))
    d, lam = [1] * (n + 1), [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            u = ip(b[i], b[j])
            for t in range(j): u = (d[t + 1] * u - lam[i][t] * lam[j][t]) // d[t]
            if j < i: lam[i][j] = u
            else: d[i + 1] = u

    def red(k, l):
        r = (2 * lam[k][l] + d[l + 1]) // (2 * d[l + 1])
        if r:
            b[k] = [x - r * y for x, y in zip(b[k], b[l])]
            lam[k][l] -= r * d[l + 1]
            for t in range(l): lam[k][t] -= r * lam[l][t]
    k = 1
    while k < n:
        red(k, k - 1)
        m = lam[k][k - 1]
        if 4 * d[k + 1] * d[k - 1] < 3 * d[k] ** 2 - 4 * m * m:
            b[k], b[k - 1] = b[k - 1], b[k]
            for t in range(k - 1): lam[k][t], lam[k - 1][t] = lam[k - 1][t], lam[k][t]
            B = (d[k - 1] * d[k + 1] + m * m) // d[k]
            for i in range(k + 1, n):
                t = lam[i][k]
                lam[i][k] = (d[k + 1] * lam[i][k - 1] - m * t) // d[k]
                lam[i][k - 1] = (B * t + m * lam[i][k]) // d[k + 1]
            d[k] = B
            k = max(k - 1, 1)
        else:
            for l in range(k - 2, -1, -1): red(k, l)
            k += 1
    return b


def vanishing_shift(ch, n=14):
    """A ring element (Q/2)J + Qe with short e and value zero at the four points."""
    M = ch.l[0] * ch.l[1] * ch.l[2] * ch.l[3]
    C = sum(c * (M // l) * pow(M // l, -1, l) for l, c in zip(ch.l, ch.c)) % M
    T = -sum(pow(C, a, M) for a in range(256)) * pow(2, -1, M) % M
    S = 1 << 20
    rows = [[M] + [0] * n] + [[-pow(C, a, M)] + [int(t == a) for t in range(1, n)] + [0] for a in range(1, n)] + [[T] + [0] * (n - 1) + [S]]
    v = next(r for r in lll(rows) if abs(r[-1]) == S)
    e = np.zeros(256, I64)
    e[:n] = [x * (v[-1] // S) for x in v[:n]]
    return Q // 2 + Q * e


KINDS = ['honest', 'patched values', 'honest', 'shifted ticket', 'false hint', 'free key', 'other value', 'shifted product']


def run(job):
    N, lt, r, work = job
    pp = Params(N, lt, work, [N, lt])
    ws = [Wallet(pp, [N, lt, r, d]) for d in range(2)]
    c, flip = Counter(), lambda b, t: b[:t] + bytes([b[t] ^ 1]) + b[t + 1:]

    def count(name, ok): c[name, 'all'] += 1; c[name, 'ok'] += bool(ok)
    to = [H('coin.to', N, lt, r, i)[0] & 1 for i in range(N)]
    ss = [Sender(ws[to[i]].entry, KINDS[(i + i // 8) % 8], [N, lt, r, i]) for i in range(N)]
    tickets = np.array([s.u for s in ss])
    salt = H('Hs', tickets)
    xs, Pis, U = pp.pack_tree(tickets, salt)
    cps = [s.product(i, salt, pp.path(xs, i)) for i, s in enumerate(ss)]
    count('product equals the schoolbook product', np.array_equal(ss[0].P, school(ss[0].e.key_path(0), ss[0].x)))
    pre = H('Hy', salt, b'', cps)
    nc = grind(pre, pp.w)
    seed = seed_of(pre, nc)
    ch = Challenge(seed, pp.m0)
    lv = [digests(pp, tickets, cps, salt, xs, ch)]
    while len(lv[-1]) > 1: lv.append([H('F.node', *lv[-1][t:t + 2]) for t in range(0, len(lv[-1]), 2)])
    sibs = lambda i: [l[(i >> j) ^ 1] for j, l in enumerate(lv[:-1])]
    rec = (salt, seed, lv[-1][0], U)
    rid = H('Hid', *rec)
    dgs = check_record(pp, rec, tickets, cps, nc)
    count('honest record valid', dgs)
    sq = n = 0
    for i, s in enumerate(ss):
        o, w = s.output(seed, U, sibs(i), ch), ws[to[i]]
        val, dec = valid(pp, rec, dgs, o), lambda o, w=w: w.dec(rec, ch, context(rid, o), o['tag'])
        if s.kind == 'shifted product':
            count('shifted product: accepted by Dec, invalid', dec(o) and not val)
        elif s.kind != 'honest':
            count('malformed output valid and rejected by both: ' + s.kind, val and not dec(o) and not dec(o, ws[1 - to[i]]))
        else:
            got = dec(o)
            count('honest output valid and accepted', val and got == (s.rho, s.v) and xor(o['ctm'], G0(got[0])[2]) == s.memo)
            count('honest output rejected by the other address', not dec(o, ws[1 - to[i]]))
            h = o['hint'][0].copy(); h[s.pos] ^= 1
            hint = (h, o['hint'][1]) if i & 8 else (o['hint'][0], o['hint'][1] ^ 1 << s.pos % 7)
            for o2 in (retag(pp, rid, i, hint, o['ct'], o['ctm'], o['wit']), retag(pp, rid, i, o['hint'], flip(o['ct'], s.pos % 33), o['ctm'], o['wit'])):
                count('re-tag on altered hint or seed: valid, rejected', valid(pp, rec, dgs, o2) and not dec(o2))
            v2 = flip(s.v, 0)
            o2 = retag(pp, rid, i, o['hint'], flip(o['ct'], 33), flip(o['ctm'], 0), o['wit'][:9] + (v2, s.rn))
            count('re-tag on altered value and memo: valid, accepted', valid(pp, rec, dgs, o2) and dec(o2) == (s.rho, v2))
            flat = dot(w.s0, tickets[i]) * ((1 << 26) // pp.q0) - 2 * dot(w.entry.key_path(i), pp.path(xs, i))[i & 3::4]
            kd = chase(flat % (1 << 26) - (o['hint'][0] << 20), o['hint'][1]) % 16
            count('the first key and the tickets open the payment', chk(w.entry, ch, context(rid, o), o['tag'], kd) == (s.rho, s.v))
            # Joint rounding: one hint bit per coefficient, and tau joins the witness.
            def joint(tau, P):
                V = (tau * ((1 << 25) // pp.q0) - P[i & 3::4]) % (1 << 25) >> 20
                return V >> 1, (V & 1, syn(V >> 1))
            k, hj = joint(s.tau, s.P)
            ct = xor(s.rho + bytes([s.ctr]) + s.v, HK(k, rid, i, hj))
            kd = chase(w.pad(rec, i) - (hj[0] << 21) - (1 << 20), hj[1]) % 16
            count('joint rounding: payee opens the seed', xor(ct, HK(kd, rid, i, hj))[:32] == s.rho)
        for w in ws:
            nu = cen(w.pad(rec, i) - dot(w.s0, tickets[i]) * ((1 << 26) // pp.q0) + 2 * dot(w.entry.key_path(i), s.x)[i & 3::4], 1 << 26)
            sq += int((nu * nu).sum()); n += 64
    count('output for a slot outside the record invalid', not any(valid(pp, rec, dgs, dict(o, i=i)) for i in (-1, N)))
    U2, t2, c2 = U.copy(), tickets.copy(), list(cps)
    U2[0, 0] ^= 1; t2[1, 0, 0] ^= 1; c2[1] = flip(c2[1], 100)
    for a in (((flip(salt, 0),) + rec[1:], tickets, cps, nc), ((salt, flip(seed, 31)) + rec[2:], tickets, cps, nc),
              (rec[:2] + (flip(rec[2], 0), U), tickets, cps, nc), (rec[:3] + (U2,), tickets, cps, nc),
              (rec, t2, cps, nc), (rec, tickets, c2, nc), (rec, tickets, cps, nc + 1)):
        count('altered record or transient data invalid', check_record(pp, *a) is None)
    # Proved packing with a seed that does not bind the products: one top product is altered after the challenge.
    count('true products pass the aggregator relation', rel_a(pp, tickets, salt, xs, Pis, U, ch))
    P2 = Pis[:-1] + [Pis[-1].copy()]
    P2[-1][0, 0] += vanishing_shift(ch)
    U3 = pp.top(P2[-1], pp.dither(salt))
    count('product altered after the challenge passes', rel_a(pp, tickets, salt, xs, P2, U3, ch))
    count('the same product fails at a challenge drawn after it', not rel_a(pp, tickets, salt, xs, P2, U3, Challenge(H('coin.seed', P2), pp.m0)))
    rec3 = rec[:3] + (U3,)
    for i, s in enumerate(ss):
        if s.kind == 'honest':
            o, w = s.output(seed, U3, sibs(i), ch), ws[to[i]]
            acc, even = w.dec(rec3, ch, context(s.rid, o), o['tag']) is not None, w.key(i, pp.L)[0].sum() % 2 == 0
            count('altered product: acceptance equals a key parity', valid(pp, rec3, dgs, o) and acc == even)
            count('altered product: accepted (about half)', acc)
    return N, c, sq, n, ws[0].entry.size, pp.w


if __name__ == '__main__':
    work = int(sys.argv[1]) if len(sys.argv) > 1 else None
    jobs = [(N, lt, r, work) for N in (256, 128, 64) for lt in (256, 128) for r in range(RECORDS[N])]
    with Pool() as pool: out = pool.map(run, jobs, chunksize=1)
    print('records', len(jobs))
    for N, (L, m0, q0, pU, _) in SETS.items():
        mine = [o for o in out if o[0] == N]
        dev = (sum(o[2] for o in mine) / sum(o[3] for o in mine)) ** .5 / (1 << 26)
        ref = (256 * (2 * m0 + 24 * (L - 1)) * 64 / 3 * 128 ** 2 / 12 / (4 * Q * Q) + (64 * m0 + 1536 * (L - 1)) / (24 * p * p) + 1536 / (24 * pU * pU)) ** .5
        print(f'N={N}: records {len(mine)}, work bits {mine[0][5]}, entry {mine[0][4]} bytes, 1/16 over noise deviation {1 / 16 / dev:.2f} measured, {1 / 16 / ref:.2f} from the proxies')
    tot = Counter()
    for o in out: tot.update(o[1])
    for name in sorted({k[0] for k in tot}): print(f'{name}: {tot[name, "ok"]} of {tot[name, "all"]}')
