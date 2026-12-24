"""Rime with earned responses: the functions of sections 2, 4 and 8 of specs/rime-earned.md, in both formats, by their letters.
It branches on secrets, takes no care for time and erases nothing. The references of the files that it changes give what stays."""
import sys
from functools import cache
from itertools import combinations
from math import isqrt
from pathlib import Path

for folder in "specs/reference/rime-capped", "code/rime/reference":
    sys.path.append(str(Path(__file__).resolve().parents[3] / folder))
import numpy as np
from Cryptodome.Hash import cSHAKE256

import capped
import fips
from capped import Accept, Dec, Digits, Enc, G, Weights, ceil, coarse, enc_size, fine, gA, gB, gain, product, room, score
from core import F, HK, Abort, Reader, Record, big, centred, dot, framed, ladder, le, num, require, rotate, sample_from, split, table, times, xor
from fips import pack, q, unpack
from levers import RE, Centre, Factor, Round, Spec, Tri, auto, place, sgn, third
from params import FIXED, GROUPS, PIECES, row

TOKEN, CHECK, TAGS, MASKS, AGAIN = 15, 16, 17, 18, 19
FIRST, COARSE, FINE, COIN = 1, 2, 3, 4
PP, SIZE = 2**20 - 3, 619072


# 2. Conventions

def H(tag, parts, size=64): return cSHAKE256.new(b"".join(le(len(x), 8) + x for x in parts), b"rime-earned/" + tag).read(size)
def HR(P, tag, parts, size=64): return framed(b"rime/earned-%d/" % P.format + tag, parts, size)
def Bytes(tk, use, j, r, s, size): return H(b"draw", [tk, le(use, 1), le(j, 2), le(r, 2), le(s, 1)], size)
def digest_of(P): return H(b"row", [P.record()])
def matrix(P, rho): return fips.expand_a(P.format, rho)
def image(P, rho, x): return (fips.times_a(matrix(P, rho), x[:P.N1]) + x[P.N1:]) % q
def code(P, S): return le(sum(1 << i - P.first for i in S), 8)
def star(P, row0, scored): return np.repeat([row0, scored], [256, P.N2 - 256])  # one value on row 0, and another on the scored rows
def Ls(P): return star(P, P.L0, P.L)
def refined(P): return len(P.scored) * P.m
def EncA(P, v): return pack(v // Ls(P), 4) + Enc(v[:256] % P.L0, P.L0) + Enc(v[256:] % P.L, P.L)
def EncB(P, v): return Enc(v, P.L2)
def DecA(P, r): return Ls(P) * unpack(r.take(P.N2 // 2), 4) + np.concatenate([Dec(r, P.L0, 256), Dec(r, P.L, P.N2 - 256)])
def DecB(P, r): return Dec(r, P.L2, refined(P))
def lenA(P): return P.N2 // 2 + enc_size(P.L0, 256) + enc_size(P.L, P.N2 - 256)
def lenB(P): return enc_size(P.L2, refined(P))


# 4. Nonces, challenges and the test. c stands for c', and I is the rising list of the refined places.

def levels(P): return [l for l, count in enumerate(ladder(2**40, P.b1)) for _ in range(count)]
def first_size(P): return 8 * (48 * (P.N1 // 64) + 177 + P.N1 // 64 * len(levels(P)))


def First(P, b):
    """Bit i of word x is bit x of string i, and the strings are read as Sample reads them, with no second part."""
    strings = np.unpackbits(np.frombuffer(b, np.uint8), bitorder="little").reshape(-1, 64).T
    strings = np.pad(strings, ((0, 0), (0, -strings.shape[1] % 8)))
    return sample_from(Record(n1=P.N1, n2=0), np.packbits(strings, bitorder="little").tobytes(), (2**40, P.b1), (1, 1))


def point(P, k): return k * star(P, P.dW, P.dA) + k // (16 * Ls(P))  # gW on row 0, and gA elsewhere


def Nonce(P, rho, tk, j):
    for r in range(1024):
        y, k = First(P, Bytes(tk, FIRST, j, r, 0, first_size(P))), []
        if y is None:
            continue
        u = fips.times_a(matrix(P, rho), y)
        for s, part in enumerate(split(u.tolist(), 256)):
            b, g = Bytes(tk, COARSE, j, r, s, 3072), coarse(P) if s else third(P)
            for i, A in enumerate(part):
                k.append(Round(g, A, b[12 * i:12 * i + 12]))
                if k[-1] is None:
                    break
            if k[-1] is None:
                break
        else:
            return y, np.array(k), point(P, np.array(k)) - u
    require(False, "no nonce")


def Finer(P, tk, j, k, n, I):
    """keep, r and the new n."""
    b, r, n = Bytes(tk, FINE, j, 0, 0, 12 * refined(P)), [], n.copy()
    for i, p in enumerate(I):
        u = int(gA(P, k[p]) - n[p])
        A = P.bB * u + P.bA * int(n[p])
        o = -1 if A < 0 else 1 if A >= P.bB * q else 0
        k1 = capped.Round(fine(P), A - o * P.bB * q, b[12 * i:12 * i + 12])
        if k1 is None:
            return False, None, None
        k1 += 16 * P.L * P.L1 * o
        r.append(k1 - P.L1 * int(k[p]))
        n[p] = gB(P, k1) - u
    return True, np.array(r), n


def passes(P, c): return c is not None and int((auto(c)[1:]**2).sum()) <= P.sq and int(Spec(c).max()) <= P.pk


def Fit(P, ctilde):
    """c' of a fit value, or None. SampleInBall reads 256 bytes at most."""
    b, c = fips.shake256(ctilde).read(256), [0] * 256
    signs, rest = num(b[:8]), iter(b[8:])
    for n, i in enumerate(range(256 - P.dsa.tau, 256)):
        x = next((x for x in rest if x <= i), None)
        if x is None:
            return None
        c[i] = c[x]
        c[x] = 1 - 2 * (signs >> n & 1)
    if c[0] != 1:
        return None
    c = np.array([0] + c[1:])
    return c if passes(P, c) else None


def Margin(P, I, c):
    """The product of line 5 of Admit as a pair, or None if an earlier line refuses."""
    S, m, dg, l, s = Spec(c).tolist(), P.m, [], P.dsa.l, len(P.scored)
    be1, beA, beW, beD = (ceil(P.chi * b * R, 2**19) for b, R in ((P.b1, P.R1), (P.bA, P.R2), (P.bW, P.R2), (P.bB - P.bA, P.R2)))
    y1, y0, yW = ([2**48 + a * 2**33 - be * x for x in S] for a, be in ((P.a1, be1), (P.a2, beA), (P.a2, beW)))
    if min(y1 + y0 + yW) <= 0:
        return None
    g = [ceil(2**24 * beD * x, y) for x, y in zip(S, y0)]
    if sum(g) >= 2**31:
        return None
    kr = 32 * (RE @ np.array(g))
    for places in split(np.array(I), m):
        part = Factor((2**60 - m * 2**36) * np.eye(m, dtype=np.int64) - kr[abs(places[:, None] - places)], m)
        if part is None:
            return None
        dg += part
    (v1, x1), (v0, x0), (vW, xW) = product(y1), product(y0), product(yW)
    v, x = product([v1] * l + [v0] * s + [vW] + dg)
    return v, x + l * x1 + s * x0 + xW


def Admit(P, I, c):
    R = Margin(P, I, c)
    return R is not None and R[0] * 2**R[1] >= P.fm * 2**(48 * 128 * (P.dsa.l + P.dsa.k) + 30 * refined(P) - P.fe)


def b_of(P, I):
    b = star(P, P.bW, P.bA)
    b[I] = P.bB
    return b


def E(P, I, W): return P.b1 * dot(W[:P.N1], W[:P.N1]) + dot(big(b_of(P, I)) * W[P.N1:], W[P.N1:])
def power(P, I, W, y, n): return 2**11 * P.den * (P.b1 * dot(y, W[:P.N1]) + dot(big(b_of(P, I)) * n, W[P.N1:])) + E(P, I, W) + 2**45 * P.lm * P.den**2
def reduced(P, e): return 2**20 * ceil(e, P.den**2)
def reach(P, R): return P.den * (isqrt(400 * R - 1) + 1)
def InRange(P, x): return abs(x[:P.N1]).max() <= reach(P, P.R1) and abs(x[P.N1:]).max() <= reach(P, P.R2)  # (E2)


# The samples of a key check

def Terms(P, b):
    signs, rest, d = num(b[:8]), iter(b[8:]), [0] * 255
    for n, i in enumerate(range(255 - P.terms, 255)):
        x = next((x for x in rest if x <= i), None)
        if x is None:
            return None
        d[i] = d[x]
        d[x] = 1 - 2 * (signs >> n & 1)
    return np.array([0] + d)


def Sample(P, key, label, s):
    """c' and the places of each scored row in the order of their draw, or None."""
    lb, s, I = H(b"part", [label, le(s >> 20, 8)]), s % 2**20, []
    c = next((c for r in range(256) if passes(P, c := Terms(P, F(key, AGAIN, 256 * s + r, lb)))), None)
    rest = iter(b"".join(F(key, CHECK, 3 * s + x, lb) for x in range(3)))
    for rho in P.scored:
        for i in range(256 - P.m, 256):
            x = next((x for x in rest if x <= i), None)
            if x is None:
                return None
            I.append(256 * rho + (i if 256 * rho + x in I else x))
    return None if c is None else (c, I)


def Hits(P, key, label, xs, samples):
    """The hits of each vector of xs, which count steps of 2^-10. A whole polynomial gives |c x|^2 from auto(c) and auto(x)."""
    l, levels = P.dsa.l, P.lv + P.dl * np.arange(len(P.counts))
    polys, hits = xs.reshape(len(xs), -1, 256), np.zeros((len(xs), len(levels)), np.int64)
    gram = np.array([[auto(f) for f in x] for x in polys])
    gram = [np.repeat([1, 2], [1, 127]) * part.sum(1) for part in (gram[:, :l], gram[:, l:l + 1], gram[:, l + 1:])]
    scored = [polys[:, l + rho].astype(float) for rho in P.scored]
    for s in samples:
        if (pair := Sample(P, key, label, s)) is None:
            hits += 1
            continue
        c, I = pair
        rows = np.concatenate([-c, c]).astype(float)[256 + np.array(I)[:, None] % 256 - np.arange(256)]
        WI = sum(((x @ C.T).astype(np.int64)**2).sum(1) for x, C in zip(scored, split(rows, P.m)))
        W1, W0, W2 = (big(part @ auto(c)) for part in gram)
        value = P.b1 * W1 + P.bW * W0 + P.bA * W2 + (P.bB - P.bA) * big(WI)
        assert s != samples[0] or value[0] == E(P, I, times(c, xs[0]))
        hits += (value - 1 >> 36).astype(np.int64)[:, None] >= levels  # value > 2^36 (lv + z dl)
    return hits


# The file and the offset. g holds the public values of a key: P, gid, rho, pk, t1 and t0.

def Install(g, file):
    require(len(file) == SIZE, "length of the file")
    mu, y = np.frombuffer(file[65536:225088], "<i2").astype(np.int64), np.frombuffer(file[225088:], np.uint8).astype(np.int64)
    y, ends = sgn(y[0::3] + 2**8 * y[1::3] + 2**16 * y[2::3], 24).reshape(513, 256), np.cumsum([0, *range(511, 319, -1)])
    return Record(gid=g.gid, fd=H(b"file", [g.gid, file]), Dual=unpack(file[:65536], 4).reshape(512, 256),
                  Mu=[mu[a:b] for a, b in zip(ends, ends[1:])], Y=y[:512], v0=y[512])


def Off(g, file, e, beta):
    P, b = g.P, e // 512
    w = (P.dW * beta + rotate(fips.ntt_inverse(matrix(P, g.rho)[0, 1]).flatten(), b) - 2**13 * g.t1[:256]) % q
    u = np.concatenate([Centre(file, w) + rotate(file.v0, e % 512), rotate(np.eye(1, 256, dtype=np.int64), b), np.zeros(P.N1 - 512, np.int64)])
    return u, (fips.times_a(matrix(P, g.rho), u) - 2**13 * g.t1) % q


def Hints0(P, beta, o): return int(Tri(isqrt(6 * (P.T * 2**40 // P.bW + 2**28)), G // 2 - abs(place((P.dW * beta + o[:256]) % (q - 1)))).sum())


def Rate(g, file, seed):
    """Both sums, the largest entry, the largest Hints0 of a trial and the verdict."""
    require(any(seed), "seed")
    P, first, second, largest, most = g.P, 0, 0, 0, 0
    for r in range(64):
        b = H(b"rate", [file.fd, seed, le(r, 1)], 2 + room(P.L0, 256))
        beta = Digits(b[2:], P.L0, 256)
        u, o = Off(g, file, b[0] + 256 * b[1], beta)
        first, second, largest = first + Hints0(P, beta, o), second + int(u[:256] @ u[:256]), max(largest, int(abs(u[:256]).max()))
        most = max(most, Hints0(P, beta, o))
    good = 0 < int(abs(file.v0).max()) <= 2**17 and largest < 2**18 and most <= 8 * 2**17 and first <= 64 * 4 * 2**17 and second <= 64 * 256 * 2**32
    return first, second, largest, most, int(good)


# 8. Public values of a session. v holds them: vw, sd, S and p, and later I, o, S1, mu, vws (the view vw*), sd1, p1 and p2.

def Low(g, l, sd):
    P = g.P
    cut, n = 64 + room(P.L0, 256 * P.K), P.N2 - 256
    b = H(b"low", [g.gid, le(l, 2), sd], cut + room(P.L, n * P.K))
    return b[:64], np.hstack([Digits(b[64:cut], P.L0, 256 * P.K).reshape(-1, 256), Digits(b[cut:], P.L, n * P.K).reshape(-1, n)])


def High(g, l, sd):
    P = g.P
    top, n = 64 + P.N2 // 2 * P.K, refined(P)
    b = H(b"high", [g.gid, le(l, 2), sd], top + room(P.L2, n * P.K))
    return b[:64], unpack(b[64:top], 4).reshape(P.K, P.N2), Digits(b[top:], P.L2, n * P.K).reshape(P.K, n)


def Places(g, file, v, j, e):
    """I_j or None, u and o."""
    P, I, low = g.P, [], v.S[j] - sum(p[j] for p in v.p)
    u, o = Off(g, file, e, low[:256] % P.L0)
    b = (low + (o + P.dA // 2) // P.dA)[256:] % P.L
    if score(P, b).sum() > P.S0:  # (C4)
        return None, u, o
    key = unpack(H(b"order", [v.vw, b"".join(v.sd), le(j, 2)], 1024 * len(P.scored)), 32)
    for rho, rank in zip(P.scored, split(2**32 * gain(P, b) - key, 256)):
        order = np.argsort(-rank, kind="stable")
        if rank[order[P.m - 1]] == rank[order[P.m]]:
            return None, u, o
        I += sorted(256 * rho + int(x) for x in order[:P.m])
    return I, u, o


def Point(P, v, j):
    """Line 1 of Pick."""
    k, r = (v.S[j] - sum(p[j] + Ls(P) * p1[j] for p, p1 in zip(v.p, v.p1))) % (16 * Ls(P)), np.zeros(P.N2, np.int64)
    r[v.I[j]] = (v.S1[j] - sum(p2[j] for p2 in v.p2) + P.L2 // 2) % P.L2 - P.L2 // 2
    return (star(P, P.dW, P.dA) * k + P.dB * r + v.o[j]) % (q - 1)


@cache
def Moves(count): return sorted((s for size in range(6) for s in combinations(range(16), size)), key=lambda s: (sum(s) + 3 * len(s), s))[:count]


def Candidates(g, mu, I, a, known={}):
    """Lines 2 to 5 of Pick: a list of (score, n, w1, ctilde, c'). All signers run this on the same values, so results are kept."""
    name = g.P, g.P.ng, g.P.nl, mu, tuple(I), a.tobytes(), g.t0.tobytes()
    if name in known:
        return known[name]
    P, x, found = g.P, place(a), known.setdefault(name, [])
    w1, up, near = (a + G // 2 - 1) // G % 16, np.where(x > 0, 1, -1), sorted(I, key=lambda p: (-abs(2 * x[p] - 1), p))[:16]
    width = np.array([isqrt(6 * P.T * 2**40 // int(b)) for b in b_of(P, I)])
    for n, ranks in enumerate(Moves(P.nl)):
        moved = np.zeros(P.N2, np.int64)
        moved[[near[i] for i in ranks]] = 1
        w1n = (w1 + moved * up) % 16
        ctilde = fips.shake256(mu + fips.w1_encode(w1n)).read(P.dsa.ctilde)
        if (c := Fit(P, ctilde)) is not None:
            found.append((int(Tri(width, G // 2 - abs(x + times(c, g.t0) - G * up * moved)).sum()), n, w1n, ctilde, c))
            if len(found) == P.ng:
                break
    return found


def Choose(P, found, U): return sorted(found, key=lambda x: x[:2])[U % P.nk][2:] if len(found) == P.ng else None  # line 6


def Pick(g, v, j):
    """w1, ctilde and c' of the pick, or None."""
    return Choose(g.P, Candidates(g, v.mu, v.I[j], Point(g.P, v, j)), num(H(b"pick", [v.vws, b"".join(v.sd1), le(j, 2)])))


def Echo(request, x=b""): return H(b"echo", [request, x], 16)
def Wait(request): return H(b"wait", [request], 16)
def Tag(key, i, l, vw): return F(key, TAGS, 0, H(b"tag", [vw, le(i, 2), le(l, 2)]))[:32]


def Mask(P, key, lb):
    """Values modulo 2^20, or on small groups the first values below p', or None if these are too few."""
    if P.kind == PIECES:
        return unpack(b"".join(F(key, MASKS, x, lb) for x in range(ceil(5 * P.N1 // 2, 136)))[:5 * P.N1 // 2], 20)
    x = unpack(b"".join(F(key, MASKS, x, lb) for x in range(34)) + b"\0", 20)[:1849]
    return x[x < PP][:P.N1] if (x < PP).sum() >= P.N1 else None
