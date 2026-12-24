"""Rime under two counts: the functions of sections 2, 4, 5 and 8 of specs/rime-capped.md, by their letters.
It branches on secrets, takes no care for time and erases nothing. Rime's reference gives the standard functions."""
import sys
from functools import cache
from math import cos, factorial, isqrt, pi
from pathlib import Path

import numpy as np
from Cryptodome.Hash import cSHAKE256

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "code" / "rime" / "reference"))
import fips
from core import F, Record, conj, framed, ladder, le, num, require, rotate, split, table, times
from fips import pack, q, unpack

G, N1, N2, PEAK, TOKEN, CHECK = 523776, 1280, 1536, 490, 15, 16
FIRST, COARSE, FINE, COIN = 1, 2, 3, 4


# 2. Conventions

def HR(tag, parts, size=64): return framed(b"rime/capped-65/" + tag, parts, size)
def H(tag, parts, size=64): return cSHAKE256.new(b"".join(le(len(x), 8) + x for x in parts), b"rime-capped/" + tag).read(size)
def Bytes(tk, use, j, r, s, size): return H(b"draw", [tk, le(use, 1), le(j, 2), le(r, 2), le(s, 1)], size)
def ceil(a, b): return -(-a // b)
def quot(a, b): return a // b if a >= 0 else -(-a // b)  # for b > 0
def most(M): return 256 // M * M
def room(M, n): return 256 * n // most(M) + 8 * isqrt(n) + 64
def bits(M, g): return (M**g - 1).bit_length()
def image(rho, x): return (fips.times_a(fips.expand_a(65, rho), x[:N1]) + x[N1:]) % q


def Digits(b, M, n):
    x = np.frombuffer(b, np.uint8).astype(np.int64)
    x = x[x < most(M)]
    require(len(b) == room(M, n) and len(x) >= n, "too few digits")
    return x[:n] % M


@cache
def group(M):
    best = 1
    for g in range(2, 65):
        if M**g <= 2**64 and bits(M, g) * best < bits(M, best) * g:
            best = g
    return best


def Enc(v, M):
    out = at = 0
    for part in split([int(x) for x in v], group(M)):
        out, at = out | sum(x * M**i for i, x in enumerate(part)) << at, at + bits(M, len(part))
    return le(out, ceil(at, 8))


def enc_size(M, n): return ceil(n // group(M) * bits(M, group(M)) + bits(M, n % group(M)), 8)


def Dec(r, M, n):
    x, out = r.number(enc_size(M, n)), []
    while len(out) < n:
        g = min(group(M), n - len(out))
        part, x = x % 2**bits(M, g), x >> bits(M, g)
        require(part < M**g, "a group is too large")
        out += [part // M**i % M for i in range(g)]
    require(x == 0, "a fill bit is set")
    return np.array(out, np.int64)


def EncA(P, v): return pack(v // P.L, 4) + Enc(v % P.L, P.L)
def EncB(P, v): return Enc(v, P.L2)
def DecA(P, r): return P.L * unpack(r.take(768), 4) + Dec(r, P.L, N2)
def DecB(P, r): return Dec(r, P.L2, 6 * P.m)
def lenA(P): return 768 + enc_size(P.L, N2)


# 4. Samplers

ONE, LOW = 2**127, 2**64 - 1
INV = [ONE // factorial(k) for k in range(16)]


def mul(a, b): return 2 * (a >> 64) * (b >> 64) + ((a >> 64) * (b & LOW) >> 63) + ((a & LOW) * (b >> 64) >> 63)


def Exp(x, s, n):
    x2, ev, od = mul(x, x), INV[2 * n], INV[2 * n + 1]
    for k in range(n - 1, -1, -1):
        ev, od = INV[2 * k] + mul(ev, x2), INV[2 * k + 1] + mul(od, x2)
    od = mul(od, x)
    p, m = ev + od, ev - od
    for _ in range(s):
        p, m = mul(p, p), mul(m, m)
    return p, m


def grid(N, D, e, h, c, KAP, sh):
    def scale(X): return X * KAP >> sh
    gam, lam = Exp(scale(D**2) >> 4, 5, 7)[1], Exp(scale(2 * e * D), 0, 7)[1]
    return Record(N=N, D=D, e=e, h=h, scale=scale, gam=gam, lam=lam, c0=mul(c * 2**63, Exp(scale(D**2) >> 6, 4, 7)[1]))


@cache
def coarse(P): return grid(16 * P.L, P.dA, 1, P.hA, P.cA, P.bA * 2**113, 27)
@cache
def fine(P): return grid(16 * P.L * P.L1, P.bB * P.dB, P.bB, P.hB, P.cB, 2**141 // (P.bB - P.bA), 55)


def Weights(g, A):
    """Lines 1 to 5 of Round: k0 and the 2 h weights."""
    N, D, e, h, gam, lam = g.N, g.D, g.e, g.h, g.gam, g.lam

    def Signed(X, r, s, n): return Exp(g.scale(abs(X)) >> r, s, n)[::-1 if X < 0 else 1]

    def Side(w, a, cx):
        out = []
        if cx == 0:
            w, a = mul(w, Tm), mul(a, lam)
        if cx == 1:
            a = mul(a, Tm)
        for i in range(h):
            out.append(w >> 31)
            w, a = mul(w, a), mul(a, g1 if cx == i + 2 else g2 if cx == i + 1 else gam)
        return out

    assert 0 <= A < N * D + e
    k0 = min(A // D, N - 1)
    s = A - k0 * D
    t = 2 * s - D
    (p, m), w = Signed(D * t, 5, 4, 5), mul(g.c0, Exp(g.scale(t**2) >> 6, 4, 4)[1])
    cu, cd = min(N - 1 - k0, h), min(k0 + 1, h)
    Y = D - s + cu * D if cu < h else s + cd * D
    Tp, Tm = Signed(e * (2 * Y + e), 0, 0, 3)
    g1, g2 = mul(gam, Tm), mul(mul(gam, lam), Tp)
    assert max(p, m, Tp, Tm) < 2**128
    return k0, Side(mul(w, m), mul(mul(gam, m), m), cd) + Side(mul(w, p), mul(mul(gam, p), p), cu)


def Round(g, A, coin):
    """The index of a grid point, or None."""
    (k0, W), U = Weights(g, int(A)), num(coin)
    x = sum(sum(W[:i + 1]) <= U for i in range(2 * g.h))
    return None if x == 2 * g.h else k0 - x if x < g.h else k0 + 1 + x - g.h


def levels(P): return [l for l, count in enumerate(ladder(2**40, P.b1)) for _ in range(count)]
def first_size(P): return 8 * (1137 + 20 * len(levels(P)))


def First(P, b):
    (thr, alias), lv, J, y = table(2**40, P.b1), levels(P), len(ladder(2**40, P.b1)), [0] * N1
    words = np.unpackbits(np.frombuffer(b, np.uint8), bitorder="little").reshape(-1, 64)
    for i in range(64):
        bit, ties = words[:, i].tolist(), 0
        X = num(np.packbits(words[:, i], bitorder="little").tobytes())
        for p in range(20):
            idx, hi = (sum(bit[at + p + 20 * r] << r for r in range(n)) for at, n in ((0, 8), (180, 36)))
            lo = ((X >> 900) ^ (X >> 960 + p) ^ (X >> 1039 + 2 * p)) % 2**60
            size = idx if hi * 2**60 + lo < thr[idx] else alias[idx]
            fair = sum(bit[1137 + p + 20 * r] << l for r, l in enumerate(lv)) - sum(2**l for l in lv) // 2
            y[64 * p + i], ties = 2**J * size * (1 - 2 * bit[160 + p]) + fair, ties + (hi == thr[idx] >> 60)
        if ties >= 4:
            return None
    return np.array(y, np.int64)


def gA(P, k): return k * P.dA + k // (16 * P.L)
def gB(P, k): return k * P.dB + k // (16 * P.L * P.L1)


def Nonce(P, rho, tk, j):
    for r in range(1024):
        y, k = First(P, Bytes(tk, FIRST, j, r, 0, first_size(P))), []
        if y is None:
            continue
        u = fips.times_a(fips.expand_a(65, rho), y)
        for s in range(6):
            b = Bytes(tk, COARSE, j, r, s, 3072)
            k += [Round(coarse(P), u[256 * s + i], b[12 * i:12 * i + 12]) for i in range(256)]
            if None in k:
                break
        else:
            return y, np.array(k), gA(P, np.array(k)) - u
    require(False, "no nonce")


def Finer(P, tk, j, k, n, I):
    """keep, r and the new n."""
    b, r, n = Bytes(tk, FINE, j, 0, 0, 72 * P.m), [], n.copy()
    for i, p in enumerate(I):
        u = int(gA(P, k[p]) - n[p])
        A = P.bB * u + P.bA * int(n[p])
        o = -1 if A < 0 else 1 if A >= P.bB * q else 0
        k1 = Round(fine(P), A - o * P.bB * q, b[12 * i:12 * i + 12])
        if k1 is None:
            return False, None, None
        k1 += 16 * P.L * P.L1 * o
        r.append(k1 - P.L1 * int(k[p]))
        n[p] = gB(P, k1) - u
    return True, np.array(r), n


# 5. Challenges, admission and the test. A set I of places is the rising list of its 6 m numbers.

COS = np.array([round(2**24 * cos(pi * m / 256)) for m in range(512)], np.int64)
ANGLE = np.outer(np.arange(256), 2 * np.arange(128) + 1)


def Ball(ctilde):
    """SampleInBall on at most 256 bytes, or None if they run out."""
    b, n = fips.shake256(ctilde).read(256), 0
    for x in b[8:]:
        n += n < 49 and x <= 207 + n
    return fips.sample_in_ball(65, ctilde) if n == 49 else None


def auto(c): return times(c, conj(c))[:128]
def Spec(c): return (((abs(c @ COS[ANGLE % 512]) + 49)**2 + (abs(c @ COS[(ANGLE + 384) % 512]) + 49)**2) >> 40) + 1
def passes(c): return c is not None and int((auto(c)[1:]**2).sum()) <= 2048 and int(Spec(c).max()) <= 256 * PEAK


def Factor(A, n):
    """The diagonal, or None. The tests keep each inner product within 2^60."""
    L = np.zeros((n, n), np.int64)
    for i in range(n):
        norm = 0
        for j in range(i):
            x = quot(int(A[i][j]) - int(L[i, :j] @ L[j, :j]), int(L[j, j]))
            norm += x * x
            if abs(x) > 2**30 or norm > 2**60:
                return None
            L[i, j] = x
        if int(A[i][i]) - norm < 2**40:
            return None
        L[i, i] = isqrt(int(A[i][i]) - norm)
    return L.diagonal().tolist()


def product(values, v=2**62, x=-62):
    for y in values:
        shift = (v * y).bit_length() - 63
        v, x = v * y >> shift, x + shift
    return v, x


def Margin(P, I, c):
    """The product of line 5 of Admit as a pair, or None if an earlier line refuses."""
    S, m, dg = Spec(c).tolist(), P.m, []
    be1, beA, beD = (ceil(P.chi * f**2 * b * X, 2**39) for f, b, X in
                     ((P.f1, P.b1, P.X1), (P.f2, P.bA, P.X2), (P.f2, P.bB - P.bA, P.X2)))
    y1, y0 = [2**48 + P.a1 * 2**33 - be1 * s for s in S], [2**48 + P.a2 * 2**33 - beA * s for s in S]
    if min(y1 + y0) <= 0:
        return None
    g = [ceil(2**24 * beD * s, y) for s, y in zip(S, y0)]
    if sum(g) >= 2**31:
        return None
    kr = 32 * (COS[ANGLE % 512] @ np.array(g))
    for places in split(np.array(I), m):
        part = Factor((2**60 - m * 2**36) * np.eye(m, dtype=np.int64) - kr[abs(places[:, None] - places)], m)
        if part is None:
            return None
        dg += part
    (v1, x1), (v0, x0) = product(y1), product(y0)
    v, x = product([v1] * 5 + [v0] * 6 + dg)
    return v, x + 5 * x1 + 6 * x0


def Admit(P, I, c):
    R, x = Margin(P, I, c), 48 * 1408 + 180 * P.m - P.fe
    return R is not None and R[0] * 2**R[1] >= P.fm * 2**x


def weighted(P, I, a, b):
    """The sum over places of b[p] a[p] b[p], in the letters of the text."""
    return P.bA * int(a @ b) + (P.bB - P.bA) * int(a[I] @ b[I])


def E(P, I, W): return P.f1**2 * P.b1 * int(W[:N1] @ W[:N1]) + P.f2**2 * weighted(P, I, W[N1:], W[N1:])
def e(P, I, W, y, n): return 2**21 * (P.f1 * P.b1 * int(y @ W[:N1]) + P.f2 * weighted(P, I, n, W[N1:])) + E(P, I, W) + 2**65 * P.lm
def Accept(e, coin): return e <= 0 or e < 2**87 and num(coin) < max((Exp(2**35 * e, 11, 7)[1] >> 31) - 2**24, 0)


# 8. Public values of a session

def Low(g, l, sd):
    b = H(b"low", [g.gid, le(l, 2), sd], 64 + room(g.P.L, N2 * g.P.K))
    return b[:64], Digits(b[64:], g.P.L, N2 * g.P.K).reshape(-1, N2)


def High(g, l, sd):
    K, n = g.P.K, 6 * g.P.m
    b = H(b"high", [g.gid, le(l, 2), sd], 64 + 768 * K + room(g.P.L2, n * K))
    return b[:64], unpack(b[64:64 + 768 * K], 4).reshape(K, N2), Digits(b[64 + 768 * K:], g.P.L2, n * K).reshape(K, n)


def Offset(g, e):
    A0, A1 = (fips.ntt_inverse(fips.expand_a(65, g.rho)[:, s]) for s in (0, 1))
    u = np.concatenate([rotate(np.eye(1, 256, dtype=np.int64), x) for x in (e % 512, e // 512)] + [np.zeros(768, np.int64)])
    return u, (rotate(A0, e % 512) + rotate(A1, e // 512)) % q


def gain(P, b): return np.minimum(b, P.L - b)
def score(P, b): return np.minimum(np.maximum(gain(P, b) - P.d0, 0)**3, P.cap)


def Places(g, v, j, e):
    """v holds the public values of the session: vw, sd, S, p, and later S1, p1, p2, e, I and mu."""
    P, I = g.P, []
    b = (v.S[j] - sum(p[j] for p in v.p) + (Offset(g, e)[1] + P.dA // 2) // P.dA) % P.L
    if score(P, b).sum() > P.S0:  # (C4)
        return None
    key = unpack(H(b"order", [v.vw, b"".join(v.sd), le(j, 2)], 6144), 32)
    for rho, rank in enumerate(split(2**32 * gain(P, b) - key, 256)):
        order = np.argsort(-rank, kind="stable")
        if rank[order[P.m - 1]] == rank[order[P.m]]:
            return None
        I += sorted(256 * rho + int(x) for x in order[:P.m])
    return I


def Challenge(g, v, j):
    P, r = g.P, np.zeros(N2, np.int64)
    k = (v.S[j] - sum(p[j] + P.L * p1[j] for p, p1 in zip(v.p, v.p1))) % (16 * P.L)
    r[v.I[j]] = (v.S1[j] - sum(p2[j] for p2 in v.p2) + P.L2 // 2) % P.L2 - P.L2 // 2
    w1 = ((P.dA * k + P.dB * r + Offset(g, v.e[j])[1]) % (q - 1) + G // 2 - 1) // G % 16
    ctilde = fips.shake256(v.mu + fips.w1_encode(w1)).read(48)
    return w1, ctilde, Ball(ctilde)
