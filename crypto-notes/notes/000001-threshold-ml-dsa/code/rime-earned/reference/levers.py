"""Two counts with a centred row: the functions of sections 2 to 6 and 8 of specs/rime-capped-levers.md, by their letters.
It branches on secrets, takes no care for time and erases nothing. The reference for a fixed set gives what the text leaves as it is."""
import sys
from bisect import bisect_right
from itertools import accumulate, chain
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[3] / "specs" / "reference" / "rime-capped"))
import capped
from capped import *
from core import Abort, Reader, big, centred, dot, phase

AGAIN, SIZE, SCORED = 19, 619072, range(1, 6)


# 2. Conventions

def H(tag, parts, size=64): return capped.H(tag, parts, size)  # that of the file in use
def star(row0, scored): return np.repeat([row0, scored], [256, 1280])  # one value on row 0, and another on the scored rows
def Ls(P): return star(P.L0, P.L)
def EncA(P, v): return pack(v // Ls(P), 4) + Enc(v[:256] % P.L0, P.L0) + Enc(v[256:] % P.L, P.L)
def DecA(P, r): return Ls(P) * unpack(r.take(768), 4) + np.concatenate([Dec(r, P.L0, 256), Dec(r, P.L, 1280)])
def DecB(P, r): return Dec(r, P.L2, 5 * P.m)
def lenA(P): return 768 + enc_size(P.L0, 256) + enc_size(P.L, 1280)
def lenB(P): return enc_size(P.L2, 5 * P.m)


# 4. Nonces

@cache
def third(P): return grid(16 * P.L0, P.dW, 1, P.hW, P.cW, P.bW * 2**113, 27)
def point(P, k): return k * star(P.dW, P.dA) + k // (16 * Ls(P))  # gW on row 0, and gA elsewhere


def Round(g, A, coin):
    """The weights read A through s, cu and cd alone, so their sums are kept."""
    k0, known = min(A // g.D, g.N - 1), g.__dict__.setdefault("known", {})
    at = A - k0 * g.D, min(g.N - 1 - k0, g.h), min(k0 + 1, g.h)
    if at not in known:
        known[at] = list(accumulate(Weights(g, A)[1]))
    x = bisect_right(known[at], num(coin))
    return None if x == 2 * g.h else k0 - x if x < g.h else k0 + 1 + x - g.h


@cache
def Nonce(P, rho, tk, j):
    for r in range(1024):
        y, k = First(P, Bytes(tk, FIRST, j, r, 0, first_size(P))), []
        if y is None:
            continue
        u = fips.times_a(fips.expand_a(65, rho), y)
        for s, row in enumerate(split(u.tolist(), 256)):
            b, g = Bytes(tk, COARSE, j, r, s, 3072), coarse(P) if s else third(P)
            for i, A in enumerate(row):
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
    b, r, n = Bytes(tk, FINE, j, 0, 0, 60 * P.m), [], n.copy()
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


# 5. Challenges, tests and the key check. c stands for c', and I is the rising list of 5 m places.
# auto, Spec and Factor are those of the first file, in quicker forms.

RE, IM = COS[ANGLE % 512], COS[(ANGLE + 384) % 512]


def auto(x): return np.correlate(np.concatenate([x, -x[:127]]), x, "valid")
def Spec(c): return (((abs(c[c != 0] @ RE[c != 0]) + 49)**2 + (abs(c[c != 0] @ IM[c != 0]) + 49)**2) >> 40) + 1
def passes(c): return c is not None and int((auto(c)[1:]**2).sum()) <= 2048 and int(Spec(c).max()) <= 256 * PEAK


def Fit(ctilde):
    """c' of a fit value, or None."""
    c = Ball(ctilde)
    if c is None or c[0] != 1:
        return None
    c[0] = 0
    return c if passes(c) else None


def Factor(A, n):
    """Column by column. The entries of L are the same in each order, and so is the verdict."""
    L, norm = np.zeros((n, n), np.int64), np.zeros(n, np.int64)
    for j in range(n):
        if int(A[j, j]) - int(norm[j]) < 2**40:
            return None
        L[j, j] = isqrt(int(A[j, j]) - int(norm[j]))
        x = A[j + 1:, j] - L[j + 1:, :j] @ L[j, :j]
        x = np.sign(x) * (abs(x) // L[j, j])
        if (abs(x) > 2**30).any():
            return None
        L[j + 1:, j], norm[j + 1:] = x, norm[j + 1:] + x * x
        if (norm > 2**60).any():
            return None
    return L.diagonal().tolist()


def Margin(P, I, c):
    """The product of line 5 of Admit as a pair, or None if an earlier line refuses. The second file gives R1 and R2 as X1 and X2."""
    S, m, dg = Spec(c).tolist(), P.m, []
    be1, beA, beW, beD = (ceil(P.chi * f**2 * b * X, 2**39) for f, b, X in
                          ((P.f1, P.b1, P.X1), (P.f2, P.bA, P.X2), (P.f2, P.bW, P.X2), (P.f2, P.bB - P.bA, P.X2)))
    y1, y0, yW = ([2**48 + a * 2**33 - be * s for s in S] for a, be in ((P.a1, be1), (P.a2, beA), (P.a2, beW)))
    if min(y1 + y0 + yW) <= 0:
        return None
    g = [ceil(2**24 * beD * s, y) for s, y in zip(S, y0)]
    if sum(g) >= 2**31:
        return None
    kr = 32 * (RE @ np.array(g))
    for places in split(np.array(I), m):
        part = Factor((2**60 - m * 2**36) * np.eye(m, dtype=np.int64) - kr[abs(places[:, None] - places)], m)
        if part is None:
            return None
        dg += part
    (v1, x1), (v0, x0), (vW, xW) = product(y1), product(y0), product(yW)
    v, x = product([v1] * 5 + [v0] * 5 + [vW] + dg)
    return v, x + 5 * x1 + 5 * x0 + xW


def Admit(P, I, c):
    R = Margin(P, I, c)
    return R is not None and R[0] * 2**R[1] >= P.fm * 2**(48 * 1408 + 150 * P.m - P.fe)


def b_of(P, I):
    b = star(P.bW, P.bA)
    b[I] = P.bB
    return b


def E(P, I, W): return P.f1**2 * P.b1 * dot(W[:N1], W[:N1]) + P.f2**2 * dot(big(b_of(P, I)) * W[N1:], W[N1:])


def exponent(P, I, W, y, n, den=1):
    """e of the first file at den = 1, and e' of the second."""
    return 2**21 * den * (P.f1 * P.b1 * dot(y, W[:N1]) + P.f2 * dot(big(b_of(P, I)) * n, W[N1:])) + E(P, I, W) + 2**65 * P.lm * den**2


def Terms(b):
    signs, rest, d = num(b[:6]), iter(b[6:]), [0] * 255
    for i in range(207, 255):
        x = next((x for x in rest if x <= i), None)
        if x is None:
            return None
        d[i] = d[x]
        d[x] = 1 - 2 * (signs >> i - 207 & 1)
    return np.array([0] + d)


def tries(key, s, label): return chain([F(key, CHECK, 3 * s, label)], (F(key, AGAIN, 16 * s + r, label) for r in range(1, 16)))
def Passing(blocks): return next((c for c in map(Terms, blocks) if passes(c)), None)  # line a


def Sets(m, key, s, label):
    """Line b: the places of each scored row in the order of their draw, or None."""
    rest, I = iter(F(key, CHECK, 3 * s + 1, label) + F(key, CHECK, 3 * s + 2, label)), []
    for rho in SCORED:
        for i in range(256 - m, 256):
            x = next((x for x in rest if x <= i), None)
            if x is None:
                return None
            I.append(256 * rho + (i if 256 * rho + x in I else x))
    return I


def Hits(P, key, label, xs, samples, first=0):
    """Line c from sample first on, for each vector of xs. A whole polynomial gives |c x|^2 from auto(c) and auto(x), and the first sample tests this."""
    polys, levels = xs.reshape(len(xs), 11, 256), P.lv + P.dl * np.arange(len(P.counts))
    gram, hits = np.array([[auto(f) for f in x] for x in polys]), np.zeros((len(xs), len(levels)), np.int64)
    gram = [np.repeat([1, 2], [1, 127]) * part.sum(1) for part in (gram[:, :5], gram[:, 5:6], gram[:, 6:])]
    scored = [polys[:, 5 + rho].astype(float) for rho in SCORED]
    for s in range(first, first + samples):
        c, I = Passing(tries(key, s, label)), Sets(P.m, key, s, label)
        if c is None or I is None:
            hits += 1
            continue
        rows = np.concatenate([-c, c]).astype(float)[256 + np.array(I)[:, None] % 256 - np.arange(256)]
        WI = sum(((x @ C.T).astype(np.int64)**2).sum(1) for x, C in zip(scored, split(rows, P.m)))
        W1, W0, W2 = (big(part @ auto(c)) for part in gram)
        value = P.f1**2 * P.b1 * W1 + P.f2**2 * (P.bW * W0 + P.bA * W2 + (P.bB - P.bA) * big(WI))
        assert s > first or value[0] == E(P, I, times(c, xs[0]))
        hits += (value - 1 >> 56).astype(np.int64)[:, None] >= levels  # value > 2^56 (lv + z dl)
    return hits


# 6. The file and the offset. g holds the public values of a key: P, gid, rho, t1 and t0.

def sgn(x, n): return (x + 2**(n - 1)) % 2**n - 2**(n - 1)


def Install(g, file):
    require(len(file) == SIZE, "length of the file")
    mu, y = np.frombuffer(file[65536:225088], "<i2").astype(np.int64), np.frombuffer(file[225088:], np.uint8).astype(np.int64)
    y, ends = sgn(y[0::3] + 2**8 * y[1::3] + 2**16 * y[2::3], 24).reshape(513, 256), list(accumulate(range(511, 319, -1), initial=0))
    return Record(gid=g.gid, fd=H(b"file", [g.gid, file]), Dual=unpack(file[:65536], 4).reshape(512, 256),
                  Mu=[mu[a:b] for a, b in zip(ends, ends[1:])], Y=y[:512], v0=y[512])


def Centre(file, w):
    g = (file.Dual @ ((phase(w) + 128 >> 8) % 16) + 8) % 16 - 8
    for j in range(191, -1, -1):
        a = sgn(512 * int(g[j]) + int(file.Mu[j] @ g[j + 1:]) + 4096, 32)
        g[j] = sgn(int(g[j]) - 16 * (a >> 13), 16)
    return sgn(g @ file.Y, 24) >> 4


@cache
def column(rho, s): return fips.ntt_inverse(fips.expand_a(65, rho)[:, s])


def Off(g, file, e, beta):
    b = e // 512
    w = (g.P.dW * beta + rotate(column(g.rho, 1)[:256], b) - 2**13 * g.t1[:256]) % q
    u = np.concatenate([Centre(file, w) + rotate(file.v0, e % 512), rotate(np.eye(1, 256, dtype=np.int64), b), np.zeros(768, np.int64)])
    return u, (fips.times_a(fips.expand_a(65, g.rho), u) - 2**13 * g.t1) % q


def place(a): return (a + G // 2 - 1) % G - (G // 2 - 1)  # the centred place


def Hints0(g, beta, o):
    P = g.P
    return int(Tri(isqrt(6 * (P.T * 2**40 // P.bW + 2**28)), G // 2 - abs(place((P.dW * beta + o[:256]) % (q - 1)))).sum())


def RateSums(g, file, seed):
    """Both sums, the largest entry and the largest Hints0 of a trial."""
    require(any(seed), "seed")
    P, first, second, largest, most = g.P, 0, 0, 0, 0
    for r in range(64):
        b = H(b"rate", [file.fd, seed, le(r, 1)], 2 + room(P.L0, 256))
        beta = Digits(b[2:], P.L0, 256)
        u, o = Off(g, file, b[0] + 256 * b[1], beta)
        first, second, largest = first + Hints0(g, beta, o), second + int(u[:256] @ u[:256]), max(largest, int(abs(u[:256]).max()))
        most = max(most, Hints0(g, beta, o))
    return first, second, largest, most


def Rate(g, file, seed):
    """True or False. If the seed is zero or Digits fails, Abort stands for no verdict."""
    first, second, largest, most = RateSums(g, file, seed)
    return 0 < int(abs(file.v0).max()) <= 2**17 and largest < 2**18 and most <= 8 * 2**17 and first <= 64 * 4 * 2**17 and second <= 64 * 256 * 2**32


# 8. Public values of a session. v holds them: vw, sd, S and p, and later I, o, S1, mu, vws (the view vw*), sd1, p1 and p2.

def Low(g, l, sd):
    P = g.P
    cut = 64 + room(P.L0, 256 * P.K)
    b = H(b"low", [g.gid, le(l, 2), sd], cut + room(P.L, 1280 * P.K))
    return b[:64], np.hstack([Digits(b[64:cut], P.L0, 256 * P.K).reshape(-1, 256), Digits(b[cut:], P.L, 1280 * P.K).reshape(-1, 1280)])


def High(g, l, sd):
    K, n = g.P.K, 5 * g.P.m
    b = H(b"high", [g.gid, le(l, 2), sd], 64 + 768 * K + room(g.P.L2, n * K))
    return b[:64], unpack(b[64:64 + 768 * K], 4).reshape(K, N2), Digits(b[64 + 768 * K:], g.P.L2, n * K).reshape(K, n)


def Places(g, file, v, j, e):
    """I_j or None, u and o."""
    P, I, low = g.P, [], v.S[j] - sum(p[j] for p in v.p)
    u, o = Off(g, file, e, low[:256] % P.L0)
    b = (low + (o + P.dA // 2) // P.dA)[256:] % P.L
    if score(P, b).sum() > P.S0:  # (C4)
        return None, u, o
    key = unpack(H(b"order", [v.vw, b"".join(v.sd), le(j, 2)], 5120), 32)
    for rho, rank in zip(SCORED, split(2**32 * gain(P, b) - key, 256)):
        order = np.argsort(-rank, kind="stable")
        if rank[order[P.m - 1]] == rank[order[P.m]]:
            return None, u, o
        I += sorted(256 * rho + int(x) for x in order[:P.m])
    return I, u, o


def Tri(w, d):
    s = np.minimum(np.maximum(w - d, 0), 2 * w) * (2**40 // w) >> 32
    return np.where(s <= 256, s**2, 2**17 - (512 - s)**2)


def Point(P, v, j):
    """Line 1 of Pick."""
    k, r = (v.S[j] - sum(p[j] + Ls(P) * p1[j] for p, p1 in zip(v.p, v.p1))) % (16 * Ls(P)), np.zeros(N2, np.int64)
    r[v.I[j]] = (v.S1[j] - sum(p2[j] for p2 in v.p2) + P.L2 // 2) % P.L2 - P.L2 // 2
    return (star(P.dW, P.dA) * k + P.dB * r + v.o[j]) % (q - 1)


def Near(I, x): return sorted(I, key=lambda p: (-abs(2 * x[p] - 1), p))[:8]


def Candidates(g, mu, I, a, known={}):
    """Lines 2 to 5 of Pick: a list of (score, n, w1, ctilde, c'). All signers run this on the same values, so results are kept."""
    name = g.P, g.P.ng, mu, tuple(I), a.tobytes(), g.t0.tobytes()
    if name in known:
        return known[name]
    P, x, found = g.P, place(a), known.setdefault(name, [])
    w1, up, near = (a + G // 2 - 1) // G % 16, np.where(x > 0, 1, -1), Near(I, x)
    width = np.array([isqrt(6 * P.T * 2**40 // int(b)) for b in b_of(P, I)])
    for n in range(256):
        moved = np.zeros(N2, np.int64)
        moved[[p for i, p in enumerate(near) if n >> i & 1]] = 1
        w1n = (w1 + moved * up) % 16
        ctilde = fips.shake256(mu + fips.w1_encode(w1n)).read(48)
        if (c := Fit(ctilde)) is not None:
            found.append((int(Tri(width, G // 2 - abs(x + times(c, g.t0) - G * up * moved)).sum()), n, w1n, ctilde, c))
            if len(found) == P.ng:
                break
    return found


def Choose(P, found, U): return sorted(found, key=lambda x: x[:2])[U % P.nk][2:] if len(found) == P.ng else None  # line 6


def Pick(g, v, j):
    """w1, ctilde and c' of the pick, or None."""
    return Choose(g.P, Candidates(g, v.mu, v.I[j], Point(g.P, v, j)), num(H(b"pick", [v.vws, b"".join(v.sd1), le(j, 2)])))


def Echo(request, x=b""): return H(b"echo", [request, x], 16)
