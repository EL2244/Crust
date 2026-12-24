"""The best of several cuts, in the clear at ML-DSA-65's sizes. Signatures are checked by the stock verifier of pyca/cryptography.

Run:  python3 best-cut.py [attempts]      whole attempts, the gate list, and the controls (about eight minutes on 12 cores)
"""
import hashlib, itertools, math, sys
from multiprocessing import Pool
import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

Q, K, L, N2, BETA, G1, G2, VAR = 8380417, 6, 5, 1536, 196, 2**19, 261888, 20 / 3
G, g, Y0, V0, SLACK = 2**17, 2**13, 523776, 261888, 128
ZETA = np.array([pow(1753, int(f"{i:08b}"[::-1], 2), Q) for i in range(256)])

def ntt(w):
    w, m, ln = w.copy() % Q, 0, 128
    while ln:
        v = w.reshape(*w.shape[:-1], -1, 2, ln); k = v.shape[-3]; z = ZETA[m + 1:m + 1 + k, None]; m += k
        t = v[..., 1, :] * z % Q; v[..., 1, :] = (v[..., 0, :] - t) % Q; v[..., 0, :] = (v[..., 0, :] + t) % Q; ln //= 2
    return w

def intt(w):
    w, m, ln = w.copy(), 256, 1
    while ln < 256:
        v = w.reshape(*w.shape[:-1], -1, 2, ln); k = v.shape[-3]; z = Q - ZETA[m - k:m][::-1, None]; m -= k
        t = v[..., 0, :].copy(); v[..., 0, :] = (t + v[..., 1, :]) % Q; v[..., 1, :] = (t - v[..., 1, :]) * z % Q; ln *= 2
    return w * 8347681 % Q

def expand(rho):
    a = np.zeros((K, L, 256), np.int64)
    for r, s in itertools.product(range(K), range(L)):
        b = np.frombuffer(hashlib.shake_128(rho + bytes([s, r])).digest(1008), np.uint8).astype(np.int64).reshape(-1, 3)
        x = b[:, 0] + 256 * b[:, 1] + 65536 * (b[:, 2] & 127); a[r, s] = x[x < Q][:256]
    return a

def pack(x, bits): return np.packbits(((x.reshape(-1, 1) >> np.arange(bits)) & 1).astype(np.uint8).ravel(), bitorder="little").tobytes()
def ball(ct):
    s = hashlib.shake_256(ct).digest(600); sg = int.from_bytes(s[:8], "little"); c = np.zeros(256, np.int64); p = 8
    for i in range(207, 256):
        while s[p] > i: p += 1
        c[i] = c[s[p]]; c[s[p]] = 1 - 2 * (sg & 1); sg >>= 1; p += 1
    return c
centre = lambda x: (x + Q // 2) % Q - Q // 2
def high(r): r = r % Q; r0 = (r + G2 - 1) % (2 * G2) - G2 + 1; return np.where(r - r0 == Q - 1, 0, (r - r0) // (2 * G2))

def patterns(M, blocks, rng):   # rows of a Sylvester matrix on random nonzero columns, under a random shift
    col = rng.integers(1, max(M, 2), N2); e = np.array([[bin(j & x).count("1") & 1 for x in col] for j in range(M)])
    return e ^ rng.integers(0, 2, N2)
SLOPE, KINK = np.array([0, -1, 2, -1, 0]), np.array([0, -g, g, 0])       # Delta at the kinks -g, 0, g, 2g
def delta(P):
    i = np.clip(P // g + 2, 0, 4); k = np.clip(i - 1, 0, 3)
    return np.where(SLOPE[i] == 0, 0, KINK[k] + SLOPE[i] * (P - (k - 1) * g)), i
def cuts(D):
    th = (Q - D) // G; near = np.minimum(G * ((Q - D + G // 2) // G), Q) > G * th
    return th, (th >= 1) & (th <= 61), near.astype(np.int64)
window = lambda D, th, sg: D + np.minimum(G * (th + sg), Q) - Q

def less(a, b, rng):            # 1 if the comparison keeps b; it reads the top 16 bits of the slot at one cut and the top 3 at the other
    r = int(rng.integers(0, Q)); d = (a - b - r) % Q; t1 = -d % Q; t2 = (t1 + Q // 2) % Q
    return int(r >> 7 >= t1 >> 7) - int(r >> 20 >= t2 >> 20) + int(t1 > t2)

def rounding(x, u, eps, blocks, rng, wrong):
    R = rng.integers(0, Q, N2); D = (x - R) % Q; th, act, near = cuts(D); e, rho = R >> 17, (R % G) >> 4
    lo, mid, hi, top = (e == th - 1) * 1, (e == th) * 1, (e == th + 1) * 1, (e > th) * 1
    d = act * (rho * (2 * mid - lo - hi) + g * (hi - mid) * (0 if wrong else 1)); sg = near.copy()
    for B in np.arange(N2).reshape(blocks, -1):
        S = eps[:, B] @ d[B]; alive = list(range(len(S)))
        while len(alive) > 1: alive = [(b if less(S[a], S[b], rng) else a) for a, b in zip(alive[::2], alive[1::2])]
        sg[B] = np.where(act[B], eps[alive[0], B], near[B])
    X = D + R - Q * (top + mid * (1 - sg)); o = window(D, th, sg); assert ((o <= X) & (X < o + Q)).all()
    return D, X, (u - X) % 16

def test(D, psi, c, eps, blocks, bp, leps, t2=True):
    """The public test on the second block. Returns the lift and the log of the sum of bounds, or None."""
    th, act, near = cuts(D); m = G * th + G // 2; P = (((psi - D) % Q - m + Q // 2) % Q + m - Q // 2) // 16 - g * th
    d, seg = delta(P); d = d * act; f = np.correlate(c, c, "full")[255:]; ac = f.copy(); ac[1:] -= f[:0:-1]
    kn = np.round(P / g).astype(int); kink = act & (abs(P - kn * g) <= BETA) & (kn >= -1) & (kn <= 2); sg, terms = near.copy(), [-1e9]
    for B in np.arange(N2).reshape(blocks, -1):
        S = eps[:, B] @ d[B]; j = int(S.argmin()); sg[B] = np.where(act[B], eps[j, B], near[B])
        Z = B[act[B] & ((SLOPE[seg[B]] != 0) | kink[B])]
        if not t2 or len(S) == 1: continue
        if abs(S).max() >= 2**19: return None
        gram = np.where(Z[:, None] // 256 == Z[None] // 256, ac[abs(Z[:, None] % 256 - Z[None] % 256)], 0)
        eta = eps[:, Z] - eps[j, Z]; gam = eta * SLOPE[seg[Z]]; kz = np.clip(kn[Z] + 1, 0, 3); le, ri = SLOPE[kz], SLOPE[kz + 1]
        other, jump, dist = np.where(seg[Z] == kz + 1, le, ri), abs(ri - le), abs(P[Z] - kn[Z] * g); conc = kink[Z] & (eta * (ri - le) < 0)
        crude = np.sqrt(np.einsum("ka,ab,kb->k", gam, gram, gam)) + 7 * (conc * jump).sum(1)
        for k in range(len(S)):
            gap, idx = S[k] - S[j] - SLACK, np.nonzero(conc[k])[0]
            if k == j or not eta[k].any(): continue          # the same cuts wherever it matters
            if gap <= 0 or len(idx) > 10: return None
            ex = len(idx) * math.log(2) - gap**2 / (2 * VAR * crude[k]**2) if crude[k] else -1e9
            if ex < leps - 12 or not len(idx): terms.append(ex); continue
            for bits in itertools.product((0, 1), repeat=len(idx)):
                on = idx[np.array(bits, bool)]; gm = gam[k].copy(); gm[on] = eta[k, on] * other[on]; n2 = gm @ gram @ gm
                if n2: terms.append(-(gap + jump[on] @ dist[on])**2 / (2 * VAR * n2))
    o = window(D, th, sg); a = (psi - o) % Q + o; s = np.logaddexp.reduce(terms)
    return None if ((a < o + 16 * bp) | (a >= o + Q - 16 * bp)).any() or s > leps else (a, s)

def run(job):
    M, blocks, bp, bits, T, seed, mode = job; rng = np.random.default_rng(seed); eps = patterns(M, blocks, np.random.default_rng(5))
    out = np.zeros(9)       # attempts, second block, both, wrong lifts, hints, over 55, verified, refused, sum of bounds
    for n in range(T):
        if n % 50 == 0:
            rho = rng.bytes(32); A = expand(rho); s1, s2 = rng.integers(-4, 5, (L, 256)), rng.integers(-4, 5, (K, 256))
            times = lambda v: intt((A * ntt(v)[None] % Q).sum(1) % Q); t = (times(s1) + s2) % Q; t1 = (t + 4095) >> 13
            pk = rho + pack(t1, 10); key = MLDSA65PublicKey.from_public_bytes(pk); tr = hashlib.shake_256(pk).digest(64)
        msg = rng.bytes(32); mu = hashlib.shake_256(tr + b"\0\0" + msg).digest(64)
        xi, m, m2, u = rng.integers(0, Q, (L, 256)), rng.integers(-288, 288, (L, 256)), rng.integers(-9, 9, N2), rng.integers(0, 16, N2)
        x = (16 * (times(xi // 8 - Y0 - m).ravel() + m2 + V0) + u) % Q
        D, X, w1 = rounding(x, u, eps, blocks, rng, mode == "wrong")
        ct = hashlib.shake_256(mu + pack(w1, 4)).digest(48); c = ball(ct); by = lambda v: centre(intt(ntt(c)[None] * ntt(v) % Q))
        v1, v2 = by(s1), by(s2).ravel(); psi, psi2 = (xi + 8 * v1) % Q, (x - 16 * v2) % Q; out[0] += 1
        r = test(D, psi2, c, eps, blocks, bp, -bits * math.log(2), mode != "noT2")
        if r is None: continue
        out[1] += 1; out[8] += math.exp(r[1]); out[3] += (r[0] + 16 * v2 != X).any()
        if ((psi < 8 * bp) | (psi >= Q - 8 * bp)).any(): continue
        out[2] += 1; out[3] += (psi - 8 * v1 != xi).any(); z = psi // 8 - Y0 - m
        h = high(times(z) - by(t1 << 13)) != w1.reshape(K, 256); out[4] += h.sum()
        if h.sum() > 55: out[5] += 1; continue
        hb = np.zeros(61, np.uint8); hb[:h.sum()] = np.nonzero(h)[1]; hb[55:] = np.cumsum(h.sum(1))
        try: key.verify(ct + pack(G1 - z, 20) + hb.tobytes(), msg); out[6] += 1
        except Exception: out[7] += 1
    return out

def gates(R, D, sigma):
    """The gate list of the comparison over F_q. Returns Delta, wrap and the products used."""
    count = [0]
    def mul(a, b): count[0] += 1; return a * b % Q
    b = [(R >> i) & 1 for i in range(23)]; th = (Q - D) // G; act = (th >= 1) & (th <= 61)
    pr = [mul(b[17 + 2 * j], b[18 + 2 * j]) for j in range(3)]                       # round 4: pairs
    def on(j, f):       # a public function of pair j, linear in 1, its two bits and their product
        f0, f1, f2, f3 = (f(v) * 1 for v in range(4)); return (f0 + (f1 - f0) * b[17 + 2 * j] + (f2 - f0) * b[18 + 2 * j] + (f3 - f2 - f1 + f0) * pr[j]) % Q
    h0 = th >> 2; h1 = np.where(th % 4 == 0, h0 - 1, h0 + 1)                          # the other value of the top four bits that lo or hi can need
    eq = lambda h: mul(on(2, lambda v: v == h >> 2), on(1, lambda v: v == h % 4))
    e0, e1 = eq(h0), eq(h1); gt = on(2, lambda v: v > h0 >> 2) + mul(on(2, lambda v: v == h0 >> 2), on(1, lambda v: v > h0 % 4))   # round 5
    cell = lambda x: mul(np.where(x >> 2 == h0, e0, e1), on(0, lambda v: v == x % 4))
    lo, mid, hi = cell(th - 1), cell(th), cell(th + 1); k = th % 4                                   # round 6
    top = gt + np.select([k == 0, k == 1, k == 2], [e0 - mid, e0 - lo - mid, hi], 0)   # linear in what is at hand
    rho = sum(b[i] << (i - 4) for i in range(4, 17)); d = (mul(rho, (2 * mid - lo - hi) % Q) + g * (hi - mid)) * act % Q           # round 7
    return centre(d), (top + mul(mid, 1 - sigma)) % Q, count[0]                                                                     # after the tournament

if __name__ == "__main__":
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 18000; rng = np.random.default_rng(0); ok = True
    R, D, sg = rng.integers(0, Q, 10**6), rng.integers(0, Q, 10**6), rng.integers(0, 2, 10**6); R[::2] = (Q - D[::2] + rng.integers(-3 * G, 3 * G, 5 * 10**5)) % Q
    d, wrap, n = gates(R, D, sg); th, act, _ = cuts(D)
    good = (d == delta((R >> 4) - g * th)[0] * act).all() and (wrap == (R >= np.minimum(G * (th + sg), Q))).all()
    print("gate list:", n, "products, right on 10^6 inputs:", good); ok &= good
    dif = np.concatenate([rng.integers(129, 3 * 10**6, 20000), [129, 1], -rng.integers(129, 3 * 10**6, 20000), [-129]])
    good = all(less(int(x), 0, rng) == (x > 0) for x in dif); bad = sum(less(-60, 0, rng) for _ in range(2000))
    print("comparison right outside the slack:", good, "; inside it (control) wrong in", bad, "of 2000"); ok &= good and bad > 0
    w = [1]
    for _ in range(49): w = [sum(w[max(0, i - 8):i + 1]) for i in range(len(w) + 8)]      # 9^49 times the distribution of one coefficient of c s
    assert sum(w) == 9**49
    past = lambda b: sum(n * (i - 196 - b) for i, n in enumerate(w) if i - 196 > b) / 9**49  # mean of (v - b)+
    for b in (173, 174, 186, 187):
        print(f"margin {b}: wrong lift at an edge, log2: first block {math.log2(2 * 1280 * 8 * past(b) / Q):.1f}, one cut {math.log2(2 * N2 * 16 * past(b) / Q):.1f},"
              f" two cuts and first block {math.log2((4 * N2 * 16 + 2 * 1280 * 8) * past(b) / Q):.1f}")
    print("tape values: stock 137077, six-bit cut", 137077 - 11 * N2, ", best cut", [(M, 137077 - 5 * N2 + 48 * (M - 1)) for M in (2, 4, 8, 32, 64, 128, 256)])
    with Pool(12) as p:
        def row(M, blocks, bp, bits, mode, T=T):
            o = sum(p.map(run, [(M, blocks, bp, bits, T // 12, 7 + i, mode) for i in range(12)]))
            print(f"M {M} blocks {blocks} margin {bp} eps 2^-{bits} {mode}: second {o[1]/o[0]:.3f} both {o[2]/o[0]:.3f} signed {o[6]/o[0]:.3f} hints {o[4]/max(o[2],1):.1f}"
                  f" over55 {o[5]/max(o[2],1):.3f} wrong {int(o[3])} bound {o[8]:.3g} verified {int(o[6])} refused {int(o[7])}", flush=True); return o
        for bp, bits in ((173, 101), (186, 129)):
            print("formula for one cut:", round((1 - 32 * bp / Q)**N2, 4), "first block", round((1 - 16 * bp / Q)**1280, 4))
            for M, blocks in [(1, 1), (2, 1), (4, 1), (8, 1), (32, 1), (64, 1), (128, 1), (256, 1)]:
                o = row(M, blocks, bp, bits, "real"); ok &= o[3] == 0 and o[7] == 0 and o[6] > 0
        o = row(32, 1, 173, 101, "noT2"); ok &= o[3] > 0
        o = row(32, 1, 173, 101, "wrong"); ok &= o[3] > 0
        o = row(32, 1, 173, 2, "loose", 4 * T); ok &= o[3] <= o[8]
        o = row(32, 1, 173, 6, "loose", 4 * T); ok &= o[3] <= o[8]
    print("all checks and controls as they must be:", bool(ok)); sys.exit(not ok)
