"""The standard's tests on cells: a model for three parties at full size, under a stock verifier.

Run:  python3 exact_cells_toy.py

The batch runs bit by bit on values. No pad, MAC or check is played. Each verdict and release is compared
with FIPS 204's own loop on the same nonce, and each release goes to the ML-DSA-65 verifier of the package cryptography.
Parts: 1 the rounding on all residues near the cut, all digits of the dealer and six digits of the two, 2 the tests on values near a bound, 3 whole attempts,
4 controls, each of which drops one rule. The row on z runs on sampled values near the wrap, with a sum of 49 coefficients for c s1.
"""
import sys
from collections import Counter
import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from _fips204 import *

G, M, rng, bad = 2 * G2, 1 << 20, np.random.default_rng(5), []
mul = lambda c, v: centre(intt(ntt(c) * ntt(v) % Q))
times = lambda A, v: intt(mat(A, ntt(v % Q))) % Q
bit = lambda v, i: (v >> i) & 1
ZW, VW = (16, 12, 6, 0), (18, 14, 10, 0)                   # log2 of the cells, step by step

def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)

def carry(a, r, n, last="all"):
    """The carry out of a + r on n digits, for a that the dealer knows and r that the other two know. The first two digits take one product
    from the dealer and one value from the two. Each further digit is one majority from all three."""
    a0, a1, r0, r1 = bit(a, 0), bit(a, 1), bit(r, 0), bit(r, 1)
    c = (a1 & r1) ^ ((a0 & a1) & r0) ^ (a0 & r0 & r1)      # linear in a0, a1, a0 a1
    for i in range(2, n):
        c = ((bit(a, i) ^ c) & (bit(r, i) ^ c)) ^ c
    return c

def lift(t):
    """A hidden bit as a form on residues: the last carry opens under a mask. Gives (public part at the two, sign at the two, dealer's bit)."""
    bp, b0 = rng.integers(0, 2, t.shape), rng.integers(0, 2, t.shape)
    g = t ^ bp ^ b0 ^ b0
    return g, 1 - 2 * g, bp

def round_w(base, up, u0, lifted=True, small=False, cheat=False):
    """base: s = (q - 1)/2 - 16 w. Gives w1', the three pieces of s + u - 15, and the digit u. small plants a B under 8,191, and cheat enters B + q for it."""
    tau = carry(up, u0, 4)
    g, sg, bp = lift(tau)
    R = rng.integers(0, Q, (3,) + base.shape)
    if small: R[1] = rng.integers(0, 8191, base.shape); R[2] = 0
    D = (base - 15 + up + u0 - 16 * (g + sg * bp) * lifted - R.sum(0)) % Q
    Bp, X0 = (R[1] + R[2]) % Q + Q * cheat, (D + R[0]) % Q
    t = carry(Bp, X0 + 8191, 23)
    if not lifted: t = ((Bp + X0 - 16 * tau) % Q + 16 * tau - Bp - X0) // -Q      # control: the rounding reads u, the residue keeps 16 tau
    b, v, c, w1 = (Bp - up) % 16, (X0 + 14 - u0) % 16, 1 - t, 0
    for i in range(4):
        w1 |= (bit(b, i) ^ bit(v, i) ^ (c & 1)) << i
        c = ((bit(b, i) ^ c) & (bit(v, i) ^ c)) ^ c
    if not lifted: w1 = (Bp + X0 - t + 15 - up - u0) % 16
    return w1, np.stack([X0, R[1], R[2]]), (up + u0) % 16

def prepare(key):
    A = key[0]
    Y = rng.integers(0, M, (3, L, 256))
    a, tp = (Y[1] + Y[2]) % M, (Y[1] + Y[2]) >> 20
    g, sg, bp = lift(carry(a, Y[0], 20))
    y = Y.sum(0) - M * (tp + g + sg * bp) - G1 + 1
    w1, X, _ = round_w(((Q - 1) // 2 - 16 * times(A, y)) % Q, rng.integers(0, 16, (K, 256)), rng.integers(0, 16, (K, 256)))
    return y, Y, w1, X

def classes(lo, n, mod, a, b, cut=None, up=None):
    """The arc of n values from lo, against the passing range [a, b): 0 passes, 1 passes with a hint, 2 fails, 3 is in doubt."""
    hi = lo + n - 1
    inside, out = (lo >= a) & (hi < b), ((lo - b) % mod + n <= mod - (b - a))
    h = (lambda v: np.where(up, v < cut, v >= cut)) if cut is not None else (lambda v: np.zeros(v.shape, bool))
    return np.where(inside & (h(lo) == h(hi)), h(lo).astype(int), np.where(out, 2, 3))

def narrow(pieces, mod, public, widths, args, steps):
    """Cells of the three pieces under random offsets, finer step by step where the arc is in doubt. Yields classes and bits sent by one party."""
    zeta = rng.integers(0, mod, pieces.shape); v = (pieces + zeta) % mod
    k, full = np.full(public.shape, widths[0]), int(mod - 1).bit_length()
    bits = k.size * (full - widths[0])
    for step in range(steps):
        s = v >> k << k
        cl = classes((public + (s - zeta).sum(0)) % mod, (np.minimum(s + (1 << k), mod) - s).sum(0) - 2, mod, *args)
        yield cl, bits, int((20 - k).sum())
        doubt = cl == 3
        if step + 1 < len(widths): bits = int(doubt.sum()) * (widths[step] - widths[step + 1]); k = np.where(doubt, widths[step + 1], k)

def sign(key, shares, mu, att, steps=4, stat=None):
    A, s1, s2, t1, t0, _ = key
    y, Y, w1, X = att
    ct = challenge(mu, w1); c = sample_in_ball(ct); e0 = mul(c, t0)
    cz = np.stack([mulint(c, p) for p in shares[0]])
    Z, V = (Y + cz) % M, (X + 16 * np.stack([mul(c, p) for p in shares[1]])) % Q
    low = narrow(V, Q, (15 - w1) % Q, VW, (3152, Q - 3137, np.where(e0 > 0, 16 * e0, 16 * (G + e0 + (w1 == 0))), e0 > 0), steps)
    top = narrow(Z, M, np.zeros_like(y), ZW, (BETA, M - BETA - 1), steps)
    for step, ((a, na, _), (b, nb, known)) in enumerate(zip(low, top)):
        if stat is not None:
            stat["bits", step] += na + nb; stat["reach", step] += na + nb > 0; stat["low", step] += (a == 3).sum(); stat["z", step] += (b == 3).sum()
            stat["lowbits"] += na; stat["zbits"] += nb
        if (a == 2).any() or (b == 2).any() or (a == 1).sum() > OMEGA: return None
        if not (a == 3).any() and not (b == 3).any(): break
    if stat is not None: stat["release"] += 20 * y.size - known
    z = Z.sum(0) % M - G1 + 1
    h = (high_bits((times(A, z) - intt(ntt(c) * ntt(t1 << D) % Q)) % Q) != w1).astype(int)
    return sig_encode(ct, z, h) if h.sum() <= OMEGA else b""

def mulint(c, p):                                          # c p modulo X^256 + 1 and 2^20
    out = np.zeros_like(p)
    for i in np.nonzero(c)[0]: out += c[i] * np.concatenate([-p[..., 256 - i:], p[..., :256 - i]], axis=-1)
    return out % M

def keygen():
    rho = rng.bytes(32)
    A, s1, s2 = expand_a(rho), rng.integers(-4, 5, (L, 256)), rng.integers(-4, 5, (K, 256))
    t1, t0 = power2round((times(A, s1) + s2) % Q)
    split = lambda s, m: (lambda p: np.concatenate([p, ((s - p.sum(0)) % m)[None]]))(rng.integers(0, m, (2,) + s.shape))
    return (A, s1, s2, t1, t0, pk_encode(rho, t1)), (split(s1, M), split(s2, Q))

def stock(key, mu, y):
    A, s1, s2, t1, t0, _ = key
    w = times(A, y); w1 = high_bits(w); ct = challenge(mu, w1); c = sample_in_ball(ct)
    z, v = y + mul(c, s1), (w - mul(c, s2)) % Q
    h = (high_bits((v + mul(c, t0)) % Q) != high_bits(v)).astype(int)
    fine = np.abs(z).max() < G1 - BETA and np.abs(centre(v - G * high_bits(v))).max() < G2 - BETA and h.sum() <= OMEGA
    return sig_encode(ct, z, h) if fine else None

def cover(lifted, u0, n=40000):
    """How often each pair (w1', value) near the cut is met, over all residues near it and all digits of the dealer, for one digit of the other two."""
    s = np.concatenate([np.arange(n), np.arange(Q - n, Q)]); seen, moved, off = np.zeros((16, 2 * n + 200), int), -1, 0
    true = high_bits((((Q - 1) // 2 - s) * pow(16, -1, Q)) % Q)
    for up in range(16):
        w1, X, u = round_w(s, np.full(s.shape, up), np.full(s.shape, u0), lifted)
        off += int((((X.sum(0) - s - u + 15) % Q != 0) | (w1 != (true + (s + u < 15)) % 16)).sum())
        np.add.at(seen, (w1, centre(X.sum(0) + 15 - w1) + n + 100), 1)
        moved = max(moved, int(s[w1 != true].max(initial=-1)))
    inner = seen[:, 200:-200]
    return (inner == 0).sum(1), (inner > 1).sum(1), moved, off

# ---- 1. one to one, and w1' moves only where the low part is gamma2
for u0 in range(0, 16, 3):
    miss, twice, moved, off = cover(True, u0)
    check(f"digit {u0} at the two: {miss.sum()} pairs missed, {twice.sum()} met twice, w1 moves only for s <= {moved}, {off} values differ from the rule", miss.sum() == twice.sum() == off == 0 and moved <= 14)
# ---- 2. all values near the cut, every third value near the hints of e0 = 16500 and -16500, all digits, 61 shifts (15 for the small e0)
s = np.concatenate([np.arange(6400), np.arange(Q - 6400, Q), 16 * 16500 + np.arange(-3200, 3200, 3), Q - 16 * 16500 + np.arange(-3200, 3200, 3)])
w = (((Q - 1) // 2 - s) * pow(16, -1, Q)) % Q; wrong = cases = 0
for u in range(16):
    up = rng.integers(0, 16, s.shape); w1, X, _ = round_w(s, up, (u - up) % 16)
    for e in list(range(-BETA, BETA + 1, 7)) + [-195, -1, 1, 195]:
        v = (w - e) % Q; ok = np.abs(centre(v - G * high_bits(v))) < G2 - BETA
        for e0 in (16500, -16500, 198, 197, -196, -197, -198, 0):
            if e0 not in (16500, -16500) and e % 28: continue
            cl = classes((X.sum(0) + 15 - w1 + 16 * e) % Q, 1, Q, 3152, Q - 3137, np.where(e0 > 0, 16 * e0, 16 * (G + e0 + (w1 == 0))), np.full(s.shape, e0 > 0))
            want = np.where(ok, high_bits((v + e0) % Q) != high_bits(v), 2)
            wrong += int((cl != want).sum()) + int((ok & (w1 != high_bits(w))).sum()); cases += s.size
check(f"low tests and hints: {wrong} of {cases} cases differ from FIPS 204", wrong == 0)
yb = np.concatenate([np.arange(500), np.arange(M - 500, M)])[:, None]; e = np.arange(-BETA, BETA + 1)[None, :]
check("the test on z modulo 2^20 is FIPS 204's", ((classes((yb + e) % M, 1, M, BETA, M - BETA - 1) == 0) == (np.abs(yb - G1 + 1 + e) < G1 - BETA)).all())
# ---- 3. whole attempts
key, shares = keygen(); pk = MLDSA65PublicKey.from_public_bytes(key[5]); stat, n, made, differ = Counter(), 500, 0, 0
for i in range(n):
    msg = b"m%d" % i; mu, att = message_rep(key[5], msg), prepare(key)
    sig = sign(key, shares, mu, att, stat=stat); differ += sig != stock(key, mu, att[0])
    if sig: pk.verify(sig, msg); made += 1
check(f"{n} attempts, {made} signatures, all verified; {differ} differ from the stock pass", differ == 0 and made > 70)
for st in range(4): print(f"     step {st + 2}: reached {stat['reach', st] / n:.2f}, bytes an attempt {stat['bits', st] / 8 / n:.0f}, left in doubt {stat['low', st] / n:.1f} + {stat['z', st] / n:.1f}")
print(f"     bytes an attempt on the low part {stat['lowbits'] / 8 / n:.0f}, on z {stat['zbits'] / 8 / n:.0f}")
print(f"     release: {stat['release'] / 8 / made:.0f} bytes")
# ---- 4. controls
miss, twice, _, _ = cover(False, 9)
check(f"control, the carry of the digit stays in the residue: {miss.sum()} pairs missed, {twice.sum()} met twice, and each of the 16 cells has {sorted(set(miss.tolist()))} and {sorted(set(twice.tolist()))}", (miss == 1).all() and (twice == 1).all())
s = np.arange(4000, 8000); w1, _, _ = round_w(np.tile(s, 50), rng.integers(0, 16, 200000), rng.integers(0, 16, 200000), small=True, cheat=True)
k = int((w1 != np.tile(s, 50) % 16).sum())
check(f"control, no range on the dealer's bits (a small B is planted, which one place in 1,023 has): w1 is false at {k} of 200000 values that can pass", k > 0)
differ = 0
for i in range(150):
    mu, att = message_rep(key[5], b"c%d" % i), prepare(key)
    differ += sign(key, shares, mu, att, steps=3) != stock(key, mu, att[0])
check(f"control, the last band stays shut and doubt passes: {differ} of 150 differ", differ > 0)
e = rng.integers(-4, 5, (400000, TAU)).sum(1); yb = rng.integers(-400, 400, 400000) % M; z = yb + e
guess = lambda v, sel: float(np.mean(np.sign(e[sel]) == np.where(v[sel] < M // 2, -1, 1)))
beyond = (z < 0) | (z >= M); fail = (classes(z % M, 1, M, BETA, M - BETA - 1) == 2) & (e != 0)
a, b = guess(z, beyond), float(np.mean(np.sign(e[fail]) == np.where(z[fail] % M < M // 2, 1, -1)))
check(f"control, z opens as an integer: {beyond.sum()} values lie beyond the range and give the sign of the shift at {a:.2f}; modulo 2^20 a guess holds at {b:.2f}", a == 1 and abs(b - 0.5) < 0.01)
w1, _, _ = round_w(np.tile(s, 50), rng.integers(0, 16, 200000), rng.integers(0, 16, 200000), small=True)
k = int((w1 != np.tile(s, 50) % 16).sum())
check(f"with the same small B under q, the one number that the range admits: w1 is false at {k} of 200000", k == 0)
sys.exit(1 if bad else 0)
