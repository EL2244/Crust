#!/usr/bin/env python3
"""Sizes and noise budgets for variants of the extractable digest.

Every figure is computed from the definitions; nothing here prices a lattice problem.
Run: python3 code/calc/aggregate/ladder.py        (all tables, about three minutes)
     python3 code/calc/aggregate/ladder.py plant  (the controls with a planted change, which must fail)
"""
import math, sys
import numpy as np
from scipy.optimize import minimize_scalar, brentq
from scipy.stats import norm

q, p, n = 8380417, 8257537, 256
P = q * p
LN2 = math.log(2)
SIG = 3309            # bytes of an ML-DSA-65 signature
PLANES = 108          # bit planes of 256 bits: z (5 x 20), hint (6), challenge (2)
FAIL = 192            # every tail bound fails with chance at most 2^-FAIL
RATE = 128            # bytes absorbed by one call of the inner hash
PLANT = len(sys.argv) > 1 and sys.argv[1] == "plant"

def cbd(eta):  return {k - eta: math.comb(2 * eta, k) / 4 ** eta for k in range(2 * eta + 1)}
def unif(eta): return {k: 1 / (2 * eta + 1) for k in range(-eta, eta + 1)}
def mabs(d):   return sum(abs(k) * v for k, v in d.items())
def var(d):    return sum(k * k * v for k, v in d.items())
def top(d):    return max(d)
def ln_mgf_abs(d, s):
    m = s * top(d); return m + math.log(sum(v * math.exp(s * abs(k) - m) for k, v in d.items()))
def ln_gauss_abs(s): return s * s / 2 + math.log(2) + norm.logcdf(s)
def ln_sets(lam, ell):
    """ln of the number of sets of ell addresses among 2^lam (0 for a table by position: the full set is the worst)."""
    if lam == 0: return 0.0
    return ell * lam * LN2 - math.lgamma(ell + 1)
def chernoff(lnmgf, const, scale):
    """least W with exp(-chi W + lnmgf(chi) + const) <= 1 over chi > 0"""
    f = lambda x: (lnmgf(math.exp(x)) + const) / math.exp(x)
    c = -math.log(scale); r = minimize_scalar(f, bounds=(c - 14, c + 6), method="bounded", options={"xatol": 1e-9})
    return r.fun
def err_width(e, bounds, ell, lam, rows, fail=FAIL):
    """bound on sum_j sum_c bound_c |e_jc|_1 over any ell addresses; never above the sure bound"""
    w = chernoff(lambda c: n * ell * sum(ln_mgf_abs(e, c * b) for b in bounds), ln_sets(lam, ell) + math.log(rows) + fail * LN2, max(bounds))
    return min(w, n * ell * top(e) * sum(bounds))
def l1_secret(s, r, rows, fail=FAIL):
    return min(chernoff(lambda c: n * r * ln_mgf_abs(s, c), math.log(rows) + fail * LN2, 1.0), n * r * top(s))
def pow2(x): return 1 << max(0, math.ceil(math.log2(max(1, x))))
def kb(x): return "%.1f" % (x / 1000)

# ---------------------------------------------------------------- controls
def controls():
    ok = True
    D = P // 1655; e6 = cbd(5 if PLANT else 6)
    ring = err_width(e6, [1654] * 5 + [1022] * 5 + [255], 4096, 64, 11, 277.4)
    sure = 4096 * 256 * top(e6) * 2676 + 4097 * 4195894
    # overview.py bounds the failure at the first width by a program of its own, and the second is twice the bound of Lemma 1 in proofs/aggregate.md
    for name, got, want, tol in (("ring, errors' share", ring, 22064235545, 2e-4), ("module, sure width", sure, 34026513974, 0)):
        good = abs(got - want) <= tol * want; ok &= good
        print("control %-24s got %.0f want %d %s" % (name, got, want, "pass" if good else "FAIL"))
    print("control step %d; sure width over step %.3f" % (D, sure / D))
    return ok

# ---------------------------------------------------------------- linear digest, worst-case decoding
def linear(Q, slots, s, e, r, lam, b, w, per_slot, primes):
    """digits of b bits, w columns; returns the least bytes over the rounding, or None"""
    B = 2 ** b - 1; D = math.ceil(PLANES / b); g = math.ceil(D / w); el = g * r + D
    spare = pow2(math.ceil(el / per_slot)); ell = slots - spare
    if ell < slots // 2: return None
    step = Q // (B + 1); qb = math.ceil(math.log2(Q))
    sets = math.comb(slots, ell) if lam == 0 and slots <= 1024 else 1      # a one-block list has a position for each slot
    W = err_width(e, [B] * w, ell, lam, w * sets); T = l1_secret(s, r, w); best = None
    for ra in range(qb):
        for rb in range(qb):
            width = W + T * (2 ** ra - 1) + 2 ** rb - 1
            if width < step:
                by = 32 * (g * r * (qb - ra) + D * (qb - rb))
                if best is None or by < best["bytes"]:
                    best = dict(bytes=by, ell=ell, D=D, el=el, rows=(r + w) * w * primes, prods=D * (r + w) * primes, keep=(qb - ra, qb - rb), ratio=width / step, b=b, w=w, r=r)
    return best
def show(tag, x):
    if x is None: print("%-46s none" % tag); return
    print("%-46s %7s kB  signers %4d  bits %d  cols %2d  digit polys %3d  elements %3d  rows/key %3d  products %4d  keep %s  width/step %.2f  hash calls %d"
          % (tag, kb(x["bytes"]), x["ell"], x["b"], x["w"], x["D"], x["el"], x["rows"], x["prods"], x["keep"], x["ratio"], x["bytes"] / RATE))
def best_linear(Q, slots, s, e, r, lam, per_slot, primes, maxrows):
    c = [linear(Q, slots, s, e, r, lam, b, w, per_slot, primes) for b in range(1, 13) for w in range(1, 17) if (r + w) * w * primes <= maxrows]
    c = [x for x in c if x]; return min(c, key=lambda x: x["bytes"]) if c else None

def table_q():
    print("\n== modulus q alone, worst-case decoding (4 elements a spare slot)")
    for slots in (256, 1024, 4096):
        for name, s, e, r, lam in (("CBD1/CBD6 rank 6, address", cbd(1), cbd(6), 6, 64), ("CBD1/CBD6 rank 7, address", cbd(1), cbd(6), 7, 64),
                                   ("CBD1/CBD3 rank 7, position", cbd(1), cbd(3), 7, 0), ("CBD1/CBD2 rank 7, position", cbd(1), cbd(2), 7, 0),
                                   ("eta 4 both, rank 5, position", unif(4), unif(4), 5, 0), ("eta 4 both, rank 6, position", unif(4), unif(4), 6, 0), ("eta 4 both, rank 8, address", unif(4), unif(4), 8, 64)):
            for mr in (72, 200): show("%4d slots, %s, rows<=%d" % (slots, name, mr), best_linear(q, slots, s, e, r, lam, 4, 1, mr))
def table_P():
    print("\n== modulus qp, worst-case decoding, free rounding (2 elements a spare slot)")
    for r in (16, 12):
        for mr in (72, 90): show("4096 slots, CBD1/CBD6 rank %d, address, rows<=%d" % (r, mr), best_linear(P, 4096, cbd(1), cbd(6), r, 64, 2, 2, mr))

# ---------------------------------------------------------------- public-key entries on ML-DSA's own instance
def lpr(k, l, eta, tails):
    d = unif(eta); v = var(d); kl = k + l
    kap = brentq(lambda t: t - kl - kl * math.log(t / kl) - (FAIL * LN2 + math.log(128)), kl, 1e4) / kl if tails else 0
    grow = chernoff(lambda c: n * kl * math.log(sum(w * math.exp(c * x * x) for x, w in d.items())), FAIL * LN2, top(d) ** 2) / (n * kl * v) if tails else 1
    std = math.sqrt(v * (kl * n * v * grow + 1)); T = l1_secret(d, l, 1) if tails else n * l * mabs(d); best = None
    for b in (1, 2):
        B = 2 ** b - 1; D = math.ceil(PLANES / b); step = q // (B + 1)
        for ell in range(2, 400):
            W = B * ell * n * std * math.sqrt(2 / math.pi)
            if tails: W += B * math.sqrt(2 * FAIL * LN2 * ell) * 16 * math.sqrt(kap * v * kl * n * v)   # Gaussian concentration, heuristic
            for ra in range(23):
                for rb in range(23):
                    if W + T * (2 ** ra - 1) + 2 ** rb - 1 < step:
                        by = 32 * D * (l * (23 - ra) + 23 - rb); x = (by / (ell * SIG), ell, by, b, 23 - ra, 23 - rb)
                        if best is None or x < best: best = x
    most = max(ell for ell in range(1, 2000) if ell * n * std * math.sqrt(2 / math.pi) + (math.sqrt(2 * FAIL * LN2 * ell) * 16 * math.sqrt(kap * v * kl * n * v) if tails else 0) < q // 2)
    return std, most, best
def lpr_code(k, l, eta, tails, FAIL=FAIL):
    """bit planes carry BCH codewords, and decoding holds while the noise's l2 norm is under sqrt(d) step / 2; the worst frequency counts.
    Means only: the norm that aligned digits attain for a typical key. Tails: an operator-norm bound (Gaussian heuristic)."""
    v = var(unif(eta)); kl = k + l; step = q // 2; std = math.sqrt(v * (kl * n * v + 1)); best = None
    peak = lambda m, c: brentq(lambda t: t - m - m * math.log(t / m) - c, m, 1e5) / m
    from scipy.stats import gamma
    kap = peak(kl, FAIL * LN2 + math.log(128)) if tails else gamma.isf(LN2 / 128, kl) / kl
    ks = peak(l, FAIL * LN2 + math.log(128)) if tails else gamma.isf(LN2 / 128, l) / l
    for kk, d in ((131, 37), (163, 25), (171, 23), (187, 19), (207, 13)):
        D = math.ceil(PLANES * n / kk)
        for ell in range(2, 1500):
            W = math.sqrt(kap) * std * ell * (128 * (1 + math.sqrt((FAIL * LN2 + math.log(128)) / ell)) if tails else 102.0)
            for ra in range(23):
                for rb in range(23):
                    if W + math.sqrt(ks * l * n * v) * math.sqrt(l * n) * (2 ** ra - 1) / 2 * (1 if tails else 0.9 / math.sqrt(l)) + 8 * (2 ** rb - 1) < math.sqrt(d) * step / 2:
                        by = 32 * D * (l * (23 - ra) + 23 - rb); x = (by / (ell * SIG), ell, by, kk, d, 23 - ra, 23 - rb)
                        if best is None or x < best: best = x
    return best
def table_lpr():
    print("\n== public-key entries, worst-case decoding")
    for name, k, l, eta in (("ML-DSA-65's instance", 5, 5, 4), ("ML-DSA-87's instance", 7, 7, 2)):
        for tails in (False, True):
            std, most, b = lpr(k, l, eta, tails)
            print("%s, %s: noise sd %.0f; most signers %d; best digest/list %.2f at %d signers (%s kB against %s kB), bits %d, keep (%d, %d)"
                  % (name, "with tails" if tails else "means only", std, most, b[0], b[1], kb(b[2]), kb(b[1] * SIG), b[3], b[4], b[5]))
        for tails in (0, 64, 128, 192):
            x = lpr_code(k, l, eta, tails, tails)
            print("%s, with a BCH code, %s: best digest/list %.2f at %d signers (%s kB), code [255, %d, %d], keep (%d, %d)" % (name, "tails 2^-%d" % tails if tails else "means only", x[0], x[1], kb(x[2]), *x[3:]))
    print("six samples a secret (no amplification):")
    for name, k, l, eta in (("65", 6, 5, 4), ("87", 8, 7, 2)):
        d = unif(eta); best = None
        for B in range(1, 80):
            step = q // (B + 1); W = k * n * mabs(d) * B; T = n * l * mabs(d)
            for ra in range(23):
                for rb in range(23):
                    if W + T * (2 ** ra - 1) + 2 ** rb - 1 < step:
                        x = ((l * (23 - ra) + 23 - rb) / (k * math.log2(B + 1)), B, 23 - ra, 23 - rb)
                        if best is None or x < best: best = x
        print("  ML-DSA-%s: output bits over input bits at best %.2f (digit bound %d, keep %d and %d), means only" % (name, *best))

# ---------------------------------------------------------------- entries rerandomized from few samples
def prim_root(m):
    f, x, d = set(), m - 1, 2
    while d * d <= x:
        while x % d == 0: f.add(d); x //= d
        d += 1
    if x > 1: f.add(x)
    return next(g for g in range(2, m) if all(pow(g, (m - 1) // r, m) != 1 for r in f))
_pw = {}
def powers(m):
    if m not in _pw:
        g = prim_root(m); a = np.ones(1, dtype=np.int64)
        while len(a) < m - 1: a = np.concatenate([a, a * pow(g, len(a), m) % m])
        _pw[m] = a[:m - 1]
    return _pw[m]
def vanish(m, pp):
    """chance that d = r - r' vanishes at one root of X^256 + 1 modulo the prime m (the same at each root)"""
    x = powers(m).reshape(512, -1)[:256] / m
    with np.errstate(divide="ignore"): lg = 2 * np.log(np.abs(1 - 2 * pp + 2 * pp * np.cos(2 * np.pi * x))).sum(axis=0)
    return (1 + 512 * np.exp(lg).sum()) / m
def diff(pp):
    r = {-1: pp, 0: 1 - 2 * pp, 1: pp}; d = {}
    for a, u in r.items():
        for b, v in r.items(): d[a - b] = d.get(a - b, 0) + u * v
    return d
def log2_tail_sq(d, t):
    """log2 Pr[ |d|_2^2 >= t ] over 256 coefficients (Chernoff; exact zero above the maximum)"""
    if t > 4 * n: return -math.inf
    if t <= n * var(d): return 0.0
    f = lambda x: n * math.log(sum(v * math.exp(x * k * k) for k, v in d.items())) - x * t
    return min(0.0, minimize_scalar(f, bounds=(0, 60), method="bounded").fun / LN2)
def lse2(v):
    m = max(v); return m + math.log2(sum(2 ** (x - m) for x in v))
def log2_tv(rho, m0, pp, primes, one):
    d = diff(pp); z = n * math.log2(d[0]); ps = sorted(primes); k = len(ps) * n; terms = []
    for c in range(1, k + 1):
        lo = sum(math.log2(x) * max(0, min(n, c - i * n)) for i, x in enumerate(ps))
        hi = sum(math.log2(x) * max(0, min(n, c - i * n)) for i, x in enumerate(ps[::-1]))
        t = log2_tail_sq(d, 2 ** min(60, 2 * lo / n)); pr = min(math.log2(one), lse2([z, t]) if t > -math.inf else z)
        terms.append(math.log2(math.comb(k, c)) + rho * hi + m0 * pr)
    return lse2(terms) / 2 - 1
def least_samples(rho, pp, primes, target):
    one = max(vanish(m, pp) for m in primes); lo, hi = rho, 4000
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if log2_tv(rho, mid, pp, primes, one) <= target: hi = mid
        else: lo = mid
    return hi, one
def cx_scale(pp):
    """least a with r <= a g in convex order, for r in {-1, 0, 1} with chance pp at each sign and g standard normal"""
    ts = np.linspace(0, 1, 4001)
    gap = lambda a: np.min(a * norm.pdf(ts / a) - ts * norm.sf(ts / a) - pp * (1 - ts))
    return brentq(gap, 0.05, 3) * (1 + 1e-6)
def rerand(r, w, b, eta, pp, lam, ell, primes=(q, p), keep=None, simple=False):
    Q = math.prod(primes); B = 2 ** b - 1; D = math.ceil(PLANES / b); g = math.ceil(D / w); qb = math.ceil(math.log2(Q))
    m0, one = least_samples(r + w, pp, primes, -(128 + lam + math.log2(w)))
    if simple:    # count by the collision chance of one coefficient alone
        m0 = math.ceil(((r + w) * math.log2(Q) + 2 * (128 + lam + math.log2(w)) + math.log2(3 * n ** len(primes))) / -math.log2(diff(pp)[0]))
    t = brentq(lambda t: t - m0 - m0 * math.log(t / m0) - (FAIL * LN2 + math.log(128 * w)), m0, 1e6)
    sc = cx_scale(pp) * math.sqrt(t * n * var(cbd(eta)))
    W = chernoff(lambda c: n * ell * w * ln_gauss_abs(c * B * sc), ln_sets(lam, ell) + math.log(w) + FAIL * LN2, B * sc)
    step = Q // (B + 1); out = dict(sd=math.sqrt(m0 * n * 2 * pp * var(cbd(eta))), m0=m0, one=one, scale=sc, D=D, el=g * r + D, rows=(r + w) * w * len(primes), prods=D * (r + w) * len(primes))
    if keep:      # the built rounding: 96 words an element, remainders up to 4,195,894, sure bound on the secret
        out.update(ratio=(W + (n * r + 1) * 4195894) / step, bytes=768 * out["el"]); return out
    T = l1_secret(cbd(1), r, w); best = None
    for ra in range(qb):
        for rb in range(qb):
            wd = W + T * (2 ** ra - 1) + 2 ** rb - 1
            if wd < step:
                by = 32 * (g * r * (qb - ra) + D * (qb - rb))
                if best is None or by < best[0]: best = (by, wd / step)
    out.update(bytes=best[0] if best else None, ratio=best[1] if best else W / step); return out
def table_rerand():
    print("\n== entries rerandomized from few samples, modulus qp, 4,032 signers, built rounding")
    for r, w, b, eta, pp, lam in ((16, 2, 8, 2, 3 / 16, 128), (16, 2, 8, 2, 1 / 8, 128), (16, 2, 8, 2, 1 / 4, 128), (16, 2, 8, 1, 3 / 16, 256), (14, 2, 8, 2, 3 / 16, 128), (13, 2, 8, 2, 3 / 16, 128),
                                  (14, 2, 7, 6, 3 / 16, 128), (14, 2, 7, 6, 3 / 16, 256), (13, 2, 7, 6, 3 / 16, 256), (12, 2, 7, 6, 3 / 16, 256), (14, 2, 7, 3, 3 / 16, 512), (16, 2, 11, 1, 3 / 16, 128)):
        x = rerand(r, w, b, eta, pp, lam, 4032, keep=True); y = rerand(r, w, b, eta, pp, lam, 4032)
        print("rank %d, cols %d, bits %d, error CBD%d, chance %.4f, address %3d bits: samples %d (log2 vanish %.2f), scale %.0f, digit polys %d, elements %d, rows %d, products %d, %s kB, width/step %.3f; free rounding %s kB"
              % (r, w, b, eta, pp, lam, x["m0"], math.log2(x["one"]), x["scale"], x["D"], x["el"], x["rows"], x["prods"], kb(x["bytes"]), x["ratio"], kb(y["bytes"]) if y["bytes"] else "none"))
    for ell in (64, 96, 128):
        y = rerand(7, 1, 1, 2, 3 / 16, 128, ell, primes=(q,))
        print("modulus q alone, rank 7, bits, CBD2, %d signers: samples %d, %s kB against a list of %s, width/step %.2f" % (ell, y["m0"], kb(y["bytes"]) if y["bytes"] else "none", kb(ell * SIG), y["ratio"]))

# ---------------------------------------------------------------- two dimensions: a linear block, then a tree of selectors
def onion(Q, s, e, r, w, b, block, levels, gam, primes):
    B = 2 ** b - 1; D = math.ceil(PLANES / b); g = math.ceil(D / w); qb = math.ceil(math.log2(Q)); L = math.ceil(qb / gam); rho = r + w
    lin = err_width(e, [B] * w, block, 0, w) if block > 1 else 0
    tree = err_width(e, [2 ** gam - 1], levels * rho * L, 0, w)
    T = l1_secret(s, r, w); step = Q // (B + 1); best = None
    for ra in range(qb):
        for rb in range(qb):
            wd = lin + tree + T * (2 ** ra - 1) + 2 ** rb - 1
            if wd < step:
                by = 32 * (g * r * (qb - ra) + D * (qb - rb))
                if best is None or by < best[0]: best = (by, wd / step)
    if not best: return None
    nodes = 2 ** levels - 1; ell = block * 2 ** levels
    return dict(bytes=best[0], ratio=best[1], samples=(block * w if block > 1 else 0) + levels * rho * L, bits=nodes * g * rho * qb * n / ell, D=D, w=w, b=b, gam=gam, block=block, levels=levels,
                prods=primes * ((D * rho if block > 1 else 0) + nodes * g * rho * rho * L / ell), table=primes * ((block * w if block > 1 else 0) * rho + levels * rho * rho * L))
def table_onion():
    print("\n== linear block, then a tree of selectors; by position; worst-case decoding")
    for name, Q, s, e, r in (("q, CBD1/CBD6, rank 6", q, cbd(1), cbd(6), 6), ("q, CBD1/CBD3, rank 7", q, cbd(1), cbd(3), 7), ("q, eta 4 both, rank 5", q, unif(4), unif(4), 5), ("qp, CBD1/CBD6, rank 12", P, cbd(1), cbd(6), 12)):
        for tot in (12, 16):
            for lb in (0, 4, 6, 8):
                c = [onion(Q, s, e, r, w, b, 2 ** lb, tot - lb, gam, 1 if Q == q else 2) for w in (1, 2, 3, 4) for b in range(1, 17) for gam in (1, 2, 3, 4, 6, 8, 12)]
                c = [x for x in c if x]
                if not c: print("%s, 2^%d signers, block %d: none" % (name, tot, 2 ** lb)); continue
                x = min(c, key=lambda x: x["bytes"])
                print("%s, 2^%d signers, block %3d: %s kB, bits %d, cols %d, gadget bits %d, samples a secret %d, table %d ring elements, extra witness %.1f kbit and %.0f products a signer, width/step %.2f"
                      % (name, tot, x["block"], kb(x["bytes"]), x["b"], x["w"], x["gam"], x["samples"], x["table"], x["bits"] / 1000, x["prods"], x["ratio"]))

# ---------------------------------------------------------------- average-case decoding (needs the witness: knowledge, not soundness)
def split(ell, r, eta_s, eta_e, maxrows, tau=2 ** -8):
    best = None
    for b in range(1, 9):
        B = 2 ** b - 1; D = math.ceil(PLANES / b); step = q // (B + 1)
        for w in range(1, 40):
            if (r + w) * w > maxrows: break
            g = math.ceil(D / w)
            for ra in range(23):
                U = n * (w * ell * eta_e / 2 * B * B + r * eta_s / 2 * (2 ** ra - 1) ** 2); th = math.sqrt(2 * U * math.log(2 * n * D / tau))
                for rb in range(22, -1, -1):
                    if 2 * th + 2 ** rb <= step:
                        x = (32 * (g * r * (23 - ra) + D * (23 - rb)), b, w, D, (r + w) * w, 23 - ra, 23 - rb)
                        if best is None or x < best: best = x
                        break
    return best
def split_lpr(k, l, eta, tau=2 ** -8):
    """entries are sums of two encryptions, and the key is a sum of two keys; bits; each test fails with tau; the prover picks the remainders"""
    v = var(unif(eta)); t = math.sqrt(2 * math.log(2 * n * PLANES / tau)); out = []; kl = k + l
    kap = brentq(lambda x: x - kl - kl * math.log(x / kl) - math.log(PLANES / tau), kl, 1e4) / kl    # digits may sit on one frequency
    for drop in (6, 7, 8, 9):
        ok = [ell for ell in range(1, 9000) if 2 * (2 * t * math.sqrt(v) * (math.sqrt(4 * kap * kl * n * v * n * ell / 4) + math.sqrt(l * n) * (2 ** drop - 1) / 2)
                                                     + 2 * t * math.sqrt(v * n * ell / 4)) + 2 ** 17 < q // 2]
        if ok: out.append((drop, max(ok), 32 * PLANES * (l * (23 - drop) + 6)))
    return out
def table_split():
    print("\n== average-case decoding by splitting the noise, modulus q, table of any kind")
    for ell in (960, 4032):
        for mr in (40, 72, 2000):
            x = split(ell, 7, 1, 3, mr); print("%d signers, rank 7, each part CBD1/CBD3, rows<=%d: %s kB, bits %d, cols %d, digit polys %d, rows %d, keep (%d, %d)" % (ell, mr, kb(x[0]), *x[1:]))
    for mr in (72, 2000):
        x = split(4032, 7, 1, 3, mr, 2 ** -128); print("additive tail 2^-128: 4032 signers, rows<=%d: %s kB, bits %d, cols %d, digit polys %d, rows %d, keep (%d, %d)" % (mr, kb(x[0]), *x[1:]))
    for name, k, l, eta in (("ML-DSA-65", 5, 5, 4), ("ML-DSA-87", 7, 7, 2)):
        for tau in (2 ** -8, 2 ** -128):
            for drop, ell, by in split_lpr(k, l, eta, tau): print("public-key entries on %s's instance, tail 2^%d, %d bits dropped: most signers %d, %s kB, digest/list %.2f, hash calls %d" % (name, math.log2(tau), drop, ell, kb(by), by / (ell * SIG), by / RATE))

# ---------------------------------------------------------------- a norm check, and signatures in the clear
def table_misc():
    print("\n== a bound on the l2 norm of the digits inside the inner proof")
    e = cbd(6); m = 1280; up = 1 + math.sqrt(2 * 128 * LN2) * math.sqrt(0.8 / m)
    for name, budget in (("mean norm", 1 / 12), ("norm that honest signatures keep but for about 2^-128", up / 12)):
        f = lambda lam: sum(v * min(0.5, lam * abs(k)) ** 2 for k, v in e.items()) - budget
        lam = brentq(f, 1e-6, 10); val = sum(v * abs(k) * min(0.5, lam * abs(k)) for k, v in e.items())
        print("%s: width falls by a factor %.2f, %.2f bit a digit" % (name, 0.5 * mabs(e) / val, 0.5 * math.log2(0.5 * mabs(e) / val)))
    print("\n== signatures in the clear")
    base = {256: 8655, 1024: 10004, 4096: 11932}    # calls of the inner hash in the built outer circuit, one inner proof
    dig = 10272 * 8 / RATE
    for slots, ell in ((256, 171), (1024, 683), (4096, 2731), (4096, 4032)):
        c = ell * PLANES * 32 / RATE; print("%d signers: %s kB, %d hash calls; outer circuit %.1f times the built one's %d calls" % (ell, kb(ell * PLANES * 32), c, (base[slots] - dig + c) / base[slots], base[slots]))
    room = 39910 - (base[1024] - dig); print("room of the four-proof class of 1,024 slots: %d signatures by hash calls alone" % (room * RATE / (PLANES * 32)))
    print("ML-KEM-768's modulus and errors, secret-key entries, bits, means only: most signers %d" % (3329 // 2 / (n * mabs(cbd(2)))))
    print("ML-DSA-65's modulus and errors, secret-key entries, bits, means only: signers x columns at most %d" % (q // 2 / (n * mabs(unif(4)))))
    print("built digests: module %s kB (%d calls), ring %s kB (%d calls)" % (kb(10272 * 8), dig, kb(2928 * 8), 2928 * 8 / RATE))


# ---------------------------------------------------------------- placement of keys by three choices
def table_cuckoo(trials=10000, seed=1):
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import maximum_bipartite_matching
    print("\n== keys placed at one of k positions read from the key (one in each part of the slots)")
    rng = np.random.default_rng(seed)
    for slots, keys, k in ((1008, 683, 3), (1008, 850, 3), (1008, 900, 3), (1008, 930, 3), (1008, 683, 2), (1008, 960, 4), (252, 200, 3), (252, 210, 3), (252, 230, 4)):
        part = slots // k; bad = 0
        for _ in range(trials):
            col = (rng.integers(0, part, size=(keys, k)) + part * np.arange(k)).ravel()
            m = maximum_bipartite_matching(csr_matrix((np.ones(keys * k, dtype=np.int8), col, np.arange(0, keys * k + 1, k)), shape=(keys, slots)), perm_type="column")
            bad += int((m < 0).any())
        small = math.log2(math.comb(keys, k + 1)) - k * k * math.log2(part)
        print("%d keys in %d slots, %d choices: %d of %d random lists have no placement; smallest obstruction 2^%.1f" % (keys, slots, k, bad, trials, small))
    for W in (1008, 4032):
        print("four keys with one triple at %d positions: about 2^%.1f key generations" % (W, math.log2(24 * (W // 3) ** 9) / 4))
        for s in (3, 30, 99): print("  %d keys inside %d positions that hold a chosen key's three: 2^%.1f key generations" % (s, s, math.log2(W ** 3 / s ** 2)))
    for pos, cap, keys, k in ((4032, 4, 15500, 2), (4032, 4, 15800, 2), (4032, 4, 16000, 3), (4032, 4, 16100, 3)):
        part = pos // k; bad = 0; tr = max(20, trials // 100)
        for _ in range(tr):
            c = rng.integers(0, part, size=(keys, k)) + part * np.arange(k); col = (c[:, :, None] * cap + np.arange(cap)).reshape(-1)
            m = maximum_bipartite_matching(csr_matrix((np.ones(len(col), dtype=np.int8), col, np.arange(0, len(col) + 1, k * cap)), shape=(keys, pos * cap)), perm_type="column")
            bad += int((m < 0).any())
        print("%d keys, %d positions in each of %d blocks, %d choices: %d of %d random lists have no placement" % (keys, pos, cap, k, bad, tr))

# ---------------------------------------------------------------- toys at full degree: the algebra of rerandomized entries and of the block and tree
def rot(a):
    m = np.empty((n, n), dtype=np.int64)
    for i in range(n): m[:, i] = np.concatenate([-a[n - i:], a[:n - i]])
    return m
def draw(rng, d, shape): return rng.choice(list(d.keys()), p=list(d.values()), size=shape).astype(np.int64)
def mul(small, big, Q): return rot(small) @ big % Q          # small coefficients times residues
def l1_range(row, bound):
    """least value, at each coefficient, of sum_c row_c * x_c over digits in [0, bound], and the width"""
    lo = sum(np.minimum(rot(e), 0).sum(axis=1) for e in row) * bound; return lo, sum(np.abs(e).sum() for e in row) * bound
def toy_rerand(seed=2, r=14, w=2, m0=764, keys=3, star=1):
    rng = np.random.default_rng(seed); Q = P; step = Q // 128; rl = {-1: 3 / 16, 0: 10 / 16, 1: 3 / 16}
    a = rng.integers(0, Q, size=(r, m0, n)); s = draw(rng, cbd(1), (w, r, n)); e = draw(rng, cbd(6), (w, m0, n))
    S = np.concatenate([a, np.stack([(sum((rot(s[c, t]) @ a[t].T % Q).T for t in range(r)) + e[c]) % Q for c in range(w)])])
    M, N = [], []
    for j in range(keys):
        R = draw(rng, rl, (w, m0, n)); m = np.zeros((r + w, w, n), dtype=np.int64); nz = np.zeros((w, w, n), dtype=np.int64)
        for c in range(w):
            for i in range(m0):
                T = rot(R[c, i]); m[:, c] = (m[:, c] + (T @ S[:, i].T % Q).T) % Q; nz[:, c] += (T @ e[:, i].T).T
        if j == star:
            for c in range(w): m[r + c, c, 0] = (m[r + c, c, 0] + step) % Q
        M.append(m); N.append(nz)
    x = rng.integers(0, 128, size=(keys, w, n)); ct = sum(np.stack([sum(mul(x[j, c], M[j][t, c], Q) for c in range(w)) % Q for t in range(r + w)]) for j in range(keys)) % Q
    def dec(sec):
        out = []
        for c in range(w):
            ph = (ct[r + c] - sum(mul(sec[c, t], ct[t], Q) for t in range(r))) % Q
            lo, _ = l1_range([N[j][c, d] for j in range(keys) for d in range(w)], 127); out.append((ph - lo) % Q // step)
        return np.stack(out)
    good = (dec(s) == x[star]).all(); bad = (dec(s[::-1]) == x[star]).all()
    print("toy, rerandomized entries: decodes %s; with the secrets swapped %s; noise sd %.0f" % ("pass" if good else "FAIL", "decodes (FAIL)" if bad else "fails, as it must", np.std(np.stack(N))))
    return good and not bad
def toy_onion(seed=3, r=5, w=4, block=4, levels=2, star=13):
    rng = np.random.default_rng(seed); Q = q; step = Q // 4; rho = r + w; L = 23; s = draw(rng, unif(4), (w, r, n))
    def samples(k):
        a = rng.integers(0, Q, size=(r, k, n)); e = draw(rng, unif(4), (w, k, n))
        return np.concatenate([a, np.stack([(sum((rot(s[c, t]) @ a[t].T % Q).T for t in range(r)) + e[c]) % Q for c in range(w)])]), e
    tab, te = samples(block * w); i0 = star % block
    for c in range(w): tab[r + c, i0 * w + c, 0] = (tab[r + c, i0 * w + c, 0] + step) % Q
    sel = []
    for lv in range(levels):
        C, e = samples(rho * L); sel.append((C, e, (star // block >> lv) & 1))
    x = rng.integers(0, 4, size=(block << levels, w, n))
    def digest(flip):
        cts = [np.stack([sum(mul(x[b * block + i, c], tab[t, i * w + c], Q) for i in range(block) for c in range(w)) % Q for t in range(rho)]) for b in range(1 << levels)]
        for lv, (C, e, bit) in enumerate(sel):
            C = C.copy()
            if bit ^ (flip == lv):
                for t in range(rho):
                    for k in range(L): C[t, t * L + k, 0] = (C[t, t * L + k, 0] + (1 << k)) % Q
            nxt = []
            for u in range(0, len(cts), 2):
                d = (cts[u + 1] - cts[u]) % Q; y = [(d[t] >> k) & 1 for t in range(rho) for k in range(L)]
                nxt.append((cts[u] + sum((rot(y[k]) @ C[:, k].T % Q).T for k in range(rho * L))) % Q)
            cts = nxt
        return cts[0]
    def dec(ct):
        out = []
        for c in range(w):
            lo = l1_range(te[c], 3)[0] + sum(l1_range(e[c], 1)[0] for _, e, _ in sel)
            out.append((ct[r + c] - sum(mul(s[c, t], ct[t], Q) for t in range(r)) - lo) % Q // step)
        return np.stack(out)
    good = (dec(digest(-1)) == x[star]).all(); bad = (dec(digest(0)) == x[star]).all()
    print("toy, block and tree: decodes %s; with one selector bit flipped %s" % ("pass" if good else "FAIL", "decodes (FAIL)" if bad else "fails, as it must"))
    return good and not bad
def monomial(r, w, b, eta, lam, ell):
    """each column is a sum of m0 samples, each times a private +-X^a; differences of such factors are units, so this is a universal hash"""
    B = 2 ** b - 1; D = math.ceil(PLANES / b); g = math.ceil(D / w); e = cbd(eta)
    m0 = math.ceil((n * (r + w) * math.log2(P) + 2 * (128 + lam + math.log2(w))) / 9)
    op2 = n * var(e) * brentq(lambda t: t - m0 - m0 * math.log(t / m0) - (FAIL * LN2 + math.log(128 * w)), m0, 1e7)
    top1 = l1_secret(e, 1, w * m0); gx = lambda x: (math.cosh(min(x, 300)) - 1) / (x * x / 2)
    W = chernoff(lambda c: ell * w * (c * B) ** 2 / 2 * op2 * gx(c * B * top1), ell * w * n * LN2 + ln_sets(lam, ell) + math.log(w) + FAIL * LN2, B * 100)
    return m0, g * r + D, (W + (n * r + 1) * 4195894) / (P // (B + 1)), math.sqrt(m0 * var(e))
def table_rerand64():
    print("\n== rerandomized entries at 8-byte addresses, and with the published corollary's count of samples")
    for r, b, eta, lam in ((14, 7, 6, 64), (14, 8, 2, 64), (14, 8, 3, 64), (16, 8, 2, 64)):
        x = rerand(r, 2, b, eta, 3 / 16, lam, 4032, keep=True)
        print("rank %d, bits %d, CBD%d, address %d bits: samples %d, elements %d, %s kB, width/step %.3f" % (r, b, eta, lam, x["m0"], x["el"], kb(x["bytes"]), x["ratio"]))
    for r, b, lam in ((14, 8, 64), (14, 8, 256), (16, 8, 64), (16, 8, 256)):
        m0, el, ra, sd = monomial(r, 2, b, 6, lam, 4032)
        print("monomial factors, rank %d, bits %d, CBD6, address %d bits: samples %d, elements %d, %s kB, width/step %.3f, noise sd %.0f" % (r, b, lam, m0, el, kb(768 * el), ra, sd))
    for lam, pp in ((64, 1 / 4), (256, 1 / 4), (256, 1 / 3)):
        x = rerand(14, 2, 7, 6, pp, lam, 4032, keep=True, simple=True)
        print("simple count, chance %.3f, rank 14, bits 7, CBD6, address %d bits: samples %d, %s kB, width/step %.3f, noise sd %.0f" % (pp, lam, x["m0"], kb(x["bytes"]), x["ratio"], x["sd"]))

if __name__ == "__main__":
    ok = controls()
    if PLANT: sys.exit(0 if not ok else 1)
    table_P(); table_q(); table_lpr(); table_rerand(); table_rerand64(); table_onion(); table_split(); table_misc(); table_cuckoo()
    ok &= toy_rerand(); ok &= toy_onion()
    sys.exit(0 if ok else 1)
