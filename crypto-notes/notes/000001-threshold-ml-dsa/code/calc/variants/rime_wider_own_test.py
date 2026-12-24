"""Rows and constants of Rime on a ramp with Rime's own test (proofs/rime-wider-own-test.md).

Run: python3 rime_wider_own_test.py   (about five minutes on one core)

Part 1 tests the premises on the key in exact fractions. Part 2 tests (C1) to (C4) and forms the terms of Theorem 1 at 400
bits, with the supremum in the mean cost bounded on cells, and prints them rounded up. Part 3 compares the thresholds of
the test with their true values. Part 4 runs the key check on fresh keys, and in exact integers on some rests. Part 5 prices
the rows by a model, and part 6 plays sessions with the test in exact integers into a stock verifier. Its key comes from one
sum of pieces, responses carry no masks, and rounded normal values stand in for Sample.
"""
import itertools
import sys
from fractions import Fraction as Fr
from math import ceil, comb, isqrt, lcm

import numpy as np
from mpmath import exp, log, mp, mpf, pi, sqrt
from scipy.stats import binom

import rime_wider_rime_rows as rr

_keycheck, _mldsa, _steer, constants = (rr.load(x) for x in ("_keycheck", "_mldsa", "_steer", "constants"))
mp.prec = 400
PS, Q, A, QS, ES, D0, V0 = rr.PS, _mldsa.Q, 4096, mpf(2)**64, constants.ES, constants.D0, 2 * 1183**2
_steer.FILTER[65] = 1250
RHO2 = (Fr("7.04")**2 * 2**20, Fr("1.403")**2 * 2**20)
# T, N, f, group size (0: none), variances of a piece and of a noise in squared steps of the grid, weights in units of 2^-20,
# V, K, ln M in units of 10^-4, nom, tilt, Omega_0 in hundredths, nb
ROWS = (
    (3, 5, 1, 0, (12992277, 516007), (), (), 128000000, 3, 3030, 171800000000000, 36, 3659, 18),
    (5, 7, 2, 2, (6610000, 262526), (218786090, 8689399), (75611, 47347), 86000000, 5, 3120, 119000000000000, 36, 3690, 18),
    (7, 10, 3, 3, (8738330, 347056), (28620558, 1136706), (231694, 112516, 77813), 66500000, 10, 3210, 360400000000000, 34, 3685, 19),
)
bad = 0


def check(text, holds):
    global bad
    bad += not holds
    print(("ok   " if holds else "FAIL ") + text, flush=True)


def up(x, digits=1):
    return "%.*f" % (digits, ceil(float(x) * 10**digits) / 10**digits)


lg = lambda x: log(x, 2)
bits = lambda x: (x - 1).bit_length()      # the least integer at or above log2 x


class Row:
    def __init__(r, t, n, f, s, piece, noise, beta, v, k, ln_m, nom, tilt, budget, nb):
        r.t, r.n, r.f, r.s, r.piece, r.noise, r.beta, r.v, r.k, r.nom, r.tilt, r.nb = t, n, f, s, piece, noise, beta, v, k, nom, tilt, nb
        r.g = n - t + 1
        r.l = lcm(*range(1, min(r.g, t) + 1))
        r.d = 1024 * r.l
        r.z = 64 * r.d**2 * v
        r.ln_mz, r.off = r.z * ln_m // 10**4, -ceil(Fr(budget, 100) * 2**30)
        r.nd, r.nc = 2 * bits(r.d) * (r.z >= 2**46), max(64, bits(r.z) + 6)
        r.hid = isqrt(t * v + t * 4**13 // 12) + 1
        r.name = "%d of %d, f = %d" % (t, n, f)
        sets = list(itertools.combinations(range(n), r.g))
        groups = list(itertools.combinations(range(n), s)) if s else []
        r.places = [(S, i) for S in itertools.combinations(range(n), t) for i in S]
        r.x = np.array([[r.l // len(set(u) & set(S)) if i in u else 0 for u in sets] for S, i in r.places], float)
        r.b = np.array([[beta[len(set(G) & set(S)) - 1] if i in G else 0 for G in groups] for S, i in r.places], float).reshape(len(r.places), -1)
        r.inside = np.array([[set(G) <= set(u) for u in sets] for G in groups], float).reshape(-1, len(sets))

    def key(r, rng):
        """The sum of the pieces, and the scaled share and rest of each place, as ShareAndRest forms them."""
        draw = lambda count, var: np.rint(rng.standard_normal((count, 2816)) * np.sqrt(rr.by_block(*var)))
        p = draw(r.x.shape[1], r.piece)
        share = r.x @ p
        acc = r.b @ (r.inside @ p + draw(r.b.shape[1], r.noise)) if r.s else 0 * share
        return p.sum(0).astype(np.int64), share, share - np.floor((r.l * acc + 2**19) / 2**20)

    def passes(r, rest, cut=1.0):
        spec, big = rr.spectra(rest)
        return bool(big.max() < 2**r.nb and rr.statistic(spec / r.nom, r.tilt).max() <= -r.off / 2**30 * cut)


rows = [Row(*x) for x in ROWS]
print("1. The key: hidden pieces H, the variance of the hidden sum less 1 in each part, kappa in steps of the grid, log2 Lambda_emb")
for r in rows:
    r.h, r.groups = comb(r.n - r.f, r.g), comb(r.n - r.f, r.s) * (r.s > 0)
    seen = [Fr(comb(r.g, r.s)**2, r.groups * x) for x in r.noise] or [0, 0]
    kept = lambda scale: [1 / (rho * (1 / (r.h * v * scale) + e)) - 1 for rho, v, e in zip(RHO2, r.piece, seen)]
    kappa2 = min(1 / (Fr(1, v) + e) for v, e in zip(r.piece, [Fr(comb(r.g, r.s), x) for x in r.noise] or [0, 0]))
    r.emb = 2816 * (3 * r.h * 3 * exp(-pi**2 * mpf(kappa2.numerator) / kappa2.denominator) + mpf(2)**mpf("-112.8"))
    check("%s: H %d; %+.1e, %+.1e; %d; %s" % (r.name, r.h, *kept(Fr(1)), isqrt(int(kappa2)), up(lg(r.emb))), min(kept(Fr(1))) >= 0 and r.emb <= mpf(2)**-101)
    check("   control: pieces with 1%% less variance keep %+.1e, under 0" % max(kept(Fr(99, 100))), max(kept(Fr(99, 100))) < 0)


def terms(r, spoil=1, k=None):
    k, ln_m, zeta, budget = k or r.k, mpf(r.ln_mz) / r.z * spoil, mpf(1183**2) / r.v, mpf(-r.off) / 2**30
    m, nu0, m0 = exp(ln_m), sqrt(mpf(2 * r.nom) / r.z), budget / r.tilt
    xmax = m0 + mpf(50) / 336 * (4 - m0) + mpf(286) / 336 * mpf("0.01") / r.tilt + mpf(2)**-20
    g = lambda x: constants.costs(nu0 * sqrt(x), ln_m, zeta)[1]
    cells, sup = [(xmax * i / 64, xmax * (i + 1) / 64) for i in range(64)], mpf(0)
    best = max(g(hi) * exp(-r.tilt * hi) for lo, hi in cells)
    while cells:      # G grows, so a cell is bounded by G at its right end and the weight at its left end
        lo, hi = cells.pop()
        right = g(hi)
        best = max(best, right * exp(-r.tilt * hi))
        if right * exp(-r.tilt * lo) <= best * mpf("1.0005"):
            sup = max(sup, right * exp(-r.tilt * lo))
        else:
            cells += [(lo, (lo + hi) / 2), ((lo + hi) / 2, hi)]
    mean, numax = 8 * ES * exp(budget + mpf("0.01")) * sup, nu0 * sqrt(xmax)
    clip, _, flag, rel = constants.costs(numax, ln_m, zeta)
    psi = max(h * m**(1 - h) for h in range(r.t - r.f, r.t + 1))
    lam = (1 + mpf(2)**-74)**8 * QS * k * (psi * exp(256 * r.t * rel + 2 * A * clip) * (mean + 3 * A * A * D0 * D0) + r.t * (flag + A * (ES - 1)))
    one = 2816 * mpf(2)**mpf("-92.43") + mpf(2)**mpf("-118.1")
    lam_s = (r.t * QS * k + r.h + r.groups) * one + (4 * r.t**2 * QS * 1280 + comb(r.n, 2) * 1536) * mpf(2)**mpf("-105.1")
    return dict(m=m, nu0=nu0, numax=numax, clip=clip, flag=flag, rel=rel, mean=mean, lam=lam, lam_s=lam_s, budget=budget)


print("2. The terms at order 4,096 and 2^64 sessions")
for r in rows:
    x = r.x_ = terms(r)
    r.m = float(x["m"])
    print("%s: D %d, log2 Z %.1f, n_D %d, n_c %d, hid %d, lnMZ %d, off %d" % (r.name, r.d, lg(r.z), r.nd, r.nc, r.hid, r.ln_mz, r.off))
    ranged = all(Fr(1, 4) <= a <= 496 * 4**12 and Fr(1, 4) <= b <= 496 * 4**10 for a, b in (r.piece, r.noise or r.piece, (32 * r.v, r.v)))
    check("   (C1) to (C4)", 2**30 <= r.z <= 2**70 and x["m"] > 1 and 1 <= r.tilt <= 64 and r.nom >= 1 and x["budget"] < 4 * r.tilt and 2 * r.nb <= r.nd + 29
          and x["clip"] <= 0.5 and ES * x["m"] * exp(x["numax"]**2) <= 6 and r.v > V0 and 2 * r.k + 3 > r.t and ranged)
    print("   M %.4f, nu_0 %.4f, nu_max %s; log2 of clip %s, flag %s, release %s, mean %s" % (x["m"], x["nu0"], up(x["numax"], 4), *(up(lg(x[k])) for k in ("clip", "flag", "rel", "mean"))))
    gain = x["lam"] / A / log(2)
    check("   Lambda %s (at most 1,635), Lambda_s %s; log2 of e^(Lambda/a) %s, and with the factor of the released win %s"
          % (up(x["lam"], 0), up(x["lam_s"], 5), up(gain, 2), up(gain + lg(1 + ES**2 / (x["m"] - 1)), 2)), x["lam"] <= 1635 and x["lam_s"] < 0.001)
    check("   control: with ln M lowered by 2%%, Lambda is %s, over 1,635" % up(terms(r, mpf("0.98"))["lam"], 0), terms(r, mpf("0.98"))["lam"] > 1635)


def thresholds(z, count, w):
    p = u = 2**w
    for i in range(1, 9):
        u = -u // (z * i)
        p += u
    p, out = p - 32, []
    for _ in range(count):
        out.append(p >> w - 64)
        p = p * p >> w
    return out


print("3. Thresholds: the gap under 2^64 exp(-2^m / Z), which must lie in [0, 1 + 2^-111)")
gaps = lambda z, count, w: [2**64 * exp(-mpf(2)**m / z) - p for m, p in enumerate(thresholds(z, count, w))]
for name, z, nd in [(r.name, r.z, r.nd) for r in rows] + [("Z = 2^30", 2**30, 0), ("Z = 2^46 - 1", 2**46 - 1, 0), ("Z = 2^70", 2**70, 40)]:
    x = gaps(z, max(64, bits(z) + 6), 256 + nd)
    check("%s: least %.4f, largest %.4f" % (name, min(x), max(x)), min(x) >= 0 and max(x) < 1 + mpf(2)**-111)
check("control: at 112 binary places the largest gap at 7 of 10 is %.0f" % max(gaps(rows[2].z, rows[2].nc, 112)), max(gaps(rows[2].z, rows[2].nc, 112)) > 2)
lost = lambda z: max(n * (1 + mpf(2)**-111) * exp(-mpf(2**(n - 1) - 1) / z) for n in range(1, bits(z) + 7))
check("the bound on the loss of a product, in units of 2^-64: %s at the rows and %s at Z = 2^70 (at most 64); control: %s at 2^71"
      % (", ".join(up(lost(r.z)) for r in rows), up(lost(2**70), 2), up(lost(2**71), 2)), lost(2**70) <= 64 < lost(2**71))


def exact(r, rest, high, low):
    """tilt mean + bound of the key check in integers, with line 3 at these shifts, in units of 2^-30."""
    gram = [0] * 256
    for l, p in enumerate(rest.astype(np.int64).reshape(11, 256).tolist()):
        p = [4 * x for x in p] if l >= 5 else p
        gram = [a + (1 + (l >= 5)) * b for a, b in zip(gram, _keycheck.negacyclic(p[:1] + [-x for x in p[:0:-1]], p))]
    un = [a * (2**high // r.nom) >> low for a in gram[:128]]
    mean, a, bound = (49 * un[0] >> 10) + 1, [r.tilt * x >> 10 for x in un[1:]], 0
    assert 2 * 112896 * sum(x * x for x in un[1:]) >> 20 < (4 * 2**30 - mean)**2
    for i in range(49, 1, -1):
        assert max(map(abs, a)) <= 2**27
        f = [0] + a + [0] + [-x for x in a[::-1]]
        sq = _keycheck.negacyclic(f, f)[:128]
        cut = 2 * isqrt(sq[0] // 255) * _keycheck.CUT[i - 2] >> 8
        e = (i - 1) * cut + 2 * sum(max(2 * abs(x) - cut, 0) for x in a)
        assert e <= 2**33
        sc = (2 * _keycheck.psi(e) * (2**40 // (257 - i) + 1) >> 40) + 1
        bound += (i - 1) * ((sc * sq[0] >> 60) + 1)
        a = [x + (sc * y >> 60) for x, y in zip(a, sq[1:])]
    return r.tilt * mean + bound


print("4. The key check")
for r, keys in zip(rows, (1000, 400, 250)):
    rng = np.random.default_rng([4, r.t])
    rests = [r.key(rng)[2] for _ in range(2)]
    real = rr.statistic(rr.spectra(rests[0][:2])[0] / r.nom, r.tilt)
    near = max(abs(exact(r, x, 88 + r.nd, 48 + r.nd) / 2**30 - y) for x, y in zip(rests[0], real))
    far = abs(exact(r, rests[0][0], 56, 16) / 2**30 - real[0])
    check("%s: integers and reals differ by under 1e-4 on two rests; control: by over 1e-3 with a reciprocal of 56 bits" % r.name, near < 1e-4 and far > 1e-3)
    passed = sum(r.passes(r.key(rng)[2]) for _ in range(keys))
    check("   %d of %d fresh keys pass on all %d rests (at least %d); control: a bound cut by 10%% passes neither of two"
          % (passed, keys, len(r.places), binom.ppf(0.001, keys, 0.98)), passed >= binom.ppf(0.001, keys, 0.98) and not any(r.passes(x, 0.9) for x in rests))


def price(k, accept, fit):
    """Bytes that a signer sends for a signature, sessions and rounds after the message, with heads and cells of 10 bits."""
    j = np.arange(k + 1)
    p, asked = binom.pmf(j, k, accept), np.minimum(j, 2)
    s = 1 / (1 - p @ (1 - fit)**asked)
    return s * (19 + 64 + 1920 * k + 67 + 48 + 67 + ceil(k / 8) + 67 * (1 - p[0]) + 3680 * (p @ asked)), s, s * (4 - p[0]) - 1


def rate(t, v):
    """The share of accepted attempts that fit the format."""
    return float(_steer.hint_rate(PS, isqrt(t * v + t * 4**13 // 12) + 1, 500, t).mean()) * _steer.z_rate(PS, (32 * v * t)**0.5)


print("5. Prices by the model: attempts; kB, sessions and rounds after the message")
for t, v, k, p, seen in ((7, 66500000, 6, 0.7794, 24.6), (9, 55500000, 9, 0.7911, 35.8)):
    x = price(k, p**t, rate(t, v))[0] / 1e3
    check("control: the matched row for %d signers gives %.1f kB, within 3%% of the measured %.1f" % (t, x, seen), abs(x / seen - 1) < 0.03)
for r in rows:
    r.fit = rate(r.t, r.v)
    r.cost = price(r.k, r.m**-r.t, r.fit)
    print("%s: share that fits %.2f; %.1f; at K = %d %.1f, %.2f, %.1f; at K = %d %.1f, %.2f, %.1f"
          % (r.name, r.fit, r.m**r.t / r.fit, r.k, r.cost[0] / 1e3, *r.cost[1:], r.k - 1, price(r.k - 1, r.m**-r.t, r.fit)[0] / 1e3, *price(r.k - 1, r.m**-r.t, r.fit)[1:]))


def accept(r, table, y, w, rng):
    dot = lambda a, b: sum(int(x) for x in (a.reshape(-1, 64) * b.reshape(-1, 64)).sum(1))
    e = 2 * r.d * (dot(y[:1280], w[:1280]) + 8 * dot(y[1280:], w[1280:])) + dot(w[:1280], w[:1280]) + 2 * dot(w[1280:], w[1280:]) + r.ln_mz
    coins = rng.bytes(8 * r.nc)
    return e <= 0 or (e < 2**r.nc and all(int.from_bytes(coins[8 * m:8 * m + 8], "little") < table[m] for m in range(r.nc) if e >> m & 1))


def play(r, signatures):
    rng, table = np.random.default_rng([6, r.t]), thresholds(r.z, r.nc, 256 + r.nd)
    image = lambda a, x: (_mldsa.mat_vec(a, x[:1280], _mldsa.ZETAS) + x[1280:]) % Q
    sigma, scale = np.sqrt(rr.by_block(32.0 * r.v, 1.0 * r.v)), rr.by_block(1, 4)
    tests = passed = sent = good = forged = 0
    for n in range(signatures):
        if n % 25 == 0:
            total, share, rest = r.key(rng)
            while not r.passes(rest):
                total, share, rest = r.key(rng)
            rho = rng.bytes(32)
            a, phi = _mldsa.expand_a(PS, rho), total[:1280] % 1024 * pow(1024, -1, Q) % Q
            t1, t0 = _mldsa.power2round(image(a, total >> 10))
            pk, steer = _mldsa.pk_encode(rho, t1), _steer.Key(PS, a, t0, r.hid)
        at, msg, sig = r.t * int(rng.integers(len(r.places) // r.t)), rng.bytes(16), None
        xs = [share[at + i, :1280].astype(np.int64) % Q * pow(r.d, -1, Q) % Q for i in range(r.t)]
        rs = [rest[at + i].astype(np.int64) * scale for i in range(r.t)]
        while sig is None:
            hot = []
            for _ in range(r.k):
                y = np.rint(rng.standard_normal((r.t, 2816)) * sigma).astype(np.int64)
                cells = sum((w + (w >> 10)) >> 13 for w in (image(a, x) for x in y)) % 1024
                pick = _steer.steer(steer, _mldsa.message_hash(pk, b"", msg), ((2 * cells + r.t) * Q >> 11) % Q)
                if pick:
                    flags = [accept(r, table, y[i], _mldsa.times(pick[3], rs[i]), rng) for i in range(r.t)]
                    tests, passed = tests + r.t, passed + sum(flags)
                    hot += [(y, pick)] * all(flags)
            sent += 19 + 64 + 1920 * r.k + 67 + 48 + 67 + ceil(r.k / 8) + 67 * bool(hot) + 3680 * len(hot[:2])
            for y, (u, w1, ctilde, c) in hot[:2]:
                z = u + y[:, :1280].sum(0) + sum(_mldsa.times(c, x) for x in xs) - _mldsa.times(c, phi)
                sig = sig or _steer.combine(PS, a, t1, w1, ctilde, c, z % Q)
        good += _mldsa.stock_verify(PS, pk, b"", msg, sig)
        forged += _mldsa.stock_verify(PS, pk, b"", msg + b"x", sig)
    return tests, passed, sent / signatures, good, forged


print("6. Sessions")
for r, signatures in zip(rows, (300, 150, 75)):
    tests, passed, sent, good, forged = play(r, signatures)
    spread = (1 / r.m * (1 - 1 / r.m) / tests)**0.5
    check("%s: %d of %d signatures verify, %d on another message; the test passed %.3f of %d, within 4 deviations of 1/M = %.3f; %.1f kB, within 12%% of the model"
          % (r.name, good, signatures, forged, passed / tests, tests, 1 / r.m, sent / 1e3),
          good == signatures and not forged and abs(passed / tests - 1 / r.m) < 4 * spread and abs(sent / r.cost[0] - 1) < 0.12)
sys.exit(bad > 0)
