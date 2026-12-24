"""A cost model for Pingo on cores (ideas/test-hidden/pingo-on-cores.md), on the counts of the engine on seeds and in the model of Pingo with helpers ahead.
sized_pingo_helped.py takes its definitions. A run checks the model against printed figures of other designs.

Run:  python3 glaze_cores_costs.py
      python3 glaze_cores_costs.py --controls   lengthens each shift by a fifth, takes the limit 2,048 on challenges for the cap, raises the given pass rate
                                                to the power 1.2 and lets a bundle go on after a call; the five checks must then fail

An entry gives kB sent by the busiest party (by a helper) / kB received by a signer for a later signature, at a mean number of rounds
after the message. The search runs over places, cells, tops, widths and schedules (K tops at once, J low parts at once, stages).
"""
import contextlib
import io
import sys
from functools import lru_cache
from math import ceil, comb, exp, expm1, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.special import ndtr

import _cores as CO
import _wider_check as W
from _local_cores import RHO1, hints, session

HERE, Q, STRETCH, bad = Path(__file__).resolve().parent, CO.Q, 1.2 if "--controls" in sys.argv else 1.0, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def part(name, mark):
    space = {"__file__": str(HERE / name), "__name__": name}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE / name).read_text().split(mark)[0], space)
    return space


PK, NU, AH = part("seed_packed_costs.py", "pair = lambda"), part("nunatak_cores_costs.py", "show = lambda x"), part("helpers_ahead_costs.py", 'print("1. The model')
Seeds, Slots, Packed, Dealt = PK["SE"]["Cores"], PK["Slots"], PK["Packed"], PK["DE"]["Dealt"]


def caps(limit, count=1000, moves=8):
    """The cap of the key check on five polynomials at the tails 10^-1 to 10^-10, by multilevel splitting."""
    rng = np.random.default_rng(1)
    stat = lambda x: (lambda g: g.mean(1) + sqrt(2 * limit) / 49 * g.std(1))((x ** 2).sum(3).mean(2) / 2)
    x = rng.standard_normal((count, 128, 5, 2), dtype=np.float32)
    s, out, step = stat(x), [], 0.25
    for _ in range(10):
        out.append(float(np.quantile(s, 0.9)))
        keep = rng.choice(np.flatnonzero(s >= out[-1]), count)
        x, s = x[keep], s[keep]
        for _ in range(moves):
            y = np.float32(sqrt(1 - step ** 2)) * x + np.float32(step) * rng.standard_normal(x.shape, dtype=np.float32)
            t = stat(y)
            ok = t >= out[-1]
            x[ok], s[ok], step = y[ok], t[ok], step * (1.1 if ok.mean() > 0.4 else 0.9)
    return out


CAP, ADMITTED = caps(1700), 0.985      # the share of challenges under the limit 1,700 (local_cores_tables.py)
level = lru_cache(None)(lambda T, cheats, b: W.level(T, cheats, b, W.MASS))
KNOTS = (0.012, 0.025, 0.05)


def test(T, f, h, key, rho1, sigma, exact=False):
    """B, the level and the chance that filter and test pass, for T makers of whom h are surely honest."""
    cap, v1, cheats = float(np.interp(-np.log10(0.02 / key["rests"]), range(1, 11), CAP)), sigma ** 2 / T, min(f, T - 1)
    b = ceil(1e4 * STRETCH * sqrt(49 * 1280 * key["variance"] * key.get("cap", cap) * rho1 ** 2 / v1 * 1.002 / (1 - 32 * 1183 ** 2 / (h * v1)))) / 1e4
    top = level(T, cheats, b) if exact else np.interp(log(b), np.log(KNOTS), [level(T, cheats, x) / x for x in KNOTS]) * b
    top = ceil(100 * top * key.get("more", 1)) / 100
    return b, top, key.get("bits") or ADMITTED * exp(-top) * -expm1(-W.WINDOW)


def busiest(e, items, online, fx, per, every, signer, helper, share):
    """kB from a signer and from a helper if inputs (and gates, beside spare preparers) go where the load is least; kB received; seconds."""
    p, H = lambda key: sum(l[key] * c * n for l, c, n in items), e.M - e.T
    sh, sg = p("show") * e.show / 8, share * p("signer") / 8 + online + signer
    pool, cap = e.win * sh + p("deal") / 8, sh + sum(l["deal"] * c * n / l["dealers"] for l, c, n in items if l["dealers"]) / 8
    own = sum(l["deal"] * c * n for l, c, n in items if not l["dealers"]) / 8 / e.T
    base, low = p("every") / 8 + p("masks") * e.mask / 8 + fx["sent"] * per + every, (sh if e.win == e.M else 0) + own
    x = min(max((pool + H * (helper - sg)) / e.M, low, (pool - H * cap) / e.T), cap + own) if H else pool / e.M
    return ((base + sg + x) / 1e3, (base + helper + (pool - e.T * x) / H) / 1e3 if H else 0, *CO.Engine.total(e, items, 0, fx, per)[1:])


PLANS = [(1, 1, 6), (1, 1, 3), (2, 1, 3), (3, 1, 3), (4, 1, 3), (6, 1, 3), (8, 1, 3), (3, 1, 2), (4, 1, 2), (6, 1, 2), (8, 1, 2), (4, 1, 1), (6, 1, 1), (8, 1, 1), (6, 2, 1), (8, 2, 1), (12, 2, 1), (12, 3, 1), (16, 3, 1)]


def rows(e, key, alone=True, active=None, size=128, tops=("binary", "ring"), margin=None, bundle=True, a=None, first=False, pingo=1, exact=False, extra_attempt=0, after=4, plans=PLANS, only=None):
    """alone: f + 1 sign after the helpers have left deposits. A call then closes the other attempts of its bundle.
    Else 2f + 1 or more check the scores after the message, and a value on seeds is priced at 32 bytes, also above 17 holders. only: one profile."""
    T, f, found, res = e.T, e.f, [], []
    A = active or T
    h, share, word = max(A - f, 1), A / T, 34 if f > 8 else 32
    for top in tops:
        for b in (18, 19):
            m = min(e.matrices(), key=lambda m: e.total([(e.core(b, m, top), 1, 1536)])[0] * (1 + CO.cut(m["weight"], b) * 1536 / Q))
            for r, r2 in ((11, 9), (11, 10), (10, 10), (10, 9)):
                for pre, low, masks in e.digits(r2):
                    core, att = e.core(b, m, top, pre), e.attempt(r, r2, top, low, masks)
                    joint = comb(e.M, f) * 255 / 12 / 256 if top == "ring" and e.g is None else 0
                    spread, lost = sqrt(A * 1200 ** 2 / h + CO.noise(A, r, r2) ** 2 + joint), core["cut"] + 16
                    for eta, rho1 in key["widths"]:
                        edge = margin[eta] if margin else 49 * eta
                        window, hint = (1 - (32 * edge + lost) / Q) ** 1536, hints(round(spread, -2), round(edge + lost / 32, -1))[0]
                        for sigma in key.get("sigmas", (112000, 118000, 124000, 130000)):
                            fit = (1 - 2 * ndtr(-(2 ** 19 - 196) / sigma)) ** 1280 * hint
                            profile = repr((top, b, r, r2, pre, low, masks, eta, sigma))
                            if only in (None, profile):
                                found.append((top, b, r, r2, core, att, eta, rho1, sigma, window, fit, *test(A, f, h, key, rho1, sigma), profile))
    gates = e.show * e.win / e.M
    rough = lambda x: ((x[5]["show"] * gates + x[5]["signer"] + 4) / x[13] + 0.7 * (x[4]["show"] * gates + x[4]["deal"] / e.M + 23)) / (x[9] * x[10])
    for top, b, r, r2, core, att, eta, rho1, sigma, window, fit, B, lv, bits, profile in (y for t in tops for y in sorted((x for x in found if x[0] == t), key=rough)[:8]):
        if exact:
            B, lv, bits = test(A, f, h, key, rho1, sigma, True)
        chain, void = ceil((lv + 7.5) / log(2)) + 1, A * 1536 / Q
        for K, J, stages in plans:
            n = dict(session(bits, window, fit, K, J, stages, alone))
            tries, calls = n["attempts"] / (1 - void) ** (K if bundle and alone else 1), n["releases"]      # a void attempt closes its bundle
            made, count = n["cores"] + tries * void, size
            if first:      # each attempt of the first batch has a new core, later batches replace what was spent, and the pool is made for this signature
                count, made = K, K + max(1 - K / tries, 0) * made
            d = W.Design(2 * f + 1 if alone else T, f, A, load=1, gates=False, kappas=1, pool=ceil(3 * tries) if first else 4000, a=a)
            per, (coin, fixed, proof, keys, twin), (last, late) = tries / count, d.parts(chain, K, 13), e.check(top)
            fx = e.batch(1536 * (core["rows"] * made + att["rows"] * tries) / per, 1536 * core["leaves"] * made / per, (top == "ring") * 1536 * (3 * made + tries) / per)
            if alone:
                one, tags, kappa = CO.E * T * (2 * f + 1) / e.M, e.tags_ahead(top), 128 * d.entry_bits(14) / 8
                tags = one + (tags - one) / (K if bundle else 1)
                fx["sent"], fx["stream"] = fx["sent"] + count * tags, fx["stream"] + count * tags * 8 * e.keys
                hit = calls * K / tries
                need = lambda mm: calls / (1 - (1 - hit) ** mm)
                series, leaves = (calls, d.pool) if first else min(((need(mm), need(mm) * mm * K) for mm in range(1, 40)), key=lambda x: x[0] * 100 * word * T + x[1] * 110)
                levels = ceil(log(max(4, 30 * d.pool * series / leaves), 4))
                powers = levels * 6 * word + 4 * word * (2 * f + 1) + (levels + 5) * 64 * f
                every = pingo * (leaves * (coin[0] * gates + (fixed[0] - kappa + powers) / d.pool) + series * 30 * word)
                helper = pingo * (leaves * (32 + (word * (128 * T + 1) + 32 * (T + 1)) / d.pool) + series * (word * 100 * T + 32 * (T + 1))) * f / (e.M - T)
                signer = pingo * (leaves * (kappa + 64 * f) / d.pool + 64 * series) + extra_attempt * tries
                body = 64 * (ceil(log2(leaves / series)) - ceil(log2(K))) + 2 + 43 * word - 672
                online = tries * 770 + 4416 * n["cores"] + calls * (last + key["z"] + pingo * (proof[0] + body + (word + 32) * (T + 1) + word))
                rounds = n["rounds"] - n["checks"] + after * calls
                got = tries * (768 + 2 * T) + 4416 * n["cores"] + calls * (200 + pingo * f * (proof[1] + body)) + pingo * (leaves * (coin[1] + (fixed[1] - bool(a) * f * kappa + powers) / d.pool) + series * (30 * word + 64 * f))
            else:
                every, helper, signer, series = pingo * (tries * (coin[0] * gates + fixed[0] / d.pool + twin[0] / K * share) + calls * keys), 0, 0, 0
                online = tries * (192 * e.opening(4) + 2 * share) + 192 * e.opening(23) * n["cores"] + calls * (last + share * (pingo * proof[0] + key["z"]))
                rounds = n["rounds"] + (late - 1) * n["checks"]
                got = tries * (768 + 2 * A) + 4416 * n["cores"] + calls * last + pingo * (calls * (A - share) * (proof[1] + proof[2]) + tries * (coin[1] + fixed[1] / d.pool + twin[1] / K * A))
            x = busiest(e, [(core, made, 1536), (att, tries, 1536)], online, fx, per, every, signer, helper, share)
            res.append(dict(kB=max(x[:2]), helper=x[1], all=(T * x[0] + (e.M - T) * x[1]) / 1e3, plan=(K, J, stages), profile=profile, cells=tries * 0.192 * r, left=helper / 1e3, leaves=leaves / series if alone else 0,
                            core=e.total([(core, 1, 1536)]), down=x[2] + got / 1e3, secs=x[3], rounds=rounds, tries=tries, cores=made, series=series, after=online / 1e3, B=B, level=lv,
                            at=f"{top}, b {b}, cells {r}, {r2}, eta {eta}, sigma {sigma}, B {B}, level {lv}, test {bits:.3f}, window {window:.3f}, format {fit:.3f}, mean {1 / (bits * window * fit):.1f}, K {K}, J {J}, stages {stages}"))
    return res


pick = lambda res, rounds: min((x for x in res if x["rounds"] <= rounds), key=lambda x: x["kB"], default=None)
show = lambda x: "-" if x is None else "%.0f (%.0f)/%.0f at %.1f" % (x["kB"], x["helper"], x["down"], x["rounds"])
line = lambda name, res, at=(12, 15.5, 20, 40): print("  ", name, "|", " | ".join(show(pick(res, r)) for r in at), flush=True)
STOCK, FREE = [(4, sqrt(20 / 3))], [(x, RHO1[x]) for x in (3, 3.5, 4)]
triangle = lambda f, widths=STOCK, **k: dict(dict(widths=widths, variance=1.25 * (1 if widths is STOCK else 1.01), rests=f + 5, z=3680), **k)
ramp = lambda t, n, f: dict(widths=FREE, variance=W.ramp(t, n, f), rests=n * comb(n - 1, t - 1), z=3680)


def ahead(f, n, variance, key, rests):
    """Helpers ahead on the better of cells of 10 and 11 bits: the row, and kB at 12, 15.5 and 20 rounds, plain and with a centred row."""
    out = []
    for bits in (10, 11):
        r, c = (W.fit_row(W.Design(2 * f + 1, f, f + 1, load=1, gates=False, kappas=1), rests, variance, key, cells=(bits,), centred=x) for x in (False, True))
        AH["CELLS"] = 0.192 * bits
        at = lambda row: [round(max(AH["best"](AH["plans"](f, row, 4000, "coin", 34 if f > 8 else 32, f / (n - f - 1)), x)[1:3])) for x in (12, 15.5, 20)]
        out.append((r, at(r), at(c)))
    AH["CELLS"] = 1.92
    best = min(out, key=lambda x: x[1][1])
    return best[0], best[1], min(x[2] for x in out)


def flat(f, cap, count=4000):
    """The share of keys on pairs and a triangle whose shares all lie under a constant bound, in units of the mean of a corner."""
    rng, tw = np.random.default_rng(5), np.exp(1j * np.pi * np.arange(256) / 256)
    hat = np.fft.fft(rng.integers(-4, 5, (count, 3, 5, 256)) * tw)[..., 1:129]      # one root of each conjugate pair
    top = lambda x: (abs(x) ** 2).sum(-2).max(-1) / (1280 * 20 / 3 * 1.25)
    corners = np.max([top(hat[:, i] + hat[:, j] / 2) for i in range(3) for j in range(3) if i != j], 0)
    return float((corners <= cap).mean() * (top(hat[:, 0]) <= cap).mean() ** (f - 1))


print("1. Controls")
print("   caps at the tails 10^-1 to 10^-10:", " ".join("%.2f" % x for x in CAP))
check("the cap at the tail 0.002 is the 1.74 of local tests on cores, within 0.01", abs(float(np.interp(-np.log10(0.002), range(1, 11), CAP if STRETCH == 1 else caps(2048))) - 1.74) < 0.01)
check("the level of nine signers at B = 0.1324 is the printed 3.78", ceil(100 * level(9, 8, 0.1324 * STRETCH)) == 378)
local = dict(widths=[(3.5, 3.03)], variance=1 / 13, rests=25, z=3200, sigmas=(124000,), bits=0.300 ** STRETCH)
x = pick(rows(CO.Engine(25, 12, 25), local, alone=False, pingo=0, tops=("ring",)), 16)["kB"]
check("with the pass rate of local tests and no proofs, 25 signers send %.0f kB, within 2%% of the printed 125" % x, abs(x / 125 - 1) < 0.02)
r = W.fit_row(W.Design(17, 8, 9, load=1, gates=False, kappas=1), 13, 1.25, W.STOCK, cells=(10,), stretch=STRETCH)
x = max(AH["best"](AH["plans"](8, r, 4000, "coin"), 15)[1:3])
check("helpers ahead on pairs and a triangle send %.0f kB at 9 of 17 in 15 rounds, the printed 138" % x, abs(x - 138) < 1)
n = session(0.5, 0.5, 0.5, 4, 2, 1, STRETCH == 1)
check("a bundle makes one call at most: %.3f checks and %.3f releases for a signature, where half of the releases sign" % (n["checks"], n["releases"]), abs(n["checks"] - 2) + abs(n["releases"] - 2) < 1e-9 and n["releases"] * 4 / n["attempts"] < 1 - (1 - 0.25) ** 4 + 1e-9)
if STRETCH > 1:
    print(len(bad), "of 5 checks fail")
    sys.exit(len(bad) != 5)

sys.exit(1 if bad else 0)
