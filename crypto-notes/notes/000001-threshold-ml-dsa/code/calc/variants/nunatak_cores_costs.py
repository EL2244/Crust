"""Bytes, rounds and margins of Nunatak on cores (ideas/test-opened/nunatak-cores.md), on the counts of _cores.py.

Run:  python3 nunatak_cores_costs.py

Each entry is kB sent by the busiest party / kB received for a later signature, with core-seconds and rounds after the message.
The search runs over places, cells, digits and matrices. The top of the next attempt opens one round ahead, so one attempt of each
signature is prepared in vain. The ring top is priced on seeds alone, since signers with tags need a shared dither. Section 3 is an estimate of the form with the hash left alone, which nunatak_plain_costs.py prices as written.
"""
import copy
import importlib
import sys
from math import ceil, comb, erfc, exp, log2, pi, sqrt
from pathlib import Path

from scipy.stats import poisson

from _cores import E, Q, Engine, noise, opened

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "margins"))
_coresvp = importlib.import_module("_coresvp")

G2, bad = 261888, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        bad.append(name)


def hints(spread, lost):
    """At most 55 hints, where c t0 has deviation 16,550."""
    s, a = sqrt(16550 ** 2 + spread ** 2), lost / 32
    return poisson.cdf(55, 1536 * s * (exp(-a * a / 2 / s / s) / sqrt(2 * pi) - a / s * erfc(a / s / sqrt(2)) / 2) / (G2 - a))


def price(e, b, bp, r, r2, m, top, digit, stages, parts=1, size=32, beta=196, among=None, first=0):
    T, (pre, low, masks) = e.T, e.digits(r2)[digit]
    c, y, a = e.core(bp, m, top, pre), e.nonce(b, m), e.attempt(r, r2, top, low, masks)
    lost, void = 32 * beta + c["cut"] + 16, T * 1536 / Q
    joint = comb(e.M, e.f) * 255 / 12 / 256 if top == "ring" and e.g is None else 0
    pw, ph, pz = (1 - lost / Q) ** 1536, hints(sqrt(noise(T, r, r2) ** 2 + joint), lost), (1 - (16 * beta + y["cut"]) / Q) ** 1280
    A, n = 1.003 / (pw * ph * pz), 1.003 / pz
    made, spent, nonces = (A + 1) / (1 - void), A * opened(pw, stages), n * opened(pz, parts)
    (tag_bytes, late), cores = e.check(top), spent + made * void
    on = 192 * ((A + 1) * 4 + spent * 23) + 160 * 23 * nonces + (n if parts == 1 else 1) * tag_bytes + 160 * ceil(log2(72 * T))
    if first:      # each attempt of the first batch has a new core and nonce, and later batches replace what was spent
        size, signs = first, 1 - (1 - 1 / A) ** first
        made, cores, nonces = first / signs, first * (1 + (1 / signs - 1) * cores / A), first * (1 + (1 / signs - 1) * nonces / A)
    per = made / size
    fx = e.batch((1536 * (cores * c["rows"] + made * a["rows"]) + 1280 * nonces * y["rows"]) / per, (1536 * cores * c["leaves"] + 1280 * nonces * y["leaves"]) / per,
                 (top == "ring") * 1536 * (made + 3 * cores) / per)
    fx["sent"] += size * e.tags_ahead(top)
    fx["stream"] += size * e.tags_ahead(top) * 8 * (e.elt if e.g else e.keys)
    if among:      # the signers of a batch rotate among this many approvers, and the others approve by a MAC, in one more round
        a, on, e = dict(a, signer=a["signer"] * T / among), on * T / among + 32 * T, copy.copy(e)
        e.T = among
    return (*e.total([(c, cores, 1536), (a, made, 1536), (y, nonces, 1280)], on, fx, per), 2 + spent * stages + nonces * parts + (parts > 1) + late + bool(among) if not first else 0, A, cores, nonces, on / 1e3, (b, bp, r, r2, m["k"]))


def best(e, top, stages, **kw):
    ms = e.matrices()
    ms = sorted(ms, key=lambda m: e.total([(e.core(18, m), 1, 1536)])[0])[:3] + ms[:1]
    return min(price(e, b, bp, r, r2, m, top, i, stages, **kw) for m in ms for bp in range(16, 20) for b in (18, 19, 20)
               for r, r2 in ((10, 9), (10, 10), (11, 9), (11, 10), (11, 11)) if r == 11 or e.T <= 8 for i in range(len(e.digits(r2))))


def plain(e, stages=3, size=32):
    """The hash left alone: an exact difference, masks in bits under the link, and j joint bits modulo q on the mask."""
    out, T, ms = [], e.T, e.matrices()
    jq = 23 * (1 + e.tq / (e.M - e.f) if e.g else e.win / e.M) / e.k
    for m in sorted(ms, key=lambda m: e.total([(e.core(17, m), 1, 1536)])[0])[:2] + ms[:1]:
        for bp in range(13, 19):
            for b in (17, 18, 19, 20):
                for W, j, Wp, joint in [(t >> j, j, Wp, z) for t, Wp in ((576, 9), (288, 18), (144, 36)) for j in range(5) if t >> j >= 18 for z in ((0, 1) if Wp == 9 else (0,))]:
                    c, y, a = e.core(bp, m), e.nonce(b, m), e.attempt(11, 11, "binary", bp, bp)
                    a.update(signer=23, deal=a["deal"] + T * ((0 if joint else 4) * e.inp + log2(Wp / 9) * e.rnd + (4 * e.inp + log2(W / 9) * e.rnd) * 1280 / 1536),
                             every=jq * (j * 1280 / 1536 + 4 * joint), leaves=T * 16, down=a["down"] + 12 + T * 8 + 23 * (j + 4 * joint) / e.k)
                    pw = (1 - (32 * 196 + max(c["cut"] + 16, 16 * (8 if joint else (Wp - 1) * T) + 15 * T + 16)) / Q) ** 1536
                    pz = (1 - (16 * 196 + max(y["cut"], 8 * (T * W + W * (2 ** j - 1) - 1023))) / Q) ** 1280
                    A, n, share = 1 / (pw * 0.985 * pz), 1 / pz, opened(pw, stages)
                    fx = e.batch(size * 1536 * (share * c["rows"] + a["rows"] + 40), size * 1536 * (share * c["leaves"] + a["leaves"] + 30))
                    fx["sent"] += 6000 * bool(j or joint) + size * e.tags_ahead("binary")
                    out.append(e.total([(c, A * share, 1536), (a, A, 1536), (y, n, 1280)], A * 192 * (4 + share * 23) + n * (3680 + 2 * E * (T - 1)) + 160 * (14 + 23 * bool(j)), fx, A / size)[0])
    return min(out)


show = lambda x: "%.0f/%.0f, %.2g s, %.1f rounds" % x[:4]
print("1. Control at the constants of the toy (13 leaders' summands, b 19 and 17, cells of 11 bits on a grid of 9, three stages)")
e = Engine(25, 12, 13)
x = price(e, 19, 17, 11, 9, e.matrices()[0], "binary", 0, 3)
check("%.2f attempts, %.2f cores and %.2f nonces lie within 5%% of the toy's 6.36, 4.32 and 1.69" % x[4:7], all(abs(u / v - 1) < 0.05 for u, v in zip(x[4:7], (6.36, 4.32, 1.69))))
check("with half of the margin the count of attempts misses by more than a third", price(e, 19, 17, 11, 9, e.matrices()[0], "binary", 0, 3, beta=98)[4] < 6.36 * 2 / 3)
SEEDS = [(f"{f + 1} of {2 * f + 1}, all seeds", Engine(2 * f + 1, f, f + 1), None) for f in (2, 3, 4, 6, 8, 10, 12)]
KEYS = [(f"13 of 25, keys of {g}", Engine(25, 12, 13, g), None) for g in (7, 5, 3, 2)] + [(f"9 of 17, keys of {g}", Engine(17, 8, 9, g), None) for g in (5, 3, 2)] + [(f"5 of 9, keys of {g}", Engine(9, 4, 5, g), None) for g in (3, 2)]
SPARE = [(f"8 corrupt of 25, packed, {'keys of %d' % g if g else 'all seeds'}, {'nine in turns among 17' if among else 'nine sign'}", Engine(25, 8, 9, g, 5), among) for among in (None, 17) for g in (None, 5, 3, 2)]
SPARE += [("8 corrupt, 17 prepare, all seeds, nine in turns among 17", Engine(17, 8, 9), 17)]
for size in (32, 128):
    for top in ("binary", "ring"):
        print(f"\n2. {top} top, batches of {size}: one stage | three stages | six stages and five parts of the nonce")
        for name, e, among in (x for x in SEEDS + KEYS + SPARE if top == "binary" or x[1].g is None):
            print("  ", name, "|", " | ".join(show(best(e, top, s, parts=p, size=size, among=among)) for s, p in ((1, 1), (3, 1), (6, 5))), flush=True)
for name, e, _ in (SEEDS[0], SEEDS[4], SEEDS[6]):
    x = best(e, "binary", 3)
    print("   %s, three stages: %.1f attempts, %.2f cores, %.2f nonces, %.0f kB after the message; b, b', r, r2 and outputs" % (name, *x[4:8]), x[8])
print("3. The hash left alone, binary top, three stages, batches of 32:", [(name, round(plain(e))) for name, e, _ in SEEDS + KEYS[:4]])
print("4. A margin of 173 at 13 of 25, all seeds, three stages:", show(best(SEEDS[6][1], "binary", 3, beta=173)))
print("5. First signature of a new set, binary top, best of batches of 4, 6 and 8:", [(name, round(min(best(e, "binary", 3, first=K)[0] for K in (4, 6, 8)))) for name, e, _ in SEEDS + KEYS + SPARE[:4]])

print("6. Core-SVP price of the masks over the key's instance, classical and quantum")
dev = lambda *ws: sqrt(sum((w * w - 1) / 12 for w in ws))
bits = lambda s, t, model: min(v["bits"] for v in _coresvp.lwe(1280, log2(Q), [(s, 1280), (t, 1536)], model).values())
gap = lambda s, t: tuple(round(bits(s, t, m) - bits(dev(9), dev(9), m), 1) for m in ("classical", "quantum"))
check("the key prices at 181.0 bits, and Nunatak's masks of 342 and 18 values lie within a bit of the printed 76.2 above it", round(bits(dev(9), dev(9), "classical"), 1) == 181.0 and abs(gap(dev(342), dev(18))[0] - 76.2) < 1)
for name, s, t in (("nine values, and nine with a cell of 4,092", dev(9), dev(9, 4092)), ("a cell of 8,184", dev(9), dev(9, 8184)), ("72 values, a cell of 4,092", dev(72), dev(9, 4092))):
    print("  ", name, gap(s, t))
sys.exit(1 if bad else 0)
