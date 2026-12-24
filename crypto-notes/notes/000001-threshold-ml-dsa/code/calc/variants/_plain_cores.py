"""Counts for the signer on cores that leaves the hash alone (proofs/nunatak-plain-cores.md), on the units of _cores.py."""
import copy
import importlib
import sys
from functools import lru_cache
from math import ceil, comb, erfc, exp, log2, pi, sqrt
from pathlib import Path

from scipy.stats import poisson

from _cores import E, Q, column_shows, opened

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "margins"))
_coresvp = importlib.import_module("_coresvp")
G1, G2, BETA = 2 ** 19, 261888, 196


@lru_cache(None)
def gap(values, values2, model="quantum"):
    """Core-SVP price of masks that are uniform on these counts of values, over the key's instance."""
    bits = lambda s, t: min(v["bits"] for v in _coresvp.lwe(1280, log2(Q), [(sqrt((s * s - 1) / 12), 1280), (sqrt((t * t - 1) / 12), 1536)], model).values())
    return bits(values, values2) - bits(9, 9)


def hints(edge):
    """At most 55 possible hints, where c t0 has deviation 16,550 and the low part keeps this far from its ends."""
    s = 16550
    return poisson.cdf(55, 1536 * s * (exp(-edge * edge / 2 / s / s) / sqrt(2 * pi) - edge / s * erfc(edge / s / sqrt(2)) / 2) / (G2 - edge))


def odd(w):
    """(bits that a signer inputs, random bits known to it) for a piece that is uniform on w values."""
    a = (w & -w).bit_length() - 1
    return (0 if w >> a == 1 else ceil(log2(w >> a)), a)


JOINT = {1: (0, 0), 2: (1, 0), 3: (1, 1), 4: (2, 0), 6: (2, 1), 8: (3, 0), 9: (2, 2), 12: (3, 1), 16: (4, 0), 18: (3, 2), 32: (5, 0), 36: (4, 2)}      # opened and kept products
PIECES = (9, 18, 27, 36, 45, 54, 63, 72, 90, 108, 126, 144, 162, 180, 216, 252, 288)


def element(e):
    """Bits from a preparer, received, and streamed for an opened product modulo q, and for a kept one."""
    out, narrow = e.M - e.f, 23 * (2 * e.f + 1) / e.M
    if e.g is None:
        one = min(narrow, 23 / e.k) if e.k > 1 else narrow
        return (one, 23, 2 * 40 * e.keys), (one, 23, 2 * 40 * e.keys)
    fresh = 23 * e.tq / out                                              # a drawn residue at degree f
    both = fresh + 23 * (e.tg + e.k) / (e.k * out)                       # the same values again on one polynomial
    plain, packed = (narrow + fresh, narrow + fresh), (23 / e.k + both, 23 / e.k + both)
    one = min(plain, packed) if e.k > 1 else plain
    return (one[0], 23 + (e.g - 1) * fresh, 40 * e.elt * e.M / out), (one[1], 23 + (e.g - 1) * fresh, 40 * e.elt * e.M / out)


def groups(e, n):
    """(Shows once for a core, Shows and masks for each attempt) to carry a public number through n kept digits."""
    if e.g is None and e.k == 1:
        out = []
        for size in (1, 2, 3):
            parts = [size] * (n // size) + [n % size] * bool(n % size)
            out.append((sum(2 ** s - 1 - s for s in parts), len(parts) - 1, len(parts) - 1))
        return out
    return [(0, n - 1 + (e.d + e.k) / e.win, n)]


def lost_low(cut, grid, masks):
    """Mean points that the window of psi' loses beside 32 beta: the larger of cut and masks at each end, over the public remainder."""
    steps = [(i + 0.5) / 32 - 0.5 for i in range(32)]
    return sum(max(cut / 2 + x * grid, masks / 2) + max(cut / 2 - x * grid, masks / 2) for x in steps) / 32


def rates(T, n, cut, cut2, b2, W, J, W2, J2):
    """Chances of the low part, the hints and the response. n signers hold dithers of the low part."""
    R, R2 = T * (W - 1) + W * (J - 1), T * (W2 - 1) + W2 * (J2 - 1)
    low = 32 * BETA + lost_low(cut2, Q / 2 ** b2, 16 * R2 + 15 * n + 1)
    high = max(16 * BETA + cut, Q - 16 * (G1 - BETA - 1) + 8 * R + 7 * T + 6)
    return (1 - low / Q) ** 1536, hints(low / 32 - R2 / 2), (1 - high / Q) ** 1280


def price(e, b, bp, b2, digit, m, W, J, W2, J2, stages, parts=1, size=32, among=None, first=0, ahead=1, reuse=True):
    T, n, (pre, low, masks) = e.T, e.f + 1, digit
    c, y, a = e.core(bp, m, "binary", pre), e.nonce(b, m), e.attempt(23, 23, "binary", low, masks)
    (i1, r1), (i2, r2), (o1, k1), (o2, k2), (op, kp), s = odd(W), odd(W2), JOINT[J], JOINT[J2], element(e), 1280 / 1536
    cnt = lambda i: (o1 * s + o2) * op[i] + (k1 * s + k2) * kp[i]
    mine = (i1 * s + i2) * e.wit + (r1 * s + r2) * e.witr      # bits of masks enter no gate
    a.update(signer=23 + mine, every=a["every"] + cnt(0), down=a["down"] + cnt(1) + T * (i1 * s + i2) + (T * mine / e.M * (e.g - 2) if e.g else 0),
             stream=a["stream"] + cnt(2) + T * ((i1 + r1) * s + i2 + r2) * (e.known if e.g is None else e.elt / e.k), leaves=T * ((i1 + r1 + 3) * s + i2 + r2 + 4))
    pw, ph, pz = rates(T, n, y["cut"], c["cut"], b2, W, J, W2, J2)
    A, non = 1 / (pw * ph * pz), 1 / pz
    made, cores, nonces = A + ahead, A * opened(pw, stages), non * opened(pz, parts)
    if not reuse:
        cores = nonces = A
    release = 23 if J > 1 else ceil(log2(T * (8 * W)))
    on = 192 * (made * 4 + cores * 23) + 160 * 23 * nonces + (non if parts == 1 else 1) * e.check("binary")[0] + 160 * release
    spent = cores
    if first:
        size, signs = first, 1 - (1 - 1 / A) ** first
        made, cores, nonces = first / signs, first * (1 + (1 / signs - 1) * cores / A), first * (1 + (1 / signs - 1) * nonces / A)
    per = made / size
    fx = e.batch((1536 * (cores * c["rows"] + made * a["rows"]) + 1280 * nonces * y["rows"]) / per, (1536 * (cores * c["leaves"] + made * a["leaves"]) + 1280 * nonces * y["leaves"]) / per)
    rows = size * 1536 * ((o1 + k1) * s + o2 + k2)
    if rows:                                                              # one more fold, over F_(q^11), for squares and cubes
        fold = (30 * ceil(log2(rows / e.k) / 4) + 12) * E * (1 if e.k > 1 else (2 * e.f + 1) / e.M) * (1 + (e.tq / (e.M - e.f) if e.g else 0))
        fx["sent"], fx["down"], fx["stream"] = fx["sent"] + fold, fx["down"] + fold, fx["stream"] + 8 * fold * (e.elt if e.g else e.keys)
    fx["sent"] += size * e.tags_ahead("binary")
    fx["stream"] += size * e.tags_ahead("binary") * 8 * (e.elt if e.g else e.keys)
    if among:      # the approvals take one more round
        a, on, e = dict(a, signer=a["signer"] * T / among), on * T / among + 32 * T, copy.copy(e)
        e.T = among
    up, down, work = e.total([(c, cores, 1536), (a, made, 1536), (y, nonces, 1280)], on, fx, per)
    rounds = (2 if ahead else 1 + A) + spent * stages + non * opened(pz, parts) * parts + (parts > 1) + bool(among)
    return up, down, work, rounds, A, cores, nonces, on / 1e3, (b, bp, b2, pre, m["k"], W, J, W2, J2)


def masks(T, bar):
    """Pairs of masks whose honest parts hold nine values as a factor and lie at the bar or above, and that no other pair beats in all four numbers."""
    high = [(W, J) for W in PIECES for J in (1, 2, 3, 4, 6, 8, 16, 32) if T * (W - 1) + W * (J - 1) < 1500 and (W * J) % 9 == 0]
    low = [(W, J) for W in (1, 2, 3, 6, 9, 18, 27, 36) for J in JOINT if (W * J) % 9 == 0 and W * J <= 72 and T * (W - 1) < 250]
    need = {}
    for v2 in sorted({W * J for W, J in low}):
        need[v2] = next((v for v in sorted({W * J for W, J in high}) if gap(v, v2) >= bar), None)
    out = []
    for W2, J2 in low:
        fit = [(W, J) for W, J in high if need[W2 * J2] and W * J >= need[W2 * J2]]
        for J in {J for _, J in fit}:
            out.append((min(W for W, j in fit if j == J), J, W2, J2))
    return out


def best(e, stages, bar, **kw):
    ms = e.matrices()
    ms = sorted(ms, key=lambda m: e.total([(e.core(16, m), 1, 1536)])[0])[:2] + ms[:1]
    rough = sorted(masks(e.T, bar), key=lambda w: price(e, 19, 17, 15, groups(e, 15)[0], ms[0], *w, stages, **kw)[0])[:6]
    return min(price(e, b, bp, b2, d, m, *w, stages, **kw) for w in rough for m in ms for b in (17, 18, 19, 20) for bp in range(13, 19)
               for b2 in range(bp - 3, bp + 1) for d in groups(e, b2))


def wide(e, nu, b):
    """A uniform residue on leaders whose top nu digits open in the batch."""
    m = e.matrices()[0]
    sh, (deal, every, st, dn) = column_shows([e.f + 1] * b), e._deal(m, b, 1)
    return dict(show=sh + nu * (e.d + 1) / e.win, masks=sh, deal=deal, every=every, signer=0, down=dn, stream=st + e._masks(sh), rows=sh + nu, leaves=23 * m["dealers"],
                dealers=m["dealers"] - (e.g is None), cut=e.f * 2 ** (23 - b) + 2 * (e.f + 1))


def band(e, b, bp, b2, digit, bm, bm2, at_once=1, size=32, secret=False):
    """Wide masks, opened on a band, with 2f + 1 signers. secret: the band is compared on spare cores and not opened."""
    T, n, m, (pre, low, masks) = e.T, e.f + 1, e.matrices()[0], digit
    c, y, a, h, h2 = e.core(bp, m, "binary", pre), e.nonce(b, m), e.attempt(23, 23, "binary", low, masks), wide(e, 5, bm), wide(e, 6, bm2)
    a.update(signer=23 * n / T, leaves=n * (4 + 3 * 1280 / 1536))
    lost = 32 * BETA + lost_low(c["cut"], Q / 2 ** b2, 15 * n + 1)
    mean = 1280 * (Q / 32 + h["cut"] + 16 * BETA + y["cut"]) / Q + 1536 * (2 * (Q / 64 + h2["cut"]) + lost) / Q
    cap = ceil(mean + 3.5 * sqrt(mean))
    p = (1 - lost / Q) ** 1536 * hints(lost / 32) * (1 - (16 * BETA + y["cut"]) / Q) ** 1280 * poisson.cdf(cap, mean)
    waves = 1 / (1 - (1 - p) ** at_once)
    A, macs = waves * at_once, 32 * (T - 1)
    on = A * (768 + 23 * 2816 / 8 * n / T + 23 * mean / 8) + waves * (3 * macs + 2 * E) + 3680 * n / T
    items, rounds = [(c, A, 1536), (a, A, 1536), (y, A, 1280), (h, A, 1280), (h2, A, 1536)], 5 * waves + 1
    if secret:      # for each place of the band: a spare core on 19 digits, one opening, two comparisons, and a count of hints; then one check for the wave
        items.append((wide(e, 0, 19), A, cap))
        on += A * cap * (23 * n / T - 23 + 2 * 18 + 8) / 8 + waves * (e.batch(at_once * cap * 44, 1)["sent"] - 9000)
        rounds += waves * (18 + 8 + 12)
    per = A / size
    fx = e.batch(sum(l["rows"] * k * s for l, k, s in items) / per, sum(l["leaves"] * k * s for l, k, s in items) / per)
    return (*e.total(items, on, fx, per), rounds, A, mean, cap, on / 1e3, (b, bp, b2, pre, bm, bm2))


def best_band(e, most=150, **kw):
    """The cheapest row whose cap stays at the largest one for which the bound on views was computed."""
    rows = (band(e, b, bp, b2, d, bm, bm + 1, **kw) for b in (17, 18, 19, 20) for bp in range(14, 19) for b2 in range(bp - 3, bp + 1) for d in groups(e, b2) for bm in (9, 10, 11, 12))
    return min(r for r in rows if r[6] <= most)
