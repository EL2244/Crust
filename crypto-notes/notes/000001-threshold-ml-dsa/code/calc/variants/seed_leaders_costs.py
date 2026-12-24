"""Prices of Nunatak with leaders on the engine on seeds (proofs/leaders-joined.md).

Run:  python3 seed_leaders_costs.py

Each entry is kB sent by the busiest party / kB received for a later signature, in batches of 32 attempts, with rounds after the message.
M parties prepare, f are corrupt and f + 1 sign. Leader duty moves between signers and helpers from nonce to nonce.
"""
import contextlib
import io
import sys
from math import ceil, comb, erfc, exp, log2, pi, sqrt
from pathlib import Path

from scipy.stats import poisson

import _cores as CO
import _plain_cores as PL

HERE, Q, G2, BETA, K, bad = Path(__file__).resolve().parent, 8380417, 261888, 196, 32, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


PK = {"__file__": str(HERE / "seed_packed_costs.py"), "__name__": "seed_packed_costs.py"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "seed_packed_costs.py").read_text().split("def floored")[0], PK)
SE = PK["SE"]


def rates(f, W, W2, b, bp):
    """Chances of (T1), (T2) and (T3) of section A1."""
    wide, wide2, cut, cut2 = (f + 1) * (8 * W - 1), (f + 1) * (16 * W2 - 1), f * ceil(Q / 2 ** b) - 1, f * ceil(Q / 2 ** bp) - 1
    low, high = 32 * BETA + max(cut2, wide2 + 1) + max(f, 16), 16 * BETA + max(cut, wide - 8183) + f
    tail = lambda e, s=16550: s * (exp(-e * e / 2 / s / s) / sqrt(2 * pi) - e / s * erfc(e / s / sqrt(2)) / 2)
    hints = 1536 * 16 * (tail(BETA + (max(cut2, wide2 + 1) - wide2) / 16) + tail(BETA + 1)) / (Q - low)
    return (1 - low / Q) ** 1536, poisson.cdf(55, hints), (1 - high / Q) ** 1280


def price(M, f, W, W2, b, bp, new=True, slots=1, stages=1, lasting=False, among=None, size=K, fresh=False):
    T, S = f + 1, among or f + 1
    H = M - S
    pw, ph, pz = rates(f, W, W2, b, bp)
    A, non = 1 / (pw * ph * pz), 1 / pz
    non = A if fresh else non      # fresh: each attempt has a new nonce
    per, word, part = A / size, ceil(log2(8 * W)) * 160, CO.opened(pw, stages)
    gates = (lambda n: CO.column_shows([T] * n)) if new else (lambda n: f * (n - 1) - (f > 1))
    ands, g = A * 192 * gates(bp + 4) + non * 160 * gates(b + 3), non * 480
    lead = non * 160 * 25 + A * (192 * (50 + PL.odd(W2)[0]) + 160 * PL.odd(W)[0])
    tied = (non * 1280 * 23 + A * (1536 * (27 + sum(PL.odd(W2))) + 1280 * (3 + sum(PL.odd(W))))) / per      # leaves of a party that leads all nonces
    tags, flat, best = T * (64 * A + (not new) * 32 * non + (not lasting) * 8096 * per), new and M > 3 * f, None
    link = lambda share: 0 if not share else SE["tree"](ceil(log2(share * tied + 594)))[0] * 32 + 100 if new else 15000
    rows = 8 * (ands * SE["products"]([T] * (bp + 4)) / gates(bp + 4) + f * (non * 160 * 4 + A * 192 * 7)) / per      # the claims of section A1 hold 4 products for a nonce and 7 for an attempt
    fx = SE["batch"](M, f, int(rows), f * tied, flat=flat) if new else CO.Engine(M, f, T).batch(8 * ands / per, f * tied)
    each, got = (fx["sent"] - fx["parts"]["link"] + 64 * T / M, fx["down"] - (M - 1) * (fx["parts"]["link"] - 64 * T / M)) if new else (fx["sent"] - 17000, fx["sent"] - 17000 - (M - 1) * T * 7360 / M / T + M * 264)
    for x in range(41):
        out = min(f, H) * x / 40      # leaders among helpers, in the mean over nonces
        ls, lh = link((f - out) / S), link(out / H if H else 0)
        on = A * (768 + 32 * f + 4416 * part) + non * (3680 + 32 * f) + word * (out + (T - out) / T)
        sign, helps = on * T / S + (32 * T * (1 - T / S) if among else 0) + (f - out) / S * lead + ls * per, (out / H * lead + lh * per if H else 0)
        every, panel, more = ((ands + g) / slots * ceil(1280 / slots) * slots / 1280, tags, 0) if slots > 1 else (0, ands + tags, g)
        pool, floor, cap = (2 * f + 1) * panel + T * more, panel * (M == 2 * f + 1), panel + more
        y = min(cap, (pool - S * floor) / H, max(floor, (pool - S * cap) / H, (pool + S * (sign - helps)) / M)) if H else 0
        up = every + each * per + max(sign + (pool - H * y) / S, helps + y)
        down = ands + g + (f - (f - out) / S) * lead + (got + (S - 1) * ls + H * lh) * per + (A * (768 + 96 + 4416 * part) + non * 3712 + (not lasting) * 8096 * per) * T / S
        seeds, miss = comb(M - 1, f), ((M - 1) * comb(M - 2, f) / comb(M - 1, f) + 1) / M      # a leader reads all its seeds for its own values
        own = non * 1280 * 3 + A * (1536 * (4 + PL.odd(W2)[1]) + 1280 * PL.odd(W)[1])      # random bits known to a leader
        bits = lambda share: 8 * (ands + tags + (not lasting) * T * 8864 * per) + share * (f * (8 * lead + own) + 8 * (S * ls + H * lh) * per) + non * 1280 * 24
        secs = (fx["secs"] + (fx["stream"] - fx["masks"]) / CO.AES) * per + bits(miss) * seeds / CO.AES if new else 0
        row = (up / 1e3, down / 1e3, A * (1 + stages * part) + non + 1 + bool(among), A, secs, (W, W2, b, bp), round(out, 1), bits(1) / per + (fx["stream"] - fx["masks"]) / seeds if new else 0)
        best = min(best or row, row)
    return best


PAIRS = [(W, W2) for W2 in (18, 27, 36) for W in (126, 144, 180, 216, 288) if PL.gap(W, W2) >= 65.6]
best = lambda M, f, **kw: min(price(M, f, W, W2, b, bp, **kw) for W, W2 in PAIRS for b in range(16, 22) for bp in range(13, 18))
show = lambda x: "%.0f/%.0f, %.0f rounds" % x[:3]
print("1. Controls: the widths, digits, adders and batch of Part A of proofs/nunatak-wider.md, against the rows of nunatak_leaders_costs.out")
from _leaders_rows import SPARE, TABLE
ROWS = {(5, 2): (288, 18, 19, 15), (7, 3): (216, 27, 19, 14), (9, 4): (180, 27, 19, 14), (13, 6): (144, 36, 20, 14), (17, 8): (126, 36, 17, 14)}
old = {k: price(*k, *v, new=False) for k, v in ROWS.items()}
print("   attempts %s, from the rates that both counts read" % [round(float(x[3]), 1) for x in old.values()])
for name, here, most in (("kB sent", 0, 1), ("kB received, less own entries,", 1, 3)):
    check("%s %s meet %s within %d%%" % (name, [round(x[here]) for x in old.values()], [round(x[here + 1]) for x in TABLE.values()], most), all(abs(x[here] / TABLE[f][here + 1] - 1) < most / 100 for (_, f), x in old.items()))
spare = [min(price(M, f, W, W2, b, bp, new=False)[0] for W, W2 in PAIRS for b in range(16, 22) for bp in range(13, 18)) for M, f in ((5, 1), (8, 2), (11, 3), (14, 4))]
check("with spare parties %s meet %s within 4%%" % ([round(x) for x in spare], [round(x) for x in SPARE.values()]), all(abs(x / p - 1) < 0.04 for x, p in zip(spare, SPARE.values())))
check("control: three places fewer miss the row at 3 of 5", abs(price(5, 2, 288, 18, 19, 12, new=False)[0] / TABLE[2][1] - 1) > 0.1)
print("2. On the engine, f + 1 of 2f + 1: keys for each batch | lasting tag keys | and three stages; attempts, core-seconds, widths and digits, leaders among helpers")
for f in (1, 2, 3, 4, 6, 8):
    x = [best(2 * f + 1, f, **kw) for kw in ({}, dict(lasting=True), dict(lasting=True, stages=3))]
    print(f"   {f + 1} of {2 * f + 1} |", " | ".join(map(show, x)), "; %.1f, %.2g," % x[1][3:5], *x[1][5:7], flush=True)
print("3. Spare parties, lasting tag keys: panels | slots | slots and three stages; attempts, core-seconds, widths and digits, leaders among helpers; keys for covers at a party")
for M, f, among in ((4, 1, None), (5, 1, None), (7, 2, None), (8, 2, None), (10, 3, None), (10, 3, 7), (11, 3, None), (13, 4, None), (14, 4, None), (25, 8, None), (25, 8, 17)):
    k = min(M - 2 * f, f + 1)
    x = [best(M, f, lasting=True, among=among, **kw) for kw in ({}, dict(slots=k), dict(slots=k, stages=3))]
    fam = PK["FAM"].get((M, f, k)) or PK["family"](M, f, k)
    print(f"   {f + 1} of {M}," if not among else f"   {f + 1} in turns among {among} of {M},", k, "slots |", " | ".join(map(show, x)), "; %.1f, %.2g," % x[1][3:5], *x[1][5:7], ";", fam[3], flush=True)
print("4. Rivals on the same engine, three stages: cores with the hash left alone | with the hash programmed")
PC = {"__file__": str(HERE / "seed_plain_costs.py"), "__name__": "seed_plain_costs.py"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "seed_plain_costs.py").read_text().split('print("1. f + 1')[0], PC)
gc = PK["part"]("nunatak_cores_costs.py", "show = lambda")
for M, f, k in ((5, 2, 1), (7, 3, 1), (9, 4, 1), (13, 6, 1), (17, 8, 1), (7, 2, 3), (10, 3, 4), (13, 4, 5), (25, 8, 9)):
    e = lambda: PC["PK"]["Slots"](M, f, f + 1, k) if k > 1 else PC["SE"]["variant"](PC["SE"]["Cores"], M, f, f + 1)
    print(f"   {f + 1} of {M},", k, "slots |", *["%.0f/%.0f, %.0f rounds |" % (x[0], x[1], x[3]) for x in (PL.best(e(), 3, 65.6), gc["best"](e(), "binary", 3))], flush=True)
first = lambda M, f, n: min(price(M, f, W, W2, b, bp, lasting=True, size=n) for W, W2 in PAIRS for b in range(16, 22) for bp in range(13, 18))
print("5. Batches of 8 attempts, lasting tag keys, kB a signature:", [(f + 1, 2 * f + 1, round(first(2 * f + 1, f, 8)[0])) for f in (2, 3, 4)],
      "; lasting tag keys at key generation, kB sent and kept:", [(M, f, round(8.096 * (2 * f + 1)), round(M * (2 * 8.096 + 0.768) + 8.864)) for M, f in ((3, 1), (5, 2), (9, 4), (13, 6), (17, 8), (25, 8))])
print("6. The term for AES, with all bits at a seed read as one stream, for a batch of 32 new nonces, at most 2 to the:", [(M, f, ceil(log2(2 * (best(M, f, fresh=True)[7] / 128) ** 2) - 129)) for M, f in ((5, 2), (9, 4), (17, 8), (13, 4))])
maj, ok = lambda x, y, z: x * y ^ x * z ^ y * z, True
for low, high, dither in ((x, y, z) for x in range(16) for y in range(16) for z in range(16)):      # bits 0 to 3 and 10 to 13 of F', and u'
    bit = lambda v: [v >> k & 1 for k in range(4)]
    for arc in range(16):
        a, e, h, u = bit(arc), bit(low), bit(high), bit(dither)
        d = [a[k] ^ e[k] ^ u[k] ^ h[k] for k in range(4)]
        holds = any(d[0] == 0 and d[1] == maj(u[0], e[0], h[0]) ^ e[0] and s == maj(a[1], e[1], 1 - u[1]) and d[2] == 1 ^ d[1] * (1 - u[0]) ^ s ^ (1 - h[1]) * (a[1] ^ e[1] ^ 1 ^ u[1])
                    and d[3] == 1 ^ d[2] * s ^ maj(a[2], e[2], 1 - u[2]) ^ (1 - h[2]) * (a[2] ^ e[2] ^ 1 ^ u[2]) for s in (0, 1))
        ok &= holds == (arc == (dither - low + high) % 16)
check("7. the four claims on the arc hold for the true arc and for no other, in all 65,536 cases", ok)
sys.exit(1 if bad else 0)
