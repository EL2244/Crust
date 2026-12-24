"""Costs of the exact signer on slots (proofs/exact-on-slots.md): bytes, rounds, work and storage per signature.

Run:  python3 exact_slots_costs.py              (one to two minutes)
      python3 exact_slots_costs.py --controls   prices bundles on one slot too many; the checks against a build must then fail
Gates come from _exact_gates.py, and rates and the fixed part of a batch from exact_seeds_costs.py. Here bundles are filled round by round,
lines come in whole groups with a margin for drops (for each set of leaders, if there are leaders), and kept parts follow a simulated pool.
Work is an estimate, with half a unit for each further sharing.
"""
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import ceil, comb, exp, isqrt, lgamma, log, log2, sqrt
from pathlib import Path

import numpy as np

import _cores as CO
import _exact_gates as EG

HERE, WRONG, bad = Path(__file__).resolve().parent, "--controls" in sys.argv, []
sys.argv = sys.argv[:1]      # the planted fault is that of this file only
OLD = {"__file__": str(HERE / "exact_seeds_costs.py"), "__name__": "old"}
exec((HERE / "exact_seeds_costs.py").read_text().split('if __name__ == "__main__":')[0], OLD)
SE, wave, low, blocks, values, EB, EP, EQ, TP = (OLD[k] for k in ("SE", "wave", "low", "blocks", "values", "EB", "EP", "EQ", "TP"))
OLD["BAND"][3] = OLD["band"](4)
CODE = {(4, 1): (3, 1), (7, 2): (5, 2), (10, 3): (7, 3), (13, 4): (9, 4), (21, 8): (21, 8), (25, 8): (25, 8)}
PARTS = {"w": (1536, 26, 24, 64), "K": (768, 17, 24, 32), "F": (512, 15, 16, 32)}      # places, test slots, values of h, values of iota
KMAC, FORM, SHORT = 0.45e9 * 8, 0.5, (20, 20, 161 / 8)      # bits a second; work for a further sharing; bytes of a short verdict in each ring


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)


def covers(M, f, k):
    """The most keys for covers at a party, by the counting rule."""
    n = (M - f - 1) // (k - 1); groups = [[j for j in range(f + n * (k - 1) + 1) if j % n == g] for g in range(n)]
    keys = {frozenset(a) | {x} for g in groups for a in combinations(g, k) for x in range(M) if x not in a}
    return max(sum(j in b for b in keys) for j in range(M))


class Rounds(EG.Circuit):
    """Counts places by round, apart for the parts that are named."""
    def __init__(s): super().__init__(1); s.by = Counter()
    def place(s, pairs, lin=(), kind="kept"):
        n = sum(s.count[s.part, x] for x in ("kept", "open1", "open2")); w = super().place(pairs, lin, kind)
        if sum(s.count[s.part, x] for x in ("kept", "open1", "open2")) > n: s.by[s.part, w[1], kind] += 1
        return w
    def take(s, keep=lambda p: True):
        out = Counter()
        for (p, r, k), v in s.by.items():
            if keep(p): out[r, k] += v
        return out
    def products(s, keep): return sum(v for (p, k), v in s.count.items() if k == "products" and keep(p))


@lru_cache(None)
def shapes(code):
    """For one group of lines of each kind: places by round and products. Flags, trim and tables are for one place or test slot."""
    m, pc, out, pad = EG.CODES[code], EG.place_counts(*code), {}, lambda T, n: T + [EG.ZERO] * (n - len(T))
    n, first = m["k"], pc["nonce"]["first"]; c = Rounds()
    for x in EG.lines(c, m, EG.fresh(m, 23), 2**23 - 1, raw=first): c.part = ""; EG.nonce_first(c, x) if first else EG.nonce(c, pad(x[0], 24)); c.part = ""
    out["nonce"] = c.take(lambda p: p != "nonce flag"), c.products(lambda p: p != "nonce flag")
    c = Rounds(); c.equal([(0, 0)] * 11); out["flag"] = c.take(), 9
    c, cols = Rounds(), len(EG.columns(m)); late = n if not m.get("set") else cols
    for T, _, _ in EG.lines(c, m, [[(0, 1 if i < late else -99)] * 23 for i in range(cols)], 2**23 - 1): c.part = ""; EG.rounding(c, pad(T, 24), code == (3, 1)); c.part = ""
    out["rounding"] = c.take(), c.products(lambda p: True)
    c = Rounds()
    for T, _, _ in EG.lines(c, m, EG.fresh(m, 10), 1023): c.part = ""; EG.digit(c, pad(T, 10), 6); c.part = ""
    out["digit"] = c.take(), c.products(lambda p: True)
    for kind in "wy":
        c, pay = Rounds(), [(0, 0)] * 9
        root, _ = EG.trim(c, (0, 0), pay, (0, 0), (0, 0) if kind == "w" else EG.ZERO, (0, 0)); c.part = ""
        for T, _, _ in EG.lines(c, m, EG.fresh(m, 10, -99), 1023, [[(pay + [(0, 0)], 1023)] + [([(0, 0)], 1)] * (kind == "w")] * n): c.part = ""; EG.tables(c, EG.fold(c, T, 10, 11), root); c.part = ""
        out["mask", kind] = c.take(lambda p: p == ""), c.products(lambda p: p == "")
        t = c.take(lambda p: p == "slot tables"); out["table", kind] = Counter({k: v / n for k, v in t.items()}) + c.take(lambda p: p == "slot trim"), c.products(lambda p: p == "slot tables") / n + c.products(lambda p: p == "slot trim")
    return out


@lru_cache(None)
def sorting(part):
    n, J = PARTS[part][:2]; s, c = EG.sort_counts(n, J, 77), Rounds(); width = 11 if part == "w" else 10
    EG.sort(c, [(0, 0)] * n, [[(0, 0)] * width] * n, J, s["g"], list(s["fan"]), s["caps"], s["late"])
    return c.take(), s["rows"], s["products"], s["last"]


@lru_cache(None)
def short(n, p, need):
    """The chance that fewer than 'need' of n lines are kept."""
    if need > n: return 1.0
    return min(1.0, sum(exp(lgamma(n + 1) - lgamma(i + 1) - lgamma(n - i + 1) + i * log(p) + (n - i) * log(1 - p)) for i in range(max(0, need - 400), need)))


@lru_cache(None)
def pool(k, a, classes, turns=20000):
    """The rule for full bundles: shares of batches with m sets of new kept parts, new parts for an attempt, and the mean stock after a batch is named."""
    rng, free, sets, stock, per = np.random.default_rng(7), np.zeros(classes, int), Counter(), 0, k * a // classes
    for t in range(turns):
        lack = np.maximum(per - free, 0); m = -(-int(lack.sum()) // k); free = np.maximum(free - per, 0)
        for _ in range(m * k - int(lack.sum())): free[np.argmin(free)] += 1
        if t: sets[m] += 1; stock += free.sum()
        free = free + rng.binomial(per, 1 - low, classes)
    return {m: v / (turns - 1) for m, v in sets.items()}, sum(m * v for m, v in sets.items()) / (turns - 1) / a, stock / (turns - 1)


def tied(cap, k=9, a=4, turns=100000):
    """If the bits of a kept part lie in the slot of its residues: sets of new parts a batch and the mean stock, when a slot makes parts ahead up to a stock of cap."""
    rng, free, sets, stock = np.random.default_rng(3), np.zeros(k, int), 0, 0
    for _ in range(turns):
        lack = a - free; m = max(0, int(lack.max())); free = free + np.minimum(m, np.maximum(lack + cap, 0)) - a
        sets += m; stock += free.sum(); free = free + rng.binomial(a, 1 - low, k)
    return sets / turns, stock / turns


def met(k):
    """Pairs of a slot and a polynomial of the key modulo q under lever (b), by row A6: slot 1, and the slots whose ranges of places meet it, over x and over both parts of y."""
    held = lambda n: {(0, j) for j in range(n // 256)} | {(i, at // 256) for i in range(k) for at in range(n * i // k, n * (i + 1) // k)}
    return len(held(1536)) + len(held(1280))


class Row:
    def __init__(s, M, f, k, T=None, K=32, packed=False, brief=False, spread=False, one=False):
        s.one = one                                                    # one set of leaders serves a whole batch
        s.M, s.f, s.k, s.T, s.a, s.packed, s.brief, s.spread = M, f, k, T or M, ceil(K / k), packed, brief, spread
        s.code = CODE[M, f]; s.m = EG.CODES[s.code]; s.n, s.enter, s.lead = s.m["k"], EG.entered(s.m), bool(s.m.get("set"))
        s.w, s.keys, s.known, s.cov, s.all = 4 if M + k <= 16 else 8, comb(M - 1, f), comb(M - 2, f), covers(M, f, k), (T or M) == M
        s.mean = ((M - 1) * s.known + s.keys) / M                      # seeds under a value that one party knows, in the mean: its owner reads all that it holds
        s.src = s.keys if s.lead else s.enter * s.mean                 # pieces of sources for a line: the families of leaders are disjoint, so each seed gives one
        s.wide = k + WRONG; s.size = SHORT if brief else (EB, EP, EQ); s.forms = lambda n: 1 + FORM * (n - 1)

    def fixed(s, products, leaves, prod_p, rows_q=True):
        """Name, Join, link and check of a batch. Products are those of the fullest slot."""
        M, f, k, flat = s.M, s.f, s.k, s.M > 3 * s.f
        x = SE["batch"](M, f, int(products), (leaves * M // f if s.one else leaves) + 620 * M, flat=flat); b = [] if flat else blocks(int(prod_p), x["levels"])
        if s.one: x["secs"] = SE["batch"](M, f, int(products), leaves + 620 * M, flat=flat)["secs"]
        opens = (not flat) * k * (EB + EP)
        fold = 0 if flat else EB * values(x["blocks"][0]) + EP * values(b)
        up = x["parts"]["name"] + x["parts"]["link"] + 128 + fold * (2 * f + 1) / M + opens * (f + 1) / M + sum(s.size) * (M - 1)
        link = x["parts"]["link"] - 2 * EB * (f + 1) / M + 128
        if s.one: up -= link * (1 - f / M); link *= f / M              # f dealers, in turns from batch to batch
        down = 64 * (M - 1) + 32 + (M - 1) * link + 2 * EB + fold + opens + sum(s.size)
        blinds = M * ((EB + 1.6 * (2 * EP + (1 + rows_q) * EQ)) * s.forms(k) + (not flat) * k * (EB + 1.6 * EP))
        masks = link * ((M - 1) * s.known / s.keys + 1) + 2 * EB + fold + opens
        secs = x["secs"] + (k - 1) * products * SE["T256"] * (SE["FLAT"] if flat else SE["FOLD"]) + k * prod_p * TP * (0.2 if flat else 2.5) + 8 * (masks + blinds) * s.keys / CO.AES
        return dict(up=up, down=down, secs=secs, rounds=2 + (1 if flat else x["levels"] + 2), link=8 * link * (M - f), blinds=8 * blinds)

    def batch(s, m, gates, gN=None, gD=None):
        """One batch with a attempts and m new kept parts in each slot. Margins are those of least cost for an attempt."""
        if gN is None:
            need, dneed = 512 * s.a + 768 * m, s.digits(m)
            lo = lambda x, p: ceil(x / p / s.n)
            step = max(1, 8 // s.n)
            ways = [s.led(m, z / 4) for z in range(4, 17)] if s.lead and not s.one else [(g, short(g * s.n, EG.KEEP_Q, need)) for g in range(lo(need, EG.KEEP_Q), lo(need, EG.KEEP_Q) + 16 * step + 1, step)]
            gN = min(ways, key=lambda g: s.batch(m, gates, g, lo(dneed, EG.KEEP_P) + 12)["each"])
            gD = min(range(lo(dneed, EG.KEEP_P), lo(dneed, EG.KEEP_P) + (3 if s.n > 1 else 40)), key=lambda g: s.batch(m, gates, gN, g)["each"])
        sh, pc, a, k, M, f = shapes(s.code), EG.place_counts(*s.code), s.a, s.k, s.M, s.f
        gN, lack = gN                                                  # groups of lines for nonces in a slot, and the attempts that they leave short
        pairs = k if s.all or s.spread else 1                          # slots modulo p that the digits of one slot for bits serve
        top = pc["nonce"]["top"]; t0 = top + pc["rounding"]["open_q"]; fw, fy = t0 + pc["rounding"]["flag"], top + 4
        by, prod, joined = Counter(), 0, 0
        def lay(x, times, at, late=None):
            nonlocal prod
            for (r, kind), v in x[0].items(): by[r + (100 if r < -50 else at), kind] += times * v
            prod += times * x[1]
        gR, gW, gY = ceil(1536 * a / s.n), ceil(26 * a / s.n), ceil((15 * a + 17 * m) / s.n)
        lay(sh["nonce"], gN, 0); lay(sh["flag"], 512 * a + 768 * m, top); lay(sh["rounding"], gR, t0); lay(sh["digit"], gD * pairs, 0)
        for part, times, at in (("w", a, fw), ("K", m, fy), ("F", a, fy)):
            h, rows, all_, last = sorting(part); lay((h, rows), times, at); joined += times * all_
            J, d = PARTS[part][1], EG.DIGITS[PARTS[part][0]]
            by[30, "open"] += times * J * (12 - sum(d)); by[at + last, "open"] += times * J * sum(d); lay(sh["table", "w" if part == "w" else "y"], times * J, at + last)
        lay(sh["mask", "w"], gW, fw + sorting("w")[3]); lay(sh["mask", "y"], gY, fy + sorting("K")[3])
        per = Counter()
        for (r, _), v in by.items(): per[r] += v
        kept, opened = sum(v for (_, x), v in by.items() if x == "kept"), sum(v for (_, x), v in by.items() if x != "kept")
        bits = sum(ceil(v * k / s.wide / (8 * s.w)) * 8 * s.w for v in per.values())
        powers = a * (26 * 92 + 15 * 44) + m * 17 * 60; res = 10 * powers + 23 * 1536 * a * pc["rounding"]["open_q"]      # for one slot; turns of the spread level the slots
        in_q, in_p = 23 * s.enter * s.n * (gN + gR) * k, 10 * s.enter * s.n * (gD * pairs + gW + gY) * k
        fx = s.fixed(prod, in_q + in_p + gates * 15360 * f, powers, not s.lead)
        up = (bits + res * k / s.wide + 48 + (in_q + in_p) / M) / 8 + gates * 4416 * (f + 1) / M + fx["up"]
        down = (k * (kept + opened + res) + (in_q + in_p) * (M - 1) / M) / 8 + gates * 4416 + fx["down"]
        more = FORM * (k - 1) * (a * 6144 * s.all + (a * 41 + m * 17) * 100 * s.spread) * s.keys + FORM * k * m * 40 * s.n * s.src
        if s.packed and s.lead: more += FORM * (k - 1) * 40 * gN * k * s.src
        elif s.packed: more += FORM * 40 * s.n * (k - 1) * s.src * (gR + k * a + gN + k * (a + m))      # a group that meets two ranges of the spread has both sharings, and one range lies in its own slot
        drawn = k * s.n * (40 * (gN + gR * (not s.lead)) + 16 * (gD * pairs + gW + gY))      # bits of one piece for each line; with leaders the rounding has no source
        st = k * (kept + 16 * powers) * s.keys + (in_q + in_p) * s.mean + drawn * s.src + gates * 1536 * (40 + 10) * s.keys + more
        secs = st / CO.AES + k * ((prod + joined) / CO.GF + joined * 0.2 * SE["T256"]) + ((bits + res + 6 * powers) * s.cov + 8 * down) / KMAC + fx["secs"]      # a cover reads 16 bits for a value modulo p
        made = k * (a - lack - pairs * short(gD * s.n, EG.KEEP_P, s.digits(m)))
        share = (M - f) / M                                            # bits in the streams of the hidden seed: sources, masks, blinds
        aes = (drawn * (1 if s.lead else s.enter * share) + gates * 1536 * (40 + 10), k * (kept + 16 * powers) + (in_q + in_p) * share + fx["link"], fx["blinds"] / s.forms(k))
        return dict(up=up, down=down, secs=secs, made=made, each=up / made, rounds=fx["rounds"] + max(per), split=fx["rounds"] + max(max(per) - top, EG.place_counts(*s.code)["nonce"]["top"] + 4 + EG.part_counts(*s.code, 768, 17, 77)["rounds"]), fill=bits - (kept + opened) * k / s.wide, gN=gN, gD=gD,
                    aes=sum(x * x for x in aes) / 2**14 / 2**129, fixed=fx["up"], bits=bits / 8)

    def led(s, m, z):
        """With leaders in turns each set fills its own parts: lines in a slot at a margin of z deviations for each set, and the attempts that stay short."""
        sets, p = min(s.M, s.a), EG.KEEP_Q
        need = [512 * (s.a // sets + (i < s.a % sets)) + 768 * (m // sets + (sets - 1 - i < m % sets)) for i in range(sets)]
        have = [ceil(x / p + z * sqrt(x * (1 - p)) / p) for x in need]
        return sum(have), sum(short(n, p, x) for n, x in zip(have, need))

    def digits(s, m): return ceil(2 * (41 * s.a + 17 * m) / (s.k if s.all or s.spread else 1))

    def after(s, n=1, late=False, approve=True):
        """After the message, with n attempts at once. late: the schedule for several attempts."""
        T, f, k = s.T, s.f, s.k
        a, y, e1, e2, e3 = wave(n); share, mean = OLD["BAND"][f]; flat, half, wide = T > 3 * f, (f + 1) / T, s.wide if s.all else 1
        late, approve, (sb, sp, sq) = late or n > 1, approve and s.all, s.size
        fetch = lambda ps, x: sum(ceil(PARTS[p][1] / x) * PARTS[p][2] for p in ps) * 10 / 8
        up = a * (ceil(6144 * n / wide / (8 * s.w)) * s.w / n if approve else 768) + a * 37 + y * 44 + 32 * (T - 1) * approve
        down, drawn, cov = a * 805 + y * 44 + 32 * approve, 0.0, a * 768 / wide * approve
        def send(times, size, sent, mask=True):
            nonlocal up, down, drawn
            up += times * sent; down += times * size; drawn += times * size * mask
        FB = EB / 1.6                   # drawn counts 1.6 bytes of stream for a byte of residues, and an element in bits takes its bytes flat
        def verdict(times, rings):      # rings: (bytes sent, bytes of a blind, slots)
            nonlocal up, down, drawn
            for x, e, ns in rings: up += times * x * (T - 1); down += times * x; drawn += times * e * T * s.forms(ns)
        np_, nb, nq = k if s.all or s.spread else 2, k if approve or s.spread else 2, k if s.packed else min(3, k)
        tw, ty = (y, y if late else e3) if flat else (a, y)
        send(tw, fetch("w", 1), fetch("w", wide)); send(ty, fetch("KF", 1), fetch("KF", wide)); cov += 1.6 * s.all * (tw * fetch("w", wide) + ty * fetch("KF", wide))
        pp = sum(J * h + b for _, J, h, b in PARTS.values())
        if flat:
            if late: verdict(e3, [(sp, EP, np_), (sb, FB, nb), (sq, EQ, nq)])
            else: verdict(y, [(sp, EP, np_), (sb, FB, nb)]); verdict(e3, [(sp, EP, np_), (sb, FB, 2), (sq, EQ, nq)])
            r, labels, work, early = (3, 5, 8 + late), 2 * y + 2 * e3, 0.2, 0.2 * (26 * 24 + 64)      # early: products of check 1 that run beside the last Mark
        else:
            def fold(xp, op, xb, ob):      # products in the fullest slot and places of Open, modulo p and in bits
                lb = len(blocks(xb)); at = max(7 + late + len(blocks(xp)), 8 + lb); bp, bb = blocks(xp, at - 7 - late), blocks(xb, at - 8)
                return values(bp) * EP + values(bb) * EB + op * EP + ob * EB, (2 * bp[0] - 2) * EP, at, op, ob, values(bb) + ob
            cut = sum(ceil(J / k) * h + b for _, J, h, b in PARTS.values())
            ways = [fold(cut, k, 3 * sum(ceil(J / k) for _, J, _, _ in PARTS.values()), k)] if s.spread else [fold(cut, k, 174, 1), fold(cut, k, 123, 2)] if s.all else [fold(pp, 1, 174, 1), fold(960, 2, 123, 2)]
            size, first, at, op, ob, xb = max(ways)
            send(e3, size, size); send((y - e3) * (not late), first, first); drawn += e3 * (T * (op * EP + ob * FB) - xb * (EB - FB))
            verdict(e3, [(sp, EP, np_), (sb, FB, nb), (sq, EQ, nq)]); r, labels, work, early = (4, 7, at + 4), a + 2 * e3, 2.5, 1.5 * pp * (1 - 1 / (first / EP / 2 + 1))      # the first level, before its coin
        lo, z = (ceil(1536 / wide) * 23 / 8, (ceil(768 / wide) + ceil(512 / wide)) * 23 / 8) if s.packed else (4416 * half, 3680 * half)
        send(e3, 4416, lo, False); send(e3 * share, mean * 23 / 8, mean * 23 / 8 * half, False); verdict(e3 * share, [(sq, EQ, nq if s.packed else 1)]); up += z
        secs = 8 * 1.6 * drawn * s.keys / CO.AES + (labels + share) * s.keys * SE["LABEL"] + e3 * (pp * TP * work + 1536 * 121e-9) + (not late) * (y - e3) * early * TP + 8 * ((cov + s.packed * (lo + z)) * s.cov + down) / KMAC
        return dict(up=up, down=down, secs=secs, rounds=e1 * r[0] + e2 * r[1] + e3 * (r[2] + 2 * share) - (e3 - 1) + approve, a=a, gates=e3)

    def later(s, n=1, late=False, approve=True):
        p, (sets, new, stock) = s.after(n, late, approve), pool(s.k, s.a, 1 if s.lead else s.k)
        bs = [(v, s.batch(m, s.k * s.a * p["gates"] / p["a"])) for m, v in sets.items()]
        mean = lambda x: sum(v * b[x] for v, b in bs); signs = mean("made") / p["a"]
        return dict(up=(mean("up") / signs + p["up"]) / 1e3, down=(mean("down") / signs + p["down"]) / 1e3, post=p["up"] / 1e3, rounds=p["rounds"], secs=mean("secs") / signs + p["secs"], late=p["secs"],
                    ahead=bs[-1][1]["rounds"], split=bs[-1][1]["split"], aes=log2(mean("aes") / signs) + 64, lost=1 - mean("made") / (s.k * s.a), fill=mean("fill") / signs / 8e3, new=new, stock=stock, fixed=mean("fixed") / signs / 1e3)

    def first(s, K, gates=2):
        r = Row(s.M, s.f, s.k, s.T, K, s.packed, s.brief, s.spread, s.one); b = r.batch(r.a, gates)
        return (b["up"] + r.after()["up"]) / 1e3, 1 - (1 - 1 / wave(1)[0]) ** b["made"], r.a * r.k

    def filling(s, gates=None):
        """The batch that fills the pool, with the gates of the build and no signature."""
        return s.first(s.a * s.k, gates or OLD["pool_gates"](s.a * s.k))[0] - s.after()["up"] / 1e3

    def keygen(s):
        """Packed, with lines spread over the slots, and each coefficient kept once more modulo q and modulo p."""
        c = ceil(2816 / s.k); n = 5 * s.n * ceil(ceil((c + c // 16 + 3 * isqrt(c) // 2 + 8) / 5) / s.n); t = {x: v * EG.KEEP_P * n for x, v in EG.key_counts(*s.code).items()}
        bits, res, ins = t["kept"] + 4 * n + 6 * c, 23 * (t["prod_q"] + t["open_q"]) + 33 * c, s.k * (t["in_q"] + t["in_p"])
        fx = s.fixed(t["products"], ins, 1)
        up = (bits + res) * s.k / s.wide / 8 + 70 * s.w / 2 + ins / s.M / 8 + (4416 + 32) * (s.f + 1) / s.M + fx["up"] + (s.M <= 3 * s.f) * 60 * EQ
        st = s.k * (t["kept"] + 80 * t["prod_q"] / 2 + c * (40 * s.forms(1 + met(s.k) / 11 if s.packed else 2) + 16 * s.forms(s.k))) * s.keys + s.k * ((t["in_q"] + t["in_p"]) * s.mean + (t["in_q"] * 40 / 23 + t["in_p"] * 1.6) / s.enter * s.src)
        down = (s.k * (bits + res) + ins * (s.M - 1) / s.M) / 8 + 4416 + 32 + fx["down"]
        return up / 1e3, st / CO.AES + ((bits + res + 6 * c) * s.cov + 8 * down) / KMAC + fx["secs"]

    def memory(s):
        """kB for a ready attempt with its kept part, and for the key."""
        x = 1280 * 23 + 6144 * s.w + sum(J * (h + b + 1) * 10 for _, J, h, b in PARTS.values()) + 58 * 67 * s.w + s.lead * (s.f + 1) * 768 * 23
        x += s.packed * ((s.k - 1) * 1280 * 23 if s.lead else (768 + 1536) * 23)
        return x / 8e3, (256 * 23 * (met(s.k) if s.packed else 11) + 2816 * 10 * s.k) / 8e3


def aes_plain(M, f, K=32):
    """The same count of streams for the rows with no slots."""
    a, y, _, _, e3 = wave(1); t, s, share = OLD["load"]((M, f), OLD["MAIN"], True, a, y), K / a, (M - f) / M
    x = SE["batch"](M, f, int(t["products"] * s), (t["in_q"] + t["in_p"] + e3 * 15360 * f) * s + 620 * M)
    drawn = 40 * t["lines"] + 1.6 * t["in_p"] / f if EG.CODES[M, f].get("set") else (t["in_q"] * 40 / 23 + t["in_p"] * 1.6) * share
    v = ((drawn + e3 * 1536 * (40 + 10)) * s, (t["kept"] + 16 * t["prod_p"] + (t["in_q"] + t["in_p"]) * share) * s + 8 * x["parts"]["link"] * (M - f))
    return log2(sum(z * z for z in v) / 2**14 / 2**129 / s) + 64


if __name__ == "__main__":
    ALL = ((4, 1, 2), (7, 2, 3), (10, 3, 4), (13, 4, 5), (21, 8, 5), (25, 8, 9))
    print("Controls")
    old = [round(OLD["row"](M, f, slots=k, approve=True)["up"]) for M, f, k in ((4, 1, 2), (7, 2, 3), (13, 4, 5), (25, 8, 9))] + [round(OLD["row"](25, 8, 17, 9)["up"])]
    check("the count of exact_seeds_costs.py returns its rows: %s (printed 77, 73, 62, 46 and 54)" % old, old == [77, 73, 62, 46, 54])
    check("keys for covers at a party: %s (printed 3, 11, 102 and 6,380)" % [covers(*r) for r in ALL], [covers(*r) for r in ALL if r[2] != 4 and r[0] != 21] == [3, 11, 102, 6380])
    for code in sorted(set(CODE.values())):
        pc, sh, n = EG.place_counts(*code), shapes(code), EG.CODES[code]["k"]
        assert abs(sum(sh["rounding"][0].values()) / n - pc["rounding"]["kept"]) < 1e-9 and abs(sum(v for (_, k), v in sh["nonce"][0].items() if k == "kept") / n / EG.KEEP_Q + 9 - pc["nonce"]["kept"]) < 1e-9
        assert all(abs(sum(sh["mask", x][0].values()) / n + sum(sh["table", x][0].values()) - pc["mask", x]["kept"]) < 1e-9 for x in "wy")
    check("places by round sum to the counts of the gates, and rounds of a batch are those printed (121, 124, 144, 145)", [Row(*r).later()["ahead"] for r in ALL if r[2] != 4 and r[0] != 21] == [121, 124, 144, 145])
    got = [Row(*r).after() for r in ALL[:2]]
    check("after the message among 4 and 7: %.1f kB in %.1f rounds and %.1f in %.1f (stored runs, at 4.9 and 5.4 attempts: 7.93 in 21.8 and 7.28 in 23.3), within 5%%" % tuple(x for g in got for x in (g["up"] / 1e3, g["rounds"])),
          all(abs(g["up"] / u - 1) < 0.05 and abs(g["rounds"] / r - 1) < 0.05 for g, u, r in zip(got, (7933, 7277), (21.8, 23.3))))
    got = [Row(*r).later() for r in ALL[:4]]
    check("whole signatures among 4, 7, 10 and 13: %s kB sent, %s received (stored runs at 5.14 attempts: 78.3, 72.5, 73.8, 61.1 and 163, 244, 336, 328), within 5%%" % ([round(float(g["up"]), 2) for g in got], [round(g["down"]) for g in got]),
          all(abs(g["up"] / u - 1) < 0.05 and abs(g["down"] / d - 1) < 0.05 for g, u, d in zip(got, (78.3, 72.5, 73.8, 61.1), (163, 244, 336, 328))))
    got, two, runs = *[[Row(*r).filling(g) for r in ALL[:4]] for g in (None, 2)], (530, 524, 496, 453)
    check("the batch that fills the pool among 4, 7, 10 and 13 takes %s kB, within 2.5%% of the stored runs (530, 524, 496 and 453), and with two gates %s, which are not" % ([round(x) for x in got], [round(x) for x in two]),
          all(abs(x / y - 1) < 0.025 for x, y in zip(got, runs)) and not any(abs(x / y - 1) < 0.025 for x, y in zip(two, runs)))
    got = [Row(*r).keygen()[0] for r in ALL[:4]]
    check("key generation among 4, 7, 10 and 13: %s kB (runs apart from the set-up, in prototypes/yedoma-sets/runs.txt: 46.4, 37.5, 33.4 and 30.1), within 5%%" % [round(x, 1) for x in got], all(abs(g / x - 1) < 0.05 for g, x in zip(got, (46.4, 37.5, 33.4, 30.1))))
    check("the count of streams returns the terms for AES with no slots: 2^%.1f and 2^%.1f (printed -36 and -33)" % (aes_plain(3, 1), aes_plain(25, 12)), [round(aes_plain(3, 1)), round(aes_plain(25, 12))] == [-36, -33])
    if WRONG: sys.exit(1 if bad else 0)

    line = lambda r: "%.1f; %.0f | %.1f | %.1f | %.2g" % (r["up"], r["down"], r["post"], r["rounds"], r["secs"])
    print("\nAll online, with a round of approval: kB sent; received | after the message | rounds | core-seconds")
    for r in ALL:
        x, flat = Row(*r).later(), r[0] > 3 * r[1]
        print(r, line(x), "| batch %d, %d rounds | fill %.2f kB, fixed part %.1f kB, attempts lost %.1f%%, new kept parts %.3f, stock %.1f | AES 2^%.1f" % (x["ahead"], x["split"], x["fill"], x["fixed"], 100 * x["lost"], x["new"], x["stock"], x["aes"]))
        print("    no approval", line(Row(*r).later(approve=False)), "|| batches of 128", line(Row(*r, K=128).later()), "AES 2^%.1f" % Row(*r, K=128).later()["aes"])
        if flat: print("    check 1 after the last Mark", line(Row(*r).later(late=True)))
        else: print("    test slots spread in bits too", line(Row(*r, spread=True).later()))
        print("    Low and Release packed", line(Row(*r, packed=True).later()), "|| short verdicts", line(Row(*r, brief=True).later()))
        o = dict(packed=True, brief=True, spread=not flat)
        print("    all levers", line(Row(*r, **o).later(late=flat)), "|| and batches of 128", line(Row(*r, K=128, **o).later(late=flat)), "|| all but the schedule", line(Row(*r, **o).later()))
        print("    all but short verdicts", line(Row(*r, packed=True, spread=not flat).later(late=flat)), "|| and batches of 128", line(Row(*r, K=128, packed=True, spread=not flat).later(late=flat)))
        if Row(*r).lead: print("    one set of leaders for a batch", line(Row(*r, one=True).later()), "|| with all levers", line(Row(*r, one=True, **o).later(late=flat)))
        print("    four at once", line(Row(*r).later(4)), "|| eight", line(Row(*r).later(8)), "|| with the levers", line(Row(*r, **o).later(4)), "||", line(Row(*r, **o).later(8)))
        e = Row(*r)
        print("    first signature %.0f kB, chance %.2f, %d attempts | first batch of 32 %.0f | key generation apart from the set-up %.0f kB, %.2g s | memory: one ready attempt %.0f, shares of the key %.0f; packed %.0f, %.0f | seeds %d, keys for covers %d" % (
            *e.first(8), e.filling(), *e.keygen(), *e.memory(), *Row(*r, packed=True).memory(), e.keys, e.cov))
        print("    points of %d bits | set-up of seeds %.2f kB | keeping each coefficient once more %.1f kB | core-seconds after the message %.2g, or %.2g with check 1 after the last Mark" % (
            e.w, comb(r[0], r[1]) * (r[0] - r[1] - 2) * 0.032 / r[0] + 0.064 + 0.032 * (r[0] - 1), 33 * ceil(2816 / r[2]) / 8e3, x["late"], e.later(late=True)["late"]), flush=True)
    print("\nAll prepare and any 2f + 1 sign")
    for r in ALL:
        o = dict(T=2 * r[1] + 1); assert 2 * o["T"] - r[0] > r[1]
        x = Row(*r, **o).later()
        print(r, line(x), "| batch %d | lost %.1f%% | AES 2^%.1f | first %.0f | after the message %.2g s" % (x["ahead"], 100 * x["lost"], x["aes"], Row(*r, **o).first(8)[0], x["late"]), "|| spread", line(Row(*r, spread=True, **o).later()), "|| short", line(Row(*r, brief=True, **o).later()),
              "|| both", line(Row(*r, spread=True, brief=True, **o).later()), "|| batches of 128", line(Row(*r, K=128, **o).later()))
        print("    four at once", line(Row(*r, **o).later(4)), "|| eight", line(Row(*r, **o).later(8)), flush=True)
    print("\nShort verdicts: a test passes with 2^%.1f, and 75 tests for each of 2^66.4 attempts give 2^%.1f" % (-16 * log2(1021), 66.4 + log2(75) - 16 * log2(1021)))
    e = Row(25, 8, 9); sets = pool(9, 4, 9)
    print("among 25: shares of batches with 0, 1, 2, ... sets of new kept parts", {m: round(v, 3) for m, v in sorted(sets[0].items())}, "; groups of lines for nonces and digits at one set:", [e.batch(1, 7)[x] for x in ("gN", "gD")])
    b = [e.batch(m, 7)["bits"] for m in (1, 2)]      # further sets are fill in bits: inputs and spread powers follow the parts that are made
    print("if the bits of a kept part had to lie in the slot of its residues:", "; ".join("+%.1f kB a signature with %.0f parts in stock" % ((m - 4 * low) * (b[1] - b[0]) / 7e3, st) for m, st in map(tied, (0, 1, 4))))
    print("Shift packed would save %.2f kB among 25" % ((wave(1)[0] * (33 - 4) + wave(1)[1] * (40 - 5)) / 1e3))
    sys.exit(1 if bad else 0)
