"""Prices of Frazil for large groups (proofs/frazil-large.md), on the units of _large.py.

Run:  python3 tables_large_costs.py              (under a minute)
      python3 tables_large_costs.py --controls   doubles the gates of a place; the first check must then fail

An entry gives kB sent; received by a keeper for a later signature, where any T of the M holders sign.
"""
import contextlib
import io
import sys
from math import ceil, exp, log, log2, sqrt
from pathlib import Path

import _cores as CO
from _large import Large

HERE, TWICE, bad = Path(__file__).resolve().parent, 2 if "--controls" in sys.argv else 1, []
add = lambda *xs: tuple(sum(c * x[i] for c, x in xs) for i in (0, 1))
TK, T17, T64 = 14e-9, 4e-6, 15e-6      # seconds for a product in GF(2^256) and in the check rings over 17 and 64 bits (estimates)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def part(name, mark):
    space, keep = {"__file__": str(HERE / name), "__name__": name}, sys.argv
    sys.argv = keep[:1]
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE / name).read_text().split(mark)[0], space)
    sys.argv = keep
    return space


MT, ML = part("moulin_tables_costs.py", '\nprint("1. Controls")'), part("moulin_large_costs.py", 'if __name__ == "__main__":')
ROW, engines, words = MT["THREE"][0], ML["engines"], ML["words"]


def chances(f, T1, T2, r):
    """The test with no margin for known errors, and the format."""
    _, fit, wide, narrow, B, L = MT["chances"](ROW, f + 1, f, T1, T2, r, 0)
    return exp(-ROW["level"] * B) * (1 - exp(-L / 128)) * 128 / L, fit, wide, narrow


def bundle(e):
    """Values in a bundle, and bits sent and received for one drawn wire of a bundle, with a row for each other slot, which is zero."""
    kz = max(x for x in (1, 2, 4, 8, 16, 32) if x <= e.k)
    return kz, (23 * e.listed(e.M - e.d - 2, e.k - kz) / e.out, 23 * (e.out - kz) / e.M) if e.drawn()[0] else (0, 0)      # masks on seeds cost nothing


def rows(e, T, size=(68, 272), gates=MT["GATES"]["deep"], first=False, chain=0, once=1, profile=None):
    """size: attempts and kits in a batch. chain: positions of a list, and whether all its bodies go at once. once: attempts that start together. profile: panels and digits, if a key fixes them."""
    M, f, k, n, out, wide, (e, pair) = e.M, e.f, e.k, e.l * e.k, [], e, engines(e)
    eK, (lanes, mask) = e.ell / 8, bundle(e)
    left = lambda x, bits: (1 if first else 0.5 if size[0] >= 30 else 0.75) * (e.d > f) * words(x) * x.listed(M - x.d - 2, k - 1) * x.w * bits / 8
    full = lambda places: ceil(places / n) * n
    place = lambda g, fair, top, m: add((TWICE * g - m, e.gate()), (fair, e.drawn()), *((1, e.lift(17, top - i)) for i in range(m)), (1, e.lift(17, top, masks=False)), (e.d > f, e.gate(17)))
    (g1, g2), extra = gates
    nonce = add((full(1280), place(g1, 51, 17, 4)), (full(1536), place(g2, 63, 16, 5)), (256, e.by_values(17, single=True)), (1280 / lanes, mask))
    whole = e.drawn(8 * eK, "residue", True)
    plain = add((1, ((2 * e.d + 1) / M, 0)), (e.w, pair.drawn(1, "residue", True)), ((e.w - 1) / e.out, (e.d > f, 0)))
    kit = add((708 - 128 - 15, pair.gate()), (170, pair.drawn()), *((1, pair.lift(64, m, masks=False)) for m in list(range(1, 65)) + list(range(23, 43))), *((1, pair.lift(64, m)) for m in range(8, 23)),
              (1, pair.by_values(64, single=True)), (128, plain), (64 * e.w, pair.drawn(1, "residue", True)))
    fa = e.batch(2 * size[0] * (1280 * (g1 + extra) + 1536 * (g2 + extra)) / n, [(17, 4 * size[0] * (1280 * 5 + 1536 * 6) / n + 2816)], primes=[(32, 2)])
    fk = pair.batch(2 * size[1] * 16428 / n, [(64, 4 * 99 * size[1] / n)])
    fixed = [(x["sent"] + y, x["down"]) for x, y in ((fa, left(e, 6 + 6 * 17 + 3)), (fk, left(pair, 4 + 5 * 64)))]
    for T1 in range(e.d + 1, min(M, e.d + 12) + 1):
        for T2 in range(max(e.d + 1, 2 * f - 6), M + 1, 2):
            for r in (12, 13, 14):
                test, fit, s1, s2 = chances(f, T1, T2, r)
                if fit < 0.85 or profile not in (None, (T1, T2, r)):
                    continue
                a, point = once / (1 - (1 - test * fit) ** once), 64 * e.w / 8
                lists, kits, blinds, sums, bodies, rounds = a, a, a, 2 * a, a, 3 * a / once
                if chain:
                    lists = 1 / (1 - (1 - test) ** chain[0]) / fit
                    kits, bodies = chain[0] * lists, chain[0] * lists if chain[1] else a
                    sums, rounds = lists + 2 * bodies, 3 * lists if chain[1] else 2 * lists + a
                if first:
                    a, lists, blinds, kits = size[0], size[0], size[0], size[1]
                parts = dict(nonces=add((a / 8, nonce)), kits=add((kits / 8, kit)), blinds=add(((blinds * T + lists) / 8, whole)), batches=add((a / size[0], fixed[0]), (kits / size[1], fixed[1])),
                             commit=(a * (3680 * T1 + 192 * r * T2) / M, a * 2688),
                             after=(lists * (eK + 32 * (f + 1)) + sums * T * eK + kits * point + bodies * 3680 / lanes, lists * (eK + 32 + 160 + 32 * bool(chain)) + kits * (f * point + 8 + 128)))
                if first:
                    parts["after"] = (2 * (eK + 32 * f + 2 * T * eK + point + 3680 / lanes), 2 * f * point)
                secs = a * ((1280 * g1 + 1536 * g2) * (10 * e.w / n + 1) * TK + 15616 * 4 * 5 * e.w * T17 / n + 0.04 + 0.01 + (1280 * 300 + 1536 * 350) / n * (wide.work()["products"] / CO.GF + wide.work()["stream"] * e.w / CO.AES)) + kits * 400 * 5 * e.w * T64 / n
                out.append(dict(kB=sum(x[0] for x in parts.values()) / 1e3, down=sum(x[1] for x in parts.values()) / 1e3, helper=sum(x[0] for key, x in parts.items() if key != "after") / 1e3, rounds=rounds, parts=parts, secs=secs, profile=(T1, T2, r),
                                nonce=[x / 8e3 for x in nonce], kit=kit[0] / 8, ahead=(fa["rounds"], fk["rounds"]), signs=1 - (1 - test * fit) ** size[0],
                                at=f"panels {T1} and {T2}, {r} digits, widths {s1:.0f} and {s2:.0f}, test {test:.3f}, format {fit:.3f}; {a:.2f} attempts"))
    return min(out, key=lambda x: x["kB"])


show = lambda x: "%.0f (%.0f)/%.0f at %.1f" % (x["kB"], x["helper"], x["down"], x["rounds"])


def keygen(e):
    """kB sent by a dealer of lines and received by a holder that reads all lists, with public replies and lines on f + 1 dealers. Half of a least deal stays unused in each code."""
    (e, pair), M, f, k = engines(e), e.M, e.f, e.k
    one = lambda n: e.by_values(n, kind="residue", single=True, public=True)
    plain = lambda n: add((n, ((2 * e.d + 1) / M, 1)), (n * e.w, pair.drawn(1, "residue", True)), (n * (e.w - 1) / e.out, (1, 1)))
    left = lambda x, bits: words(x) * x.listed(M - x.d - 2, k - 1) * x.w * bits / 16
    dealt = add((564 * (f + 1) * 23, (e.owned()[0] + 1 / M + e.owned(1, "residue", single=True)[0], 1 + e.owned()[1])))
    bits = add((5632, one(23)), (5632, e.drawn(23, "residue", True)), ((5632 + 1536 + 564) * 23, (1, 1)), (256, add((1, e.drawn()), (1, (1, 1)))), (564 * (24 * f + 20), (e.gate()[0], 1)), (1, dealt),
               (2816, add(*((1, pair.lift(64, 64 - i, False)) for i in range(4)))), (2816 + 129, plain(64)), (2816 * 17, (1 + e.w * e.listed(M - e.d - 2, k - 1 / e.w) / e.out, 1 + (e.w * e.out - 1) / M)),
               (1280 * bundle(e)[0], (23 * (e.d + 1) / M, 23)), (1280, bundle(e)[1]),      # the turns: values from a panel, under 1,280 wires of masks
               *((2, pair.lift(64, i, False, False)) for i in range(1, 65)), (2 * 64, (1, 1)), (2 * (63 + 64) + 1, (e.gate()[0], 1)))      # the key test
    fx = e.batch(2 * 564 * 24 * f / (e.l * k), [(17, 2)], 564 * 23 * (f + 1), dealers=f + 1, primes=[(32, 2 * 5632)])
    ring = [pair.batch(0, [(64, 6000)])[key] - pair.batch(0)[key] for key in ("sent", "down")]      # the check over 64 bits, on pair keys
    up = bits[0] / 8 + fx["sent"] + ring[0] + left(pair, 5 * 64) + left(e, 2 * 17 + 12) + (M / (f + 1) - 1) * (dealt[0] / 8 + fx["up"]["link"])
    return up / 1e3, (bits[1] / 8 + fx["down"] + ring[1] + fx["listed"] * (f + 1) / M) / 1e3


if __name__ == "__main__":
    print("1. Controls")
    x = rows(ML["Nine"](), 17, (36, 256))
    check("with the units of nine slots on seeds the model sends %.1f and receives %.0f kB at 17 of 25, the 20 and 103 of the main file's script at four rounds within 6%%" % (x["kB"], x["down"]), abs(x["kB"] / 20 - 1) < 0.06 and abs(x["down"] / 103 - 1) < 0.06)
    if TWICE > 1:
        sys.exit(len(bad) != 1)
    _, _, _, _, B, L = MT["chances"](ROW, 2, 1, 2, 2, 13, 0)
    terms = (2 ** -43.6, (L / 2 ** 22) ** 2 / 8 * 1.001, L / 2 ** 43, L * 3140 ** 2 / 2 ** 65)
    p, lack = exp(-ROW["level"] * B), 2 ** -68.1
    lost = lambda eps, level: 2 ** 65 * 1.01 * p * (2 * 2 ** -61.4 / 256 + lack + 256 * (eps + 2 ** -52 + 2 * lack) ** 2 * (1 + p / (2 - 2 * p))) / log(2) + level / 256
    check("the four terms of Lemma 3 are 2^%.1f, 2^%.2f, 2^%.2f and 2^%.2f, in all 2^%.2f" % (*map(log2, terms), log2(sum(terms))), sum(terms) < 2 ** -40.4)
    check("bits lost: %.3f and %.3f; at the 2^-42.4 of row 3 the same formula gives %.3f, within the printed 0.71" % (lost(2 ** -40.4, 128), lost(2 ** -40.4, 192), lost(2 ** -42.4, 128)), lost(2 ** -40.4, 128) < 0.69 and lost(2 ** -40.4, 192) < 0.94)
    far = (126 - 4) * L / 128 - ROW["level"] * B - 2 ** -14
    check("the far end lies at %.1f B, with chance 2^%.0f" % (far / B, -(far - B * B / 2) ** 2 / (2 * B * B) / log(2)), (far - B * B / 2) ** 2 / (2 * B * B) / log(2) > 166)
    keys = (HERE / "moulin_cores_keys.py").read_text()
    space = {"__file__": str(HERE / "moulin_cores_keys.py"), "__name__": "keys"}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(keys.split("worst, holds")[0], space)
    step = 12 * 43 * CO.Q / 2 ** 17
    fits = [(space["fit"](2 ** 17 * sqrt((2.6 * step ** 2 + 32 * 1183 ** 2) / h)), space["fit"](2 ** 17 * sqrt((1.7 * (step / 6) ** 2 + 1200 ** 2) / h))) for h in range(1, 141)]
    one = 1280 * max(a[3] for a, _ in fits) + 1536 * max(b[3] for _, b in fits)
    check("the chains of the sampler meet its lemma for 1 to 140 honest members, at 2^%.2f for a party" % log2(one), all(a[4] and b[4] for a, b in fits) and one < 2 ** -88.4)
    print("\n2. Later signatures: one attempt a list | two lists at once | a chain of two and three with one body a round, and of two, three and four with all at once | short circuits")
    SET = ((25, 8, 17, 5, 3, (2, 3, 5), (30, 255)), (34, 11, 23, 6, 3, (2, 3), (36, 270)), (50, 16, 34, 8, 4, (2, 3), (36, 288)), (64, 21, 43, 8, 4, (2, 3), (44, 264)), (100, 33, 67, 8, 4, (2, 3), (68, 272)),
           (128, 42, 86, 8, 4, (2, 3), (66, 264)), (200, 66, 134, 8, 4, (2,), (70, 280)))
    for M, f, T, w, l, gs, size in SET:
        for g in gs:
            e = Large(M, f, g, w=w, lanes=l)
            x = rows(e, T, size)
            a, b = (rows(e, T, s, first=True, profile=x["profile"]) for s in ((3, 4), size))      # a key keeps its profile, and a fill ends before the message
            print(f"   {T} of {M}, GF(2^{w}), {e.k} slots, keys of {g} ({e.keys:,}) |", show(x), "|", show(rows(e, T, size, once=2)), "|", *(show(rows(e, T, size, chain=c)) for c in ((2, 0), (3, 0), (2, 1), (3, 1), (4, 1))), "|", show(rows(e, T, size, MT["GATES"]["shallow"])))
            print("      %s; a nonce %.1f/%.1f kB, a kit %.0f B; %.2f core-seconds; the check takes %d and %d rounds" % (x["at"], *x["nonce"], x["kit"], x["secs"], *x["ahead"]))
            print("      parts:", ", ".join("%s %.1f/%.1f" % (key, u / 1e3, d / 1e3) for key, (u, d) in x["parts"].items()))
            print("      a first batch of three attempts and four kits %.2f/%.2f MB, signs with %.2f; fill %.1f/%.1f MB; all parties send %.1f MB; key generation %.0f/%.0f kB" % (a["kB"] / 1e3, a["down"] / 1e3, a["signs"], b["helper"] / 1e3, b["down"] / 1e3 - b["parts"]["after"][1] / 1e6, (T * x["kB"] + (M - T) * x["helper"]) / 1e3, *keygen(e)))
        if M <= 128:
            print(ML["RIVALS"] % ML["moulin"](T, M, f))
    print("\n3. 67 of 100 on pair keys, other batches (attempts, kits):", ", ".join(f"{s}: {show(rows(Large(100, 33), 67, s))}" for s in ((8, 68), (17, 136), (34, 136), (136, 544), (272, 1088))))
    print("   fewer corrupt among 100, any 67 sign:", ", ".join(f"f = {f}: {show(rows(Large(100, f), 67, (68, 272)))}" for f in (16, 25)))
    print("   2f + 3 to 3f holders beside 16 corrupt, T = the least admitted:", ", ".join(f"{max(33, (M + 18) // 2)} of {M}: {show(rows(Large(M, 16, w=6, lanes=3), max(33, (M + 18) // 2), (36, 270)))}" for M in (35, 39, 43, 47)))
    sys.exit(1 if bad else 0)
