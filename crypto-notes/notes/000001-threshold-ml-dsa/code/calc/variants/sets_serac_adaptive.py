"""Serac on ML-DSA-44 and ML-DSA-87 under adaptive corruption and quantum queries (proofs/other-sets-serac-adaptive.md).

Run: python3 sets_serac_adaptive.py      (about a minute)
Constants of the core, small exact cases of the dither on 44 arcs, the premises of the lift at each column and mix of sizes, counts for streams from a cipher,
and margins beside one stock key, by the method of security/margins.md.
"""
import sys
from dataclasses import replace
from itertools import combinations, product
from math import ceil, comb, e as euler, exp, lgamma, log, log2, sqrt

import numpy as np

sys.argv = sys.argv[:1]
from _sets_margins import MODELS, PRICERS, carry, entry, mg, stock
from _sets_profile import FIVE, FIVE_RUNS, Q, TODAY, TWO
from _sets_serac import PARS, PK, Group, sweep

P, bad = 330 * 2**17 * Q + 1, []
def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text, flush=True)
    bad.extend([] if ok else [text])


print("1. The core: the largest pass chance, the static loss of the static file, and the loss with the factor for the cells")
#          name             nu   rows (variance, n, k)                              order  Xi    N - 1  lack  test  far  matrix  advantages; printed losses
COLS = (("44, k >= 64", 385, ((9, 16, 64), (3.2, 16, 80), (3.2, 16, 88)), 1024, 80, 60, 69, 40.5, 221, 273, (128, 150), (0.40, 0.43)),
        ("44, k < 64", 385, ((9, 16, 40), (9, 16, 48), (9, 16, 55)), 512, 80, 67.5, 68.5, 40.5, 221, 273, (128, 150), (0.47, 0.52)),
        ("65, short", 843, ((3.2, 17, 640), (3.2, 17, 660)), 1024, 82, 61.5, 70, 41, 724, 242, (128, 192), (0.26, 0.33)),
        ("87, short", 592, ((3.2, 16, 220), (3.2, 16, 264), (3.2, 16, 320)), 2048, 81.5, 61.5, 69.5, 41.5, 287, 290, (192, 256), (0.31, 0.34)),
        ("87, long", 592, ((9, 17, 320), (9, 17, 480)), 1024, 82.5, 70.5, 70, 41.5, 470, 290, (192, 256), (0.31, 0.37)))
GROUPS, CORE = ((5, 2), (10, 3), (13, 4), (17, 8), (25, 8), (25, 12)), {}
extra = log2(1.0044) + 2**67 * 25 * 2**-88.5 / log(2) + 3 * 2**67 * 2**-109 / log(2)      # key generation, noise and smoothing
for name, nu, rows, top, xi, norm, lack, test, far, smooth, advs, printed in COLS:
    p0 = max(exp(2**-17 - 9.05 * nu / (sqrt(v) * k * Q / 2**n)) for v, n, k in rows)
    eps = 2**-test + 2**-norm + 2 * 2**-lack + 2**-100
    step = lambda a: 2**65 * 1.01 * (2 * a * 2**-xi + 2**-lack + a * eps**2 * (1 + p0 / (2 * (1 - p0)))) / log(2)
    loss = lambda lam, cells: min(step(a) + (lam + cells) / a for a in range(2, top + 1))
    CORE[name] = (p0, top, xi, norm, lack, test, far, smooth)
    check(f"{name}: p0 {p0:.4f}, order times error 2^{log2(top * eps):.1f}, static " + "; ".join("%.3f" % loss(x, 0) for x in advs),
          top * eps < 2**-29 and all(loss(x, 0) <= y + 0.005 for x, y in zip(advs, printed)))
    for lam in advs:
        print(f"     from real messages at 2^-{lam}: static %.3f; " % (ceil(1000 * (loss(lam, 0) + extra)) / 1000)
              + "; ".join("%d, %d: %.3f" % (N, f, ceil(1000 * (loss(lam, log2(comb(N, f))) + extra)) / 1000) for N, f in GROUPS))
    print("     the most that the cells add: %.3f" % max(loss(x, log2(comb(N, f))) - loss(x, 0) for x in advs for N, f in GROUPS))
for s, nz, nw, arcs in ((44, 1024, 1024, 44), (65, 1280, 1536, 16), (87, 1792, 2048, 16)):
    draws = 25 * (nz * (2 + 11 + 12) + nw * (1 + 3 + 4)) + 2**10
    check(f"ML-DSA-{s}: at most 2^{log2(draws):.2f} exact draws for an attempt; unseen arcs 2^{-nw / 2 * log2(arcs):.0f}", draws < 2**21 and 67 + 21 - 410 < -320)
for s, nz, nw, cap in ((44, 1024, 1024, -89.4), (65, 1280, 1536, -89.0), (87, 1792, 2048, -88.5)):
    chain = lambda m: m * 2**-104.04 + (m - 2) * 2**-104.6 + 2**-133
    check(f"ML-DSA-{s}: chains of 12 and 4 draws cost a signer 2^{log2(nz * chain(12) + nw * chain(4)):.2f} for an attempt", log2(nz * chain(12) + nw * chain(4)) < cap)
print("     the guess on all terms: " + "; ".join("%d, %d: %.1f" % (N, f, log2(sum(comb(N, j) for j in range(f + 1)))) for N, f in GROUPS))

print("2. The hidden parts of the dither on 44 arcs, counted exactly: in each cell on five holders with two corrupt, and with a corruption after Top on three holders")
crt = lambda x, y: (33 * x + 12 * y) % 44
def spread(columns, lines, fixed):      # distribution of the sums modulo 11 on all lines, over the picks of the hidden columns
    out = {}
    for h in product(range(11), repeat=len(columns)):
        key = tuple((fixed + sum(row[c] * x for c, x in zip(columns, h))) % 11 for row in lines)
        out[key] = out.get(key, 0) + 1
    return out
def keeps(lines, f):
    k = len(lines)
    return all(sum(sum(a * row[c] for a, row in zip(co, lines)) % 11 != 0 for c in range(len(lines[0]))) > f for co in product(range(11), repeat=k) if any(co))
good, lost = [[1, 1, 1, 0, 1], [0, 1, -1, 1, 2]], [[1, 1, 1, 0, 1], [1, 1, 1, 1, 2]]
flat = lambda lines: all(len(d := spread([c for c in range(5) if c not in U], lines, 3)) == 121 and len(set(d.values())) == 1 for U in combinations(range(5), 2))
check("a matrix that keeps its rank modulo 11 gives uniform sums on both lines in all ten cells", keeps(good, 2) and flat(good))
check("control: one that loses it does not", not keeps(lost, 2) and not flat(lost))
check("two uniform bits and a uniform pick give each of the 44 arcs once", sorted(crt(x, y) for x in range(4) for y in range(11)) == list(range(44)))
mass = {}
for c in product(range(16), repeat=3):      # three candidates, the note, and the first pick
    flags = tuple(x < 11 for x in c)
    if any(flags):
        mass.setdefault(flags, {}).setdefault(c[flags.index(True)], []).append(c)
check("given the note a pick is uniform under 11", all(sorted(d) == list(range(11)) and len({len(v) for v in d.values()}) == 1 for d in mass.values()))
RULES = (lambda w: 0 * w[0], lambda w: w[0] % 3, lambda w: (w[0] + 2 * w[-1]) % 3)      # whom to corrupt, from the first top
def apart(views):      # the largest distance between the views for two values of the secret
    mass = [np.bincount(v, minlength=max(map(np.max, views)) + 1) / len(v) for v in views]
    return max(np.abs(m - mass[0]).sum() / 2 for m in mass)
def plain(rule, whole):
    """Two attempts modulo 11. Holder 0 picks h, the others know the value g of its set, and the secret is the pair of carries."""
    h1, g1, h2, g2 = np.indices((11,) * 4).reshape(4, -1)
    out = []
    for c1, c2 in product(range(3), repeat=2):
        w1, w2 = (c1 + h1 + whole * g1) % 11, (c2 + h2 + whole * g2) % 11
        j = rule((w1,))
        out.append((((w1 * 11 + w2) * 3 + j) * 11 + np.where(j == 0, h1, g1)) * 11 + np.where(j == 0, h2, g2))
    return apart(out)
def option(E, new, rule, q=7):
    """Three attempts on one block, with 3 for 11. Three dealers pick a, h and k, and the secret is their residues modulo q, which give carries and a moved lift."""
    x = np.indices((3,) * 9).reshape(3, 3, -1)
    a, h, k, E, out = x[0], x[1], x[2] if new else x[1], np.array(E), []
    for xi in product(range(q), repeat=3):
        total = E @ np.array(xi)
        w1 = (E @ a + (total // q)[:, None]) % 3
        w2, w3, j = (w1 + E @ h) % 3, (w1 + E @ k + (total % q > q // 2)[:, None]) % 3, rule(w1)
        seen = [*w1, *w2, *w3, j, np.choose(j, (a + np.array(xi)[:, None]) % 3), np.choose(j, h), np.choose(j, k)]
        out.append(sum(v * 3**i for i, v in enumerate(seen)))
    return apart(out)
check("plain form: the view does not read the carries under three rules; control, with no value of the set: " + ", ".join("%.2f" % plain(r, 0) for r in RULES),
      max(plain(r, 1) for r in RULES) < 1e-12 and min(plain(r, 0) for r in RULES) > 0.05)
kept, lost3 = [[1, 0, 1], [0, 1, 1]], [[1, 1, 0], [1, 1, 1]]
check("the option: the view does not read the residues under three rules; control, with no new pick: " + ", ".join("%.2f" % option(kept, False, r) for r in RULES),
      max(option(kept, True, r) for r in RULES) < 1e-12 and min(option(kept, False, r) for r in RULES) > 0.9)
check("control: with the rank lost in one cell a fixed holder sees nothing, and a choice after Top does: " + ", ".join("%.2f" % option(lost3, True, r) for r in RULES),
      option(lost3, True, RULES[0]) < 1e-12 and min(option(lost3, True, r) for r in RULES[1:]) > 0.3)

print("3. The lift at each column, mix and degree: least mean of a lucky share, nats to spare, repeats of a key, seven values under keys of pages; the least field of a lock")
lucky = lambda k, mean: (k * log(mean) - lgamma(k + 1)) / log(2)
MIXES = (("both fields of bits", dict(ell=256, ell_ring=256)), ("other check fields", dict(field_bits=252)), ("stored keys", dict(key=32)), ("hidden strings", dict(secret=32)),
         ("digests", dict(digest=64)), ("keys and digests", dict(key=32, digest=64)), ("all", {k: getattr(TODAY, k) for k in ("ell", "ell_ring", "field_bits", "link_bits", "key", "secret", "digest")}))
lists = [(44, "lean", TWO), (44, "middle", TODAY), (87, "large", FIVE), (87, "fourth", FIVE_RUNS)]
lists += [(87, "mix", replace(FIVE, ell=l, ell_ring=l, field_bits=b, digest=d)) for l, b, d in product((256, 272), (252, 268), (64, 72)) if (l, b, d) != (272, 268, 72)]
for s, tag, p in lists:
    for ell in sorted({p.ell, ceil(p.ell / 5) * 5}):
        d = 8 * p.digest
        least = min(ell - p.sums(Q) * log2(Q), log2(Q + 1) + 23 + p.numbers)
        spare = 2.0 ** (least - 12) / 3 - (2**33 + d + 9 + ell) * log(2)
        repeats, pages = 2 * ell - d - 1, lucky(7, 2.0 ** (125 + ell - d)) + d + 1
        kmin = min(p.ell, p.ell_ring, p.degree(Q) * log2(Q), p.degree(P) * log2(P))
        check(f"ML-DSA-{s}, {tag}, {ell} bits, degree {p.degree(Q)}, digests of {p.digest} bytes: 2^{least:.1f}; 2^{log2(spare):.1f}; 2^{repeats}; 2^{pages:.1f}; 2^{kmin:.1f}",
              least > 48.9 and spare > 256 * log(2) + 2 and repeats <= 37 and pages < -258 and (1.02 - 1 - 2**-6) * 2**least > 2**41 and p.sums(Q) <= p.degree(Q) >= (4 if s == 44 else 8))
check("2^39 values repeat a key, where 2^37 are expected, with chance under 2^(-2^38) for all names", 2**39 * log2(euler / 4) + 641 < -2**38)
check("control: a coin of 180 bits in the lean column has no nats to spare", 2.0 ** (180 - 6 * log2(Q) - 12) / 3 < 2**33 * log(2))
calls = 4001 * 257 + 26 * 27 // 2 + 16
check(f"caps: {calls:,} calls behind a call, for 4,000 named batches of 256 rounds, a tree of depth 25 and the steps on a message; digests; ties",
      calls < 2**20 and 4000 + 16 < 2**16 and 25 * 2**20 < 2**28 and 2**20 * 23 + 11 * 66 < 2**25)
check(f"control: {128 * 6 * 25:,} blocks from batches of their own pass 2^20 calls from {ceil(2**20 / (128 * 6 * 25 + 1))} rounds on, and stay under 2^23", 2**22 < (128 * (6 * 25 + 1) + 1) * 257 + 26 * 27 // 2 + 16 < 2**23)

print("4. Streams from AES among 25: blocks under one seed for a batch of 128 attempts on new cores, each input mask under each seed; sigma at the static counts and under all seeds")
SIGMA = {}
for T, f, slots in ((17, 8, 9), (25, 12, 1), (13, 12, 1)):
    for s, p in ((44, TWO), (65, TODAY), (87, FIVE)):
        e = Group(PARS[s], p, 25, f, T, slots)
        first = T < 2 * f + 1
        c = sweep(e, ((2, 1),), alone=first)[0]["c"]
        core, n = c["core"], 128 * PARS[s].nw
        att = e.tries(c["j"], c["j2"], c["top"], c["low"], c["low"], core)
        bits = (n * (core["stream"] + att["stream"]) + e.batch(n * (core["rows"] + att["rows"]), n * core["leaves"], (c["top"] == "ring") * 4 * n)["stream"]) / e.keys
        bits += first * 128 * T * 8 * (2 * e.ef + ceil(p.ell / 8) * ceil(PARS[s].nw * PARS[s].top / p.ell))      # masks of tags
        blocks = bits / 128 * 25 / (25 - f) + 2**13
        release = (f + 1) * (4 * ceil(p.ell / 128) + 2 * ceil(p.degree(Q) / 4) + 2 * ceil(p.degree(P) / 2) + 16 * (p.degree(Q) + p.degree(P)))      # numbers, with eight spare blocks for each string
        sums = lambda seeds, views: log2(1.01 * seeds * (2**64 * blocks**2 + (not first) * views * 2**65 * (release + 2**13) ** 2)) - 129
        SIGMA[s, T, f] = sums(1 + first, 1), sums(comb(25, f), T)
        check(f"{T} of 25, {f} corrupt, ML-DSA-{s}: 2^{log2(blocks):.1f} blocks; a release may read {0 if first else release:,} numbers; sigma 2^{SIGMA[s, T, f][0]:.1f} and 2^{SIGMA[s, T, f][1]:.1f}"
              + " (%.2f bit)" % (2 ** SIGMA[s, T, f][1] / log(2)), release < 2**13 and SIGMA[s, T, f][0] < (-25 if f == 8 else -22) and SIGMA[s, T, f][1] < (-5 if f == 8 else -1))
check("strings modulo 11 and modulo P are refused with chances 2^%.1f and 2^%.1f, and 33 in a row modulo 11 with 2^%.0f" % (log2(2**32 % 11) - 32, log2(2**64 % P) - 64, 33 * (log2(2**32 % 11) - 32)),
      2**32 % 11 / 2**32 < 3 / 1024 and 33 * (log2(2**32 % 11) - 32) <= -990)
COVERS = PK["family"](25, 8, 9)[0]
check(f"keys for covers: {COVERS:,}, fewer than the {comb(25, 8):,} seeds", COVERS < comb(25, 8))


def core_of(name):
    p0, top, xi, norm, lack, test, far, smooth = CORE[name]
    return {"let": {"p0": repr(p0), "lack": f"2**-{lack}", "ep": f"2**-{test} + 2**-{norm} + 2*lack + 2**-100", "kap": "log2(1.0044)", "Ln": "2**Qa*T*2**-88.5/ln(2)"},
            "renyi_fn": f"2**Qr*1.01*(2*a*2**-{xi} + lack + a*ep**2*(1 + p0/(2*(1 - p0))))/ln(2)*a/(a - 1) + (log2(binom(N, f))/(a - 1) if Ad == 1 else 0)",
            "renyi_range": [2, top], "stat": {"far end": f"1 + Qa - {far}", "matrix does not": str(-smooth)}}


def proved(d, p, links, few=False):
    """The terms of the theorems that the entry, as carried to this column, lacks. few: relays, with strings at f + 1 holders."""
    k, m, dg, quantum, guess = 8 * p.key, 8 * p.mac, 8 * p.digest, d["model"] == "QROM", {"guess": "gs"}
    kmin = f"min({p.ell}, {p.ell_ring}, {p.degree(Q)}*lq, {p.degree(P)}*lP)"
    let = {"nall": "S + log2(N*(N - 1))", "pairs": "log2(binom(N, 2))", **d["let"], "Nsig": "log2(T) + log2(2**QS + 2**(Nb + 7))"}      # noise may be drawn at Join
    if quantum and few:
        let["gs"] = let["gs"].replace("binom(N, 2)", "(f + 1)*binom(N, 2)")
    if quantum:
        let.update(N1="log2(2**nall + N*2**G)", N2="log2(2*2**S*binom(N, f) + 2**G*(binom(N, 2) + N))", lm="S + G", aF="log2(3 + 2**S + 2*2**(S + G))")
    d["let"] = let
    for h in d["hash"] + d["stat"]:      # a copied ciphertext also enters keys toward corrupt holders
        h["log2"] = h["log2"].replace("3 + 2*nct + ", "3 + 2*nall + ")
    for h in d["hash"]:
        if h.get("short") == "search on fresh seeds":
            h["log2"] = h["log2"].replace("S + log2(N*(N - 1))", "log2(3) + nall")
        if h.get("short") == "search on private seeds":
            h["log2"] = h["log2"].replace(f"2**-{dg}", "2**-512").replace("log2(N) + QS", "Nsig").replace("QS + log2(T)", "Nsig + 1")
        if h.get("short") in ("search on relayed values", "search on strings", "state of a sponge"):
            h["under"] = guess
    for h in d["stat"]:
        why = h.get("why", "")
        h["log2"] = h["log2"].replace("N*2**QS*", "2**Nsig*").replace("T*2**(QS - ", "2**(Nsig + 1 - ")
        if "took as a guess" in why:
            h["log2"] = h["log2"].replace("- 254", f"+ log2(2**(1 - {p.ell}) + 2**(1 - {p.degree(P)}*lP))")
        if "Join or of the verdict" in why:
            h["log2"] = f"Nb + log2(2*N) + log2(2**-{m} + 2**-{kmin})"
        if "searches for keys and seeds" in why:
            h["log2"] = h["log2"].replace(str(dg), "512")
    if quantum and "relays" in links:      # the named form of Theorem K1
        for h in d["hash"] + d["stat"]:
            h["log2"] = h["log2"].replace("(5 + u2 + nct) if late", "(log2(144) + u2) if late").replace("nct + Th - 255", "Th - 252")
    for t in d["terms"]:
        if t["role"] == "machinery" and "why" not in t:
            t["loss"] = {**t["loss"], **guess}
    if few:
        d["hash"].append({"log2": f"2 + {'Th' if quantum else 'Qx'} - {k}", "under": guess, "short": "search on relayed values"})
        d["stat"].append({"log2": f"2 + {'Th' if quantum else 'own'} - {k}", "under": guess})
    if (few or "relays" in links) and not quantum:
        d["hash"].append({"log2": f"2*Qx - {dg}", "under": guess, "short": "digests of lists"})
        d["stat"].append({"log2": f"log2(2**(2*own - {dg}) + {0 if few else '2**(own + nall - 256)'} + 2**(own + 2 - {k}))", "under": guess})
    d["stat"].append({"log2": f"log2({4 if few or 'relays' in links else 3}) + nall - {m}", "under": guess})
    if quantum:
        shown, late = lambda x: f"({x}) if Ad else -999", lambda x: f"({x}) if late else -999"
        salts = [{"log2": f"log2(2**Col + 2**(2*n - {dg}) + 2**(n + Th - {dg}))"}, {"log2": shown(f"2 + D + Qh + Ns - {dg}"), "root": True},
                 {"log2": shown(f"s + Ns - {dg}"), "root": True}, {"log2": shown(f"log2(2**n + 2**s + 2**Ns) + Ns - {dg}")}]
        seeds = [{"log2": late("2 + D + Qh + Nsig - 512"), "root": True}, {"log2": late("s + Nsig - 512"), "root": True}, {"log2": late("log2(2**n + 2**s + 2**Nsig) + Nsig - 512")}]
        d["hash"] += [{**h, "short": "hashed salts"} for h in salts] + [{**h, "short": "private seeds of 64 bytes"} for h in seeds]
        d["stat"] += [dict(h) for h in salts[:1] + salts[2:] + seeds[1:]]
        for mm, nw in [(2, "nall")] * 2 if "relays" in links else [(1, "pairs")] if links == "by hand" else []:
            d["hash"] += [{"log2": late(f"2 + log2({mm}) + u2k"), "root": True, "short": "hidden strings"}, {"log2": late(f"s + {nw} - {k}"), "root": True, "short": "hidden strings"},
                          {"log2": late(f"s + {nw} - {k}"), "short": "hidden strings"}]
            d["stat"] += [{"log2": late(f"n + {nw} - {k}"), "root": True}, {"log2": late(f"log2({mm}*2**n + 2**(n + {nw}) + 2**(2*{nw} - 1)) - {k}")}]
    return d


def cipher(d, white):
    """Streams from AES: the static counts, or all seeds and views with no guess of the set; three streams of 2^31 numbers for a batch and one of 2^13 for a release; repeats are a factor."""
    quantum = d["model"] == "QROM"
    every = lambda a, b: f"log2(3*2**(Nb + {a}) + (0 if tags else T*2**(Qr + {b}))) + log2(binom(N, f))"
    hidden = lambda a, b: f"({every(a, b)}) if Ad == 1 else log2(6*2**(Nb + {a}) if tags else 3*2**(Nb + {a}) + 2**(Qr + {b}))"
    d["let"].update(nk=hidden(0, 0), lB=hidden(31, 13), nE=every(31, 13))
    d["stat"] = [h for h in d["stat"] if " if aes else " not in h["log2"]]
    for h in d["hash"]:
        if h.get("short") == "search on whitened streams":
            h["log2"], h["under"] = ("2 + D + " if quantum else "3 + ") + "Qh + lB - 383", {"guess": "gs"}
    if white:
        d["stat"].append({"log2": "log2(2**(nE + lB - 383) + 2**(2*lB - 383) + 2**(nk - 450) + 2**(nk - 350))", "under": {"guess": "gs"}})
    else:
        for t in d["terms"]:
            if t["instance"] == "aes-256":
                t["loss"] = {"hybrid": "nk", "guess": "gs"}
        d["stat"].append({"log2": "2*nk - 256 if Ad == 1 else -999"})
    return d


def row(s, p, links="as specified", Ad=0, aes=None, standard=True, col=None, cell=None, over=None, models=MODELS[2:], caps=36, **more):
    col, cell, out = col or {44: "44, k >= 64", 65: "65, short", 87: "87, short"}[s], cell or dict(T=17, N=25, f=8), {}
    o = {"Ad": Ad, **(over or {}), **({"aes": 1} if aes else {})}
    factor = 2 ** SIGMA[s, cell["T"], cell["f"]][Ad == 1] / log(2) if aes else 0      # e^sigma on the whole bound
    for kind in ("ROM", "QROM"):
        if aes == "plain" and kind == "QROM" and Ad == 1:
            continue
        form = links if links != FEW else "relays" if kind == "QROM" and Ad == 1 else "by hand"      # Lemma 3 on pair keys reads these strings as relays
        d = proved(carry(entry("serac", kind, **cell), s, p, links=form, core=core_of(col), white=aes == "whitened", standard=standard, **more), p, form, links == FEW and form != "relays")
        d = cipher(d, aes == "whitened") if aes else d
        d["let"] = {a: x.replace("2**36 + 2", f"2**{caps} + 2") for a, x in d["let"].items()}      # the product of the two caps on witnesses
        for m in models:
            if PRICERS[m].m.quantum == (kind == "QROM"):
                level, _, binds, _ = PRICERS[m].level(d, o)
                out[m] = (level - factor - stock(s, m), PRICERS[m].online(d, o) + factor, binds)
    return out


text = lambda r: "; ".join("%+.1f" % r[m][0] for m in r) + " | " + ", ".join("%d" % ceil(r[m][1] - 0.05) for m in r)
FORMS = ((44, TWO, "as specified"), (87, FIVE, "as specified"), (87, FIVE, "relays"), (87, FIVE, "lasting relays"), (87, FIVE, "by hand"), (65, TODAY, "as specified"))
FEW = "relays, strings at f + 1 holders"
GAMES = ((0, "static"), (2, "the guess"), (1, "no guess"))

print("5. Controls")
want = ("-0.3 -0.3 -0.3", "-13.9 -9.6 -8.9", "-9.3 -6.0 -5.1", "-8.3 -5.3 -4.3", "-0.3 -1.0 -1.0")
for (s, p, links), w in zip(FORMS, want):
    r = row(s, p, links)
    check(f"static, ML-DSA-{s}, {links}: the row of sets_machinery_levels.out is {w}; here " + text(r), all(abs(float(x) - r[m][0]) < 0.15 for x, m in zip(w.split(), r)))
own = mg.row(entry("serac-87", "ROM", T=17), PRICERS, None, False)["gates"]["margin"]
mine = row(87, FIVE, standard=False)["gates"][0] + stock(87, "gates") - stock(65, "gates")
check("the entry of the margins for ML-DSA-87 gives %+.1f in gates beside a stock ML-DSA-65 key, and these terms %+.1f" % (own, mine), abs(own - mine) < 0.15)
wide = max(a[m][0] - b[m][0] for Ad, _ in GAMES for s, p, links in FORMS for a, b in [(row(s, p, links, Ad), row(s, p, links, Ad, caps=39))] for m in a)
check("with no cap on named batches, 2^23 calls behind a call lower the margins of part 6 by %.3f bit at most" % wide, wide < 0.01)

print("6. Margins at 17 of 25 with 8 corrupt, to the standard's own game: gates; depth 2^40; depth 2^64 | online errors")
for Ad, game in GAMES:
    for s, p, links in FORMS:
        print(f"     {game}, ML-DSA-{s}, {links}: " + text(row(s, p, links, Ad)))
print("   ending in the two lattice problems")
for Ad, game in GAMES:
    for s, p, links in FORMS:
        print(f"     {game}, ML-DSA-{s}, {links}: " + text(row(s, p, links, Ad, standard=False)))
print("   ML-DSA-87 beside a stock ML-DSA-65 key, set-up as specified, ending in the two lattice problems: margin and the term that binds")
for Ad, game in GAMES:
    for tag, kw in (("17 of 25, short table", {}), ("17 of 25, long table", dict(col="87, long")), ("13 of 25 with 12 corrupt, long table", dict(col="87, long", cell=dict(T=13, N=25, f=12)))):
        r = row(87, FIVE, Ad=Ad, standard=False, models=MODELS, **kw)
        print(f"     {game}, {tag}: " + "; ".join("%+.1f %s" % (r[m][0] + stock(87, m) - stock(65, m), r[m][2]) for m in r) + " | " + ", ".join("%d" % ceil(r[m][1] - 0.05) for m in r))
print("   other counts: small scales on ML-DSA-44; more set-ups; other sources of pair keys")
for Ad, game in GAMES:
    print(f"     {game}, ML-DSA-87, {FEW}: " + text(row(87, FIVE, FEW, Ad)))
for Ad, game in GAMES[::2]:
    for links in ("as specified", "relays", "lasting relays", "by hand"):
        print(f"     {game}, ML-DSA-87, {links}, 2^10, 2^20 and 2^30 set-ups: " + " || ".join(text(row(87, FIVE, links, Ad, over={"S": S})) for S in (10, 20, 30)))
a, b = row(87, FIVE, standard=False), row(87, FIVE, standard=False, over={"S": 20})
print("     levels on ML-DSA-87 at one set-up as specified and at 2^20, static: " + "; ".join("%.1f to %.1f" % (a[m][0] + stock(87, m), b[m][0] + stock(87, m)) for m in a))
for Ad, game in GAMES[::2]:
    print(f"     {game}, ML-DSA-44, k < 64: " + text(row(44, TWO, Ad=Ad, col="44, k < 64")))
    print(f"     {game}, ML-DSA-44, 2^16 set-ups: " + text(row(44, TWO, Ad=Ad, over={"S": 16})))
    print(f"     {game}, ML-DSA-87, by hand, 2^16 set-ups: " + text(row(87, FIVE, "by hand", Ad, over={"S": 16})))
    print(f"     {game}, ML-DSA-87, signed: " + text(row(87, FIVE, "signed relays, all keys" if Ad else "signed relays", Ad)))

print("7. Streams from AES: the same cells, and the most that a margin moves")
for aes, forms in (("whitened", FORMS), ("plain", (FORMS[0], FORMS[5]))):
    for Ad, game in GAMES:
        for s, p, links in forms:
            a, b = row(s, p, links, Ad), row(s, p, links, Ad, aes)
            print(f"     {aes}, {game}, ML-DSA-{s}, {links}: " + text(b) + " | %.2f" % max(a[m][0] - b[m][0] for m in b))
print("   by the form of streams, static, ending in the two lattice problems: Keccak, whitened, plain")
for s, p, links in (FORMS[0], FORMS[5], FORMS[4]):
    print(f"     ML-DSA-{s}, {links}: " + " || ".join(text(row(s, p, links, 0, aes, standard=False)) for aes in (None, "whitened", "plain")))
print("     plain AES on ML-DSA-87, set-up as specified, beside a stock ML-DSA-65 key in gates: %+.1f" % (row(87, FIVE, aes="plain", standard=False)["gates"][0] + stock(87, "gates") - stock(65, "gates")))
big = dict(col="87, long", cell=dict(T=13, N=25, f=12))
print("     13 of 25 with 12 corrupt, ML-DSA-87, by hand, no guess: Keccak, whitened: " + " || ".join(text(row(87, FIVE, "by hand", 1, aes, **big)) for aes in (None, "whitened")))

print("8. ML-DSA-87, static, ending in the two lattice problems: core; rough; gates; depth 2^40; depth 2^64")
full = lambda p, links="as specified", **kw: row(87, p, links, standard=False, models=MODELS, **kw)
print("   bits lost if sizes are those of the middle column: strings for all pairs | the same with honest calls left out of the level | set-up as specified")
for tag, kw in MIXES:
    print(f"     {tag}: " + " | ".join(", ".join("%.1f" % (a[m][0] - b[m][0]) for m in a) for a, b in
          ((full(FIVE, links, **o), full(replace(FIVE, **kw), links, **o)) for links, o in (("by hand", {}), ("by hand", dict(honest_in_level=False)), ("as specified", {})))))
print("   by the source of pair keys, and the most by which a cell differs from that of Frazil in part 3 of sets_machinery_levels.out")
best = lambda a, b: {m: max(a[m], b[m]) for m in a}
FRAZIL = (("sizes and set-up as specified", full(TODAY), "-7.4 -12.6 -13.9 -11.3 -9.4"), ("set-up as specified", full(FIVE), "-7.3 -12.6 -13.9 -9.6 -8.9"),
          ("the same, basic game", full(FIVE, basic=True), "-6.2 -11.4 -12.7 -8.5 -7.8"), ("relays", full(FIVE, "relays"), "-3.1 -8.0 -9.3 -6.0 -5.1"),
          ("relays, basic game", full(FIVE, "relays", basic=True), "-2.7 -7.4 -8.7 -5.5 -4.5"),
          ("relays, signed ciphertexts", best(full(FIVE, "signed relays"), full(FIVE, "signed relays, all keys")), "-3.1 -7.3 -8.4 -5.3 -4.2"),
          ("relays, long-term ciphertexts", full(FIVE, "lasting relays"), "-2.4 -7.0 -8.3 -5.2 -4.2"), ("the same, basic game", full(FIVE, "lasting relays", basic=True), "-2.0 -6.5 -7.8 -4.8 -3.7"),
          ("relays and a second scheme", full(FIVE, "relays", kem_as="key-256"), "-1.5 -0.8 -1.1 -5.4 -5.1"), ("strings for all pairs", full(FIVE, "by hand"), "-0.7 -0.8 -0.8 +0.8 +0.9"))
gaps = [max(abs(r[m][0] - float(x)) for m, x in zip(r, w.split())) for _, r, w in FRAZIL]
for (tag, r, _), gap in zip(FRAZIL, gaps):
    print(f"     {tag}: " + text(r) + " | %.2f" % gap)
check("the rows with ML-KEM and large sizes lie within 0.5 bit of those of Frazil", max(gaps[1:8]) < 0.5)
raise SystemExit(1 if bad else 0)
