"""Frazil on ML-DSA-44 and ML-DSA-87 under adaptive corruption and quantum queries (proofs/other-sets-frazil-adaptive.md).

Run: python3 sets_frazil_adaptive.py      (about a minute)
Constants of the core, loads of tables, counts for streams from a cipher, and margins beside one stock key, by the method of security/margins.md.
"""
from dataclasses import replace
from fractions import Fraction as Fr
from math import ceil, comb, e, lgamma, log, log2, prod, sqrt

from _sets_margins import MODELS, PRICERS, carry, entry, mg, stock
from _sets_profile import FIVE, FIVE_RUNS, Q, TODAY, TWO

P, bad = 60392640 * Q + 1, []
def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text, flush=True)
    bad.extend([] if ok else [text])


#       k, l, eta, tau, filter, bytes of c~, h, eps_4, W_0^2, W_1, mean mass, cap on the mass, matrix, noise, factor of key generation, draws
SETS = {44: (4, 4, 2, 39, 790, 32, 9.0, 213, 4720, 713, 683, 440, 273, 89.1, 1.0016, 21504),
        65: (6, 5, 4, 49, 1250, 48, 10.9, 320, 7450, 896, 880, 640, 217, 88.4, 1.0018, 32256),
        87: (8, 7, 2, 60, 1880, 64, 10.9, 320, 11180, 1099, 1291, 1000, 290, 88.0, 1.0016, 44032)}
#       Table 2 of the static file: n, t_1, t_2, order, p_0, N - 1, Xi, mean of Xi, lack, test, far end, advantages, printed losses
#       On ML-DSA-65 only n, t_1 and t_2 serve: the largest of the specification's rows, for its streams
ROWS = {(44, 0): (16, 51, 58, 256, 0.672, 48.1, 59.7, 60.2, 67.9, 43.1, 177, (128, 150), (0.85, 0.94)),
        (44, 1): (16, 47, 56, 320, 0.671, 52.3, 58.5, 59.4, 67.9, 41.9, 162, (128, 150), (0.83, 0.90)),
        (87, 0): (17, 40, 63, 384, 0.658, 46.3, 58.8, 59.45, 69.2, 42.2, 339, (192, 256), (0.80, 0.96)),
        (87, 1): (17, 40, 63, 384, 0.658, 46.3, 58.8, 59.45, 69.2, 40.9, 163, (192, 256), (0.80, 0.96)),
        (65, 0): (18, 48, 59, 256, 0.589, 49.1, 61.5, 62.0, 67.8, 41.2, 700, (128, 192), (0.70, 0.95)),
        (65, 1): (18, 48, 59, 256, 0.589, 49.1, 61.5, 62.0, 67.8, 39.9, 370, (128, 192), (0.70, 0.95))}
GROUPS = ((4, 1), (7, 2), (10, 3), (13, 4), (17, 8), (25, 8), (25, 12))
COLUMNS = ((44, TWO), (44, TODAY), (65, TODAY), (87, FIVE), (87, FIVE_RUNS))
LEFT = (("both fields of bits", dict(ell=256, ell_ring=256)), ("other check fields", dict(field_bits=252)), ("stored keys", dict(key=32)), ("hidden strings", dict(secret=32)), ("digests", dict(digest=64)),
        ("all", {a: getattr(TODAY, a) for a in ("ell", "ell_ring", "field_bits", "link_bits", "key", "secret", "digest")}))
MIXES = tuple((87, replace(FIVE, name="five but " + tag, **kw)) for tag, kw in LEFT) + ((87, TODAY),)      # one size, or all, as specified

print("1. The challenge, the matrix and the draws")
SHORT = {}
for s, (k, l, eta, tau, cap, ct, h, e4, W0, W1, mean, most, good, noise, kap, draws) in SETS.items():
    share, keys = 1 - 127 * tau * (tau - 1) / 255 / cap, 256 * (k + l) * log2(2 * eta + 1)
    moved = lambda bits: -min(r[6] for (a, _), r in ROWS.items() if a == s) + log2(2 / 0.0599) + log2(bits * log(2) / 2) / 2 - 4 * ct
    if s != 65:
        check(f"ML-DSA-{s}: a share of {share:.3f} or more is admitted; the mean moves by 2^{moved(324):.1f} for one key and by 2^{moved(324 + keys):.1f} for all 2^{keys:.0f} keys", share > 0.06 and moved(324 + keys) < -175)
    state = [Fr(1)] + [Fr(0)] * tau      # the signs that are placed so far, over the 248 bytes after the sign bits
    for _ in range(248):
        new = [Fr(0)] * (tau + 1)
        for i, x in enumerate(state):
            hit = Fr(257 - tau + i, 256) if i < tau else Fr(0)
            new[i] += x * (1 - hit)
            if i < tau:
                new[i + 1] += x * hit
        state = new
    short = 1 - state[tau]
    SHORT[s] = log2(short.numerator) - log2(short.denominator)
    each = 25 * (2 * 256 * (k + l) + draws) + 2**10
    check(f"ML-DSA-{s}: 256 bytes give fewer than {tau} signs with 2^{SHORT[s]:.1f}; a mass over 2^-{most} has chance 2^{most - mean}; a point has 2^{13 - most}; 2^{log2(each):.2f} exact draws for an attempt",
          SHORT[s] < {44: -500, 65: -420, 87: -330}[s] and each < 2**21 and 65 + log2(each) - 406 <= -320)
check("the mean mass of a point lies under that of the coin in each column and mix", all(13 - SETS[s][10] < -2 * p.ell for s, p in COLUMNS + MIXES))
check("a move of 26 bits does not wrap among 25 holders", comb(25, 12) * (2**26 - 1) + 4 < P)

print("2. Bits lost on key-only forgery, from real messages: static; adaptive for N, f")
def step(s, two, a=None):
    n, t1, t2, order, p0, norm, xi, bar, lack, test, far = ROWS[s, two][:11]
    eps = 2**-test + 2**-norm + 2 * 2**-lack + 2**-100
    return 2**65 * 1.01 * p0 * (2 * (2**-bar + 2**-175) / order + 2**-lack + order * eps**2 * (1 + p0 / (2 * (1 - p0)))) / log(2)
for (s, two), r in ROWS.items():
    if s == 65:
        continue
    extra = log2(SETS[s][14]) + 2**65 * 25 * 2 ** -SETS[s][13] / log(2) + 3 * 2**65 * 2**-109 / log(2)
    for lam, printed in zip(r[11], r[12]):
        static = step(s, two) + lam / r[3] + extra
        check(f"ML-DSA-{s}, {'two' if two else 'three'} rounds, at 2^-{lam}: {static:.3f}; " + "; ".join("%d, %d: %.3f" % (N, f, static + log2(comb(N, f)) / r[3]) for N, f in GROUPS),
              static <= {128: 0.85, 150: 0.94, 192: 0.80, 256: 0.97}[lam] and static <= printed + 0.004 and log2(comb(25, 8)) / r[3] < 0.08 and log2(comb(25, 12)) / r[3] < 0.09)
print("     the guess on all terms: " + "; ".join("%d, %d: %.1f" % (N, f, log2(sum(comb(N, j) for j in range(f + 1)))) for N, f in GROUPS))

print("3. Lengths and loads at each column and mix")
for s, p in COLUMNS + MIXES:
    b, d, e4 = min(p.ell, 8 * p.secret), 8 * p.digest, SETS[s][7]
    least = min(p.ell, 8 * p.secret, p.degree(P) * log2(P), *(p.label_digits(x) * log2(x) for x in (31, 37, 41, 43, 47, 53, 59, 101, 211)))
    call = log2(14 * (2.0**-p.ell + 2.0**-p.ell_ring + 2.0 ** (-p.degree(Q) * log2(Q)) + 2.0 ** (-p.degree(P) * log2(P))))
    names = d - lgamma(257) / log(2)      # 2^8 values under one name
    keyed = 2**34 * (log2(comb(25, 12) * e) - 34) + 2**36 + d      # one key for 2^34 pairs of a set and a name, for some list of 2^36 bits
    equal = d - 450 - 8 + log2(18 * log(2) - 1)      # log2 of the exponent for a share over 2^-450 of values with two equal keys
    listed, tail = 125 + 34 + 8 - d, d - e4 - 42 + log2(1.9 * log(1.9 / 0.7) - 1.2)
    first, second = d - e4 - 8 + log2(log(1 / 0.7) - 0.3), d - e4 - 42 + log2(1.9 * log(1.9) - 0.9)      # on the cipher: touched sets over F, then pages
    check(f"ML-DSA-{s}, {p.name}: b_0 = {b}, least short value {least:.1f} bits, {p.label_digits(31)} residues; check 2^{call:.1f}; names 2^{names:.0f}; equal keys exp(-2^{equal:.0f}); listed keys 2^{listed}; bad values exp(-2^{tail:.1f}), on the cipher exp(-2^{first:.1f}) and exp(-2^{second:.1f})",
          least >= b and names < -1000 and keyed < -1000 and 2 * log2(comb(25, 12)) - d < -450 - 17 and equal > 40 and 2.0**listed + 2.0**-450 < 0.1 * 2.0**-e4 and tail > 149 and first > 179 and second > 148 and comb(25, 12) * 8 * p.key < 2**35)

lchoose = lambda n, j: (lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1)) / log(2)
def eps4(s, n0, two, ldelta):
    """The sum over touched sets of proofs/frazil-streams.md, for 2^19 items, at the constants of the set."""
    h, W0, W1 = SETS[s][6], SETS[s][8], SETS[s][9]
    m0 = prod((31, 37, 41, 43, 47) if n0 < 2**15 else (41, 43, 47, 53, 59))
    r = (2.0**-22 + two * W1 / m0) / sqrt(2.0**-44 + two * W0 / m0**2)
    n, t, terms = n0 - 1, (h - 0.001) * sqrt(n0), []
    for j in range(n + 1):
        left = t - j * r
        if left <= 0:      # later terms fall by half or more
            terms.append(lchoose(n, j) + j * ldelta + 1)
            break
        if (n - j) * r >= left:
            terms.append(lchoose(n, j) + j * ldelta - 2 * left**2 / (n - j) / log(2))
    big = max(terms, default=-9999)
    return big + log2(sum(2.0 ** (x - big) for x in terms) or 1) + 20
SEEDS = sorted({comb(N, f) for N in range(3, 26) for f in range(1, (N - 1) // 2 + 1)})
for s in SETS:
    worst = max(eps4(s, n0, two, min(83 + log2(n0), 100) - 256) for n0 in SEEDS for two in (0, 1))
    check(f"ML-DSA-{s}: with min(2^83 n_0, 2^100) streams, a value is bad with 2^{worst:.2f} at most, on {len(SEEDS)} counts of seeds", worst < log2(0.7) - SETS[s][7])
check("four streams for each seed at 2^64 names for each of 25 callers admit 2^7 set-ups", all(2 + 64 + log2(25) + 7 + log2(n0) <= min(83 + log2(n0), 100) for n0 in SEEDS))
check("control: at 2^-60 for a touched set the bound fails among four holders in two rounds", eps4(87, 4, 1, -60) > -320)

print("4. Streams at the caps of the specification: strings, spares, blocks under one seed for a name")
products, number = lambda w: 2**w - 1 - w, lambda m: 2 if m <= 16 else 4
def blocks(s, p, two, N, f, slots, attempts, kits, coins, short):
    """source, mask, blind and pieces, with the pieces behind known errors left in; short circuits are counted at their largest"""
    k, l = SETS[s][:2]
    n, t1, t2 = ROWS[s, two][:3]
    eK, eP, K = ceil(p.ell / 128), p.degree(P) // 2, ceil(p.label_digits(31) / 2)
    source = mask = 0
    for lanes, w, t in ((256 * l, 4, t1), (256 * k, 5, t2)):
        source += lanes * (w + t + 8 * (sum(number(n - 1 - i) for i in range(w)) + number(n - 1 - w)))
        mask += lanes * ((products(w + 1) if short else products(w - 1)) + t + w)
    source, mask, kits = attempts * source / 128, attempts * mask / 128, attempts if two else kits
    cells, digits = (32, ((4, 27), (4, 31), (4, 35), (5, 40))) if two else (128, ((4, 27), (5, 32), (5, 37)))
    g = cells.bit_length() - 1
    for i in range(slots):
        here = (kits + slots - 1 - i) // slots
        source += 22 * 4 * 2 * here / 16 + (sum(w + t for w, t in digits) + g + 44) * ceil(here / 64) / 2 + 8
        mask += (sum(products(w) + t for w, t in digits) + 2 * products(g) + 44 + 2 * cells) * ceil(here / 64) / 2 + 8
    ring, folds = eK + p.ell_ring // 4 + ceil(p.degree(Q) / 4) + eP, N <= 3 * f
    mask += folds * (8 * 14 + slots) * ring
    pieces = attempts * (64 * l + (256 + K * (f + 1) if two else 64)) + kits * (1 + (2 * eK if two else 2 * eK + 2 * eP) * N) + coins * (2 + 3 * N) * eK + two * K * N
    return [ceil(x) for x in (source, mask, (slots + 1 if folds else 1) * ring * N, pieces)]
refused = {"q": 8191 / 2**23, **{m: 1 - m * ((2**64 - 1) // m) / 2**64 for m in (P, 31 * 37 * 41 * 43 * 47, 41 * 43 * 47 * 53 * 59)}}
SIGMA = {}
for s, p in COLUMNS + MIXES:
    l, dP, K = SETS[s][1], p.degree(P), p.label_digits(31)
    four, eight = 128 * 256 * l, max(128 * (256 + 2 + 13 * K) + 25 * K, 512 * (2 + 2 * dP * 25))
    spares = (2 * four * refused["q"] + 480) + 2 * 8 * (2 * eight * max(x for m, x in refused.items() if m != "q") + 256)
    item = max(256 * l + 256 + 13 * K, 2 + 2 * dP * 25) + 2 + 25 * K + 10 * 25 * (dP + p.degree(Q))
    run = 5 * 256 * sum(SETS[s][:2]) + 2000 + 8 * 14 * (dP + p.degree(Q)) + 2 * 25 * (dP + p.degree(Q))
    sigma = lambda b: 1.01 * sum((x + spares) ** 2 for x in b) / 2**129
    usual = max(sigma(blocks(s, p, two, 25, 8, 9, 36, 128, 20, 0)) for two in (0, 1))
    every = [blocks(s, p, two, N, f, kap, 128, 512, 128, 1) for two in (0, 1) for N, f, kap in ((25, 8, 9), (25, 12, 1), (3, 1, 1), (17, 8, 1))]
    SIGMA[s, p.name] = (64 + log2(usual), 64 + log2(max(map(sigma, every))))
    check(f"ML-DSA-{s}, {p.name}: {four:,} and {eight:,} strings, {spares:,.0f} spare blocks; {item:,} strings for an item with its batch, {run:,} for a key; at most {max(map(max, every)):,} blocks; "
          "sigma 2^%.1f for 2^64 batches of 36 among 25, 2^%.1f for the largest" % SIGMA[s, p.name],
          max(four, eight) < 2**19 and item < 2**14 and run < 2**15 and max(map(max, every)) + spares < 2**21 and 64 * l + 256 + 13 * ceil(K / 2) <= 4352)
check("17 strings of eight bytes or 33 of four are all refused with under 2^-265", max(17 * log2(x) for m, x in refused.items() if m != "q") < -265 and 33 * log2(refused["q"]) < -265)
print("     under all seeds among 25 with 8 corrupt, in bits: " + "; ".join("ML-DSA-%d, %s: %.3f and %.2f" % (s, c, 2**a * comb(25, 8) / log(2), 2**b * comb(25, 8) / log(2)) for (s, c), (a, b) in list(SIGMA.items())[:5]))


def core_of(s, two):
    n, t1, t2, order, p0, norm, xi, bar, lack, test, far = ROWS[s, two][:11]
    e4, mean, most, good, noise, kap = (SETS[s][i] for i in (7, 10, 11, 12, 13, 14))
    return far, {"let": {"p0": str(p0), "lack": f"2**-{lack}", "ep": f"2**-{test} + 2**-{norm} + 2*lack + 2**-100", "kap": f"log2({kap})", "Ln": f"2**Qa*M*2**-{noise}/ln(2)"},
                 "renyi_fn": f"2**Qa*1.01*p0*(2*(2**-{bar} + 2**-175)/a + lack + a*ep**2*(1 + p0/(2*(1 - p0))))/ln(2)*a/(a - 1) + (log2(binom(N, f))/(a - 1) if Ad == 1 else 0)",
                 "renyi_range": [order, order], "numbers": [("319", str(e4 - 1))],
                 "stat": {"matrix does not": f"log2(2**-{good} + 2**-{mean - most} + 2**-318)"}}


def proved(d, s, p, links, own_core):
    """The terms of the theorems, where the entry as carried to this column lacks them. Counts of the entry that are larger stay."""
    k, m, dg, b, quantum, guess = 8 * p.key, 8 * p.mac, 8 * p.digest, min(p.ell, 8 * p.secret), d["model"] == "QROM", {"guess": "gs"}
    inside = {"keygen": "Gc + kap", "samplers": "Ln", "guess": "gs"}
    let = {"nall": "S + log2(N*(N - 1))", "pairs": "log2(binom(N, 2))", **d["let"]}
    if quantum:
        let.update(N1="log2(2**nall + N*2**G)", N2="log2(2*2**S*binom(N, f) + 2**G*(binom(N, 2) + N))", lm="S" if dg > 512 else "0", hcF=let["hcF"].replace("- 512", f"- {dg}"),
                   sh=f"log2(2 if not two else (f + 1)*(2 if late and turn else 1) if late or turn else 2) - {b}", dL=f"512 if two else {dg}",
                   om=f"Qa + log2(2**-{2 * p.ell} + 2**(13 - {SETS[s][11]}))")
    d["let"] = let
    locks = iter(("2 + D + Qh + log2(2**sh + 2**(nh - dL))", "1 + 2*nh + s - dL", "s + nh - dL"))
    for h in d["hash"]:
        short = h.get("short")
        if short == "search on fresh seeds":
            h["log2"] = h["log2"].replace("S + log2(N*(N - 1))", "log2(3) + nall")
        if short == "search on private seeds":
            h["log2"] = h["log2"].replace(f"2**-{dg}", "2**-512")
        if short in ("search on relayed values", "search on strings", "state of a sponge"):
            h["under"] = guess
        if quantum and short == "search on locks":
            h["log2"] = next(locks)
        if quantum and short == "search on set challenges":
            h["log2"] = "1 + s + om"
    for h in d["stat"]:
        why = h.get("why", "")
        if "Join or of the verdict" in why:
            h["log2"] = f"Nb + log2(2*M) + log2(2**-{m} + 2**-min({p.ell}, {p.ell_ring}, {p.degree(Q)}*lq, {p.degree(P)}*lP))"
        if "searches for keys and seeds" in why:
            h["log2"] = h["log2"].replace(str(dg), "512")
        if "a showing meets a shut value" in why:
            h["log2"] = "log2(2**(nh + sh) + 3*2**(2*nh - dL))"
        if "root for shut values" in why:
            h["log2"] = "1 + 3*nh - dL"
        if "a coin taken as a reply" in why:
            h["log2"] = "log2(2**known + 2**(2 + nh + om)" + ("" if own_core else " + 2**(Qa - 370)") + ")"
        if "root for fresh values" in why:
            h["log2"] = "1 + nh + om"
    if quantum and links == "as specified":      # x_K counts the keys that honest ends form, also toward corrupt holders, so it keeps N in the basic game
        for h in d["hash"] + d["stat"]:
            h["log2"] = h["log2"].replace("3 + 2*nct + ", "3 + 2*nall + ")
    if quantum and "relays" in links:      # the named form of Theorem K1
        for h in d["hash"] + d["stat"]:
            h["log2"] = h["log2"].replace("(5 + u2 + nct) if late", "(log2(144) + u2) if late").replace("nct + Th - 255", "Th - 252")
    for t in d["terms"]:
        if t["role"] == "machinery" and "why" not in t:
            t["loss"] = {**t["loss"], **guess}
    if "relays" in links and not quantum:      # digests of lists collide; under adaptive corruption honest calls meet a random secret
        d["hash"].append({"log2": f"2*Qx - {dg}", "under": guess, "short": "digests of lists"})
        d["stat"].append({"log2": f"log2(2**(2*own - {dg}) + (2**(own + nall - 256)/(N - f - 1) if Ad == 1 else 0) + 2**(own + 2 - {k}))", "under": guess})
    d["stat"] = [h for h in d["stat"] if "all its spares" not in h.get("why", "")]      # the count below takes its place
    d["stat"] += [{"log2": f"log2({4 if 'relays' in links else 3}) + nall - {m}", "under": guess}, {"log2": f"4 + Qa + ({SHORT[s]:.1f})", "under": inside},
                  {"log2": "log2(2**(14 + QS) + 2**(15 + G)) - 265 + (log2(binom(N, f)) if Ad == 1 else 0)", "under": guess}]
    if not quantum:      # pages, hashed salts and coins
        d["hash"].append({"log2": f"log2(5) + Q2 - {dg}", "under": guess, "short": "pages and salts"})
        d["stat"].append({"log2": f"log2(5) + 2*own - {dg}", "under": guess})
        return d
    shown, late = lambda x: f"({x}) if Ad else -999", lambda x: f"({x}) if late else -999"
    salts = [{"log2": f"log2(2**Col + 2**(2*nh - {dg}) + 2**(nh + Th - {dg}))"}, {"log2": f"nh + Th - {dg}", "under": guess}, {"log2": shown(f"2 + D + Qh + Ns - {dg}"), "root": True},
             {"log2": shown(f"s + Ns - {dg}"), "root": True}, {"log2": shown(f"log2(2**nh + 2**s + 2**Ns) + Ns - {dg}")}]
    seeds = [{"log2": late("2 + D + Qh + Nsig - 512"), "root": True}, {"log2": late("s + Nsig - 512"), "root": True}, {"log2": late("log2(2**nh + 2**s + 2**Nsig) + Nsig - 512")}]
    d["hash"] += [{**h, "short": "hashed salts and pages"} for h in salts] + [{**h, "short": "private seeds of 64 bytes"} for h in seeds]
    d["stat"] += [dict(h) for h in salts[:2] + salts[3:] + seeds[1:]]
    for mm, nw in [(2, "nall")] * 2 if "relays" in links else [(1, "pairs")] if links == "by hand" else []:      # strings that get their cells at the draw
        d["hash"] += [{"log2": late(f"2 + log2({mm}) + u2k"), "root": True, "short": "hidden strings"}, {"log2": late(f"s + {nw} - {k}"), "root": True, "short": "hidden strings"},
                      {"log2": late(f"s + {nw} - {k}"), "short": "hidden strings"}]
        d["stat"] += [{"log2": late(f"nh + {nw} - {k}"), "root": True}, {"log2": late(f"log2({mm}*2**nh + 2**(nh + {nw}) + 2**(2*{nw} - 1)) - {k}")}]
    return d


def cipher(d, white, more=0):
    """Four streams for a name, under one hidden seed or, with no guess of the set, under all; 2^31 numbers each; 2^more times 2^Nb names; repeats are a factor, which row() takes."""
    quantum = d["model"] == "QROM"
    d["let"].update(nk=f"2 + Nb + {more} + (log2(binom(N, f)) if Ad == 1 else 0)", nE=f"2 + Nb + {more} + 31 + log2(binom(N, f))")
    d["stat"] = [h for h in d["stat"] if "no repeated block" not in h.get("why", "")]
    d["terms"] = [t for t in d["terms"] if t["instance"] != "aes-256"]
    d["hash"] = [h for h in d["hash"] if h.get("short") != "search on whitened streams"]
    if white:
        d["hash"].append({"log2": ("2 + D + " if quantum else "3 + ") + "Qh + nk + 31 - 383", "under": {"guess": "gs"}, "root": quantum, "short": "search on whitened streams"})
        d["stat"].append({"log2": "log2(2**(nE + nk + 31 - 383) + 2**(own + nk + 31 - 383) + 2**(2*(nk + 31) - 383) + 2**(nk - 450))", "under": {"guess": "gs"}})
        d["stat"].append({"log2": "nk - 350 if Ad == 1 else -999", "under": {"keygen": "Gc + kap"}, "under_renyi": True})
    else:
        d["terms"].append({"instance": "aes-256", "role": "machinery", "loss": {"hybrid": "nk", "guess": "gs"}})
        d["stat"].append({"log2": "2*nk - 256 if Ad == 1 else nk - 450", "under": {"guess": "gs"}})
    return d


def row(s, p, two=0, links="as specified", Ad=0, aes=None, standard=True, over=None, models=MODELS[2:], base=False, caps=False, **kw):
    """base: the rows of the specification on ML-DSA-65, with the core of its entry. caps: 2^64 names of the largest body at each of 25 callers."""
    far, core = core_of(s, two)
    o, out = {"Ad": Ad, **({} if base else {"far": -far}), **(over or {})}, {}
    more = log2(25) if caps else 0
    factor = 2 ** (SIGMA[s, p.name][int(caps)] + more) * (comb(25, 8) if Ad == 1 else 1) / log(2) if aes else 0
    for kind in ("ROM", "QROM"):
        if aes == "plain" and kind == "QROM" and Ad == 1:
            continue
        d = proved(carry(entry("frazil", kind, T=17, N=25, f=8, two=two), s, p, links=links, core=None if base else core, standard=standard, **kw), s, p, links, not base)
        d = cipher(d, aes == "whitened", more) if aes else d
        for m in models:
            if PRICERS[m].m.quantum == (kind == "QROM"):
                level, _, binds, _ = PRICERS[m].level(d, {a: x for a, x in o.items() if a != "turn" or kind == "QROM"})
                out[m] = (level - factor - stock(s, m), PRICERS[m].online(d, {a: x for a, x in o.items() if a != "turn" or kind == "QROM"}) + factor, binds)
    return out


text = lambda r: "; ".join("%+.1f" % r[m][0] for m in r) + " | " + ", ".join("%d" % ceil(r[m][1] - 0.05) for m in r)
FORMS = ((44, TWO, "as specified"), (87, FIVE, "as specified"), (87, FIVE, "relays"), (87, FIVE, "lasting relays"), (87, FIVE, "by hand"))
GAMES, ROUNDS = ((0, "static"), (2, "the guess"), (1, "no guess")), ("three rounds", "two rounds")

print("5. Controls")
for (s, p, links), w in zip(FORMS, ("-0.6 -0.6 -0.6", "-13.9 -9.6 -8.9", "-9.3 -6.0 -5.2", "-8.3 -5.3 -4.3", "-0.8 -1.4 -1.4")):
    r = row(s, p, 0, links)
    check(f"static, three rounds, ML-DSA-{s}, {links}: the row of sets_machinery_levels.out is {w}; here " + text(r), all(abs(float(x) - r[m][0]) < 0.1 for x, m in zip(w.split(), r)))
own = {m: x["margin"] for kind in ("ROM", "QROM") for m, x in mg.row(entry("frazil-87", kind, T=17, two=0), PRICERS, None, False).items()}
mine = row(87, FIVE, standard=False)
check("beside a stock ML-DSA-65 key the entry of the margins gives " + " ".join("%+.1f" % own[m] for m in mine) + ", and these terms " + " ".join("%+.1f" % (mine[m][0] + stock(87, m) - stock(65, m)) for m in mine),
      all(abs(own[m] - mine[m][0] - stock(87, m) + stock(65, m)) < 0.1 for m in mine))
check("control: hidden strings of 20 bytes bind on ML-DSA-44 at depth 2^64", row(44, replace(TWO, secret=20), 1)["q64"][0] < -4)

print("6. Margins at 17 of 25 with 8 corrupt, a turn that requests name: gates; depth 2^40; depth 2^64 | online errors")
for standard, tag in ((True, "to the standard's own game"), (False, "ending in the two lattice problems")):
    print("   " + tag)
    for two in (0, 1):
        for Ad, game in GAMES:
            for s, p, links in FORMS:
                print(f"     {ROUNDS[two]}, {game}, ML-DSA-{s}, {links}: " + text(row(s, p, two, links, Ad, standard=standard)))
gap = [row(s, p, two, links)[m][0] - row(s, p, two, links, 2)[m][0] for s, p, links in FORMS for two in (0, 1) for m in MODELS[2:]]
check("the guess lowers each static cell by %.2f to %.2f bits" % (min(gap), max(gap)), 20.6 < min(gap) and max(gap) < 20.85)
print("   ML-DSA-87 beside a stock ML-DSA-65 key, three rounds: margin and the term that binds")
for links, standard in (("as specified", False), ("by hand", False), ("by hand", True)):
    for Ad, game in GAMES:
        r = row(87, FIVE, 0, links, Ad, standard=standard, models=MODELS)
        print(f"     {links}, {'standard' if standard else 'lattice'}, {game}: " + "; ".join("%+.1f %s" % (r[m][0] + stock(87, m) - stock(65, m), r[m][2]) for m in r) + " | " + ", ".join("%d" % ceil(r[m][1] - 0.05) for m in r))
r = row(87, FIVE, 0, standard=False, over={"S": 20})
print("     2^20 set-ups, levels: " + "; ".join("%.1f to %.1f" % (mine[m][0] + stock(87, m), r[m][0] + stock(87, m)) for m in r) + " | " + ", ".join("%d" % ceil(r[m][1] - 0.05) for m in r))
print("   other counts")
for Ad, game in GAMES[::2]:
    for two in (0, 1):
        print(f"     {game}, {ROUNDS[two]}, ML-DSA-44, 2^16 set-ups: " + text(row(44, TWO, two, Ad=Ad, over={"S": 16})))
        a, b = row(44, TODAY, two, Ad=Ad, standard=False, models=MODELS), row(44, TWO, two, Ad=Ad, standard=False, models=MODELS)
        print(f"     {game}, {ROUNDS[two]}, ML-DSA-44, the lean column against the middle one: " + ", ".join("%.3f" % (a[m][0] - b[m][0]) for m in a))
    a, b = (row(87, FIVE, 1, "by hand", Ad, standard=False, over={"turn": x}) for x in (0, 1))
    print(f"     {game}, two rounds, ML-DSA-87, by hand, the price of a named turn: " + ", ".join("%.3f" % (a[m][0] - b[m][0]) for m in a))

print("7. ML-DSA-87, three rounds, static, by the source of pair keys, ending in the two lattice problems: core; rough; gates; depth 2^40; depth 2^64")
for tag, p, kw in (("sizes and set-up as specified", TODAY, {}), ("set-up as specified", FIVE, {}), ("the same, basic game", FIVE, dict(basic=True)), ("relays", FIVE, dict(links="relays")),
                   ("relays, basic game", FIVE, dict(links="relays", basic=True)), ("signed, one key", FIVE, dict(links="signed relays")), ("signed, all keys", FIVE, dict(links="signed relays, all keys")),
                   ("long-term ciphertexts", FIVE, dict(links="lasting relays")), ("the same, basic game", FIVE, dict(links="lasting relays", basic=True)),
                   ("relays and a second scheme", FIVE, dict(links="relays", kem_as="key-256")), ("by hand", FIVE, dict(links="by hand"))):
    print(f"     {tag}: " + text(row(87, p, standard=False, models=MODELS, **kw)))
print("   bits lost with keys by hand if one size stays as specified: three rounds | two rounds | two rounds with a fixed turn")
for tag, kw in LEFT:
    cells = []
    for two, turn in ((0, 1), (1, 1), (1, 0)):
        a, b = (row(87, x, two, "by hand", standard=False, models=MODELS, over={"turn": turn}) for x in (FIVE, replace(FIVE, **kw)))
        cells.append(", ".join("%.1f" % (a[m][0] - b[m][0]) for m in a))
    print(f"     {tag}: " + " | ".join(cells))

a, b = (row(87, x, 1, "by hand", standard=False, honest_in_level=False) for x in (FIVE, replace(FIVE, ell=256, ell_ring=256)))
print("     both fields of bits, two rounds, with honest calls left out of the terms of the entry: " + ", ".join("%.1f" % (a[m][0] - b[m][0]) for m in a))

print("8. Streams from AES: cells, and the most that a margin moves; 2^64 batches of 36 over all callers || 2^64 of the largest at each of 25")
MOVED = {}
for standard, tag in ((True, "to the standard's own game"), (False, "ending in the two lattice problems")):
    print("   " + tag)
    for aes, forms in (("whitened", FORMS), ("plain", FORMS[:1])):
        for two in (0, 1):
            for Ad, game in GAMES:
                for s, p, links in forms:
                    a, cells = row(s, p, two, links, Ad, standard=standard), []
                    for caps in (False, True):
                        b = row(s, p, two, links, Ad, aes, standard=standard, caps=caps)
                        most = max(a[m][0] - b[m][0] for m in b)
                        MOVED[standard, aes, Ad == 1, caps] = max(MOVED.get((standard, aes, Ad == 1, caps), 0), most)
                        cells.append(text(b) + " | %.2f" % most)
                    if standard or links == "by hand":
                        print(f"     {aes}, {ROUNDS[two]}, {game}, ML-DSA-{s}, {links}: " + " || ".join(cells))
print("   the most: " + "; ".join("%s, %s, %s, %s: %.3f" % ("standard" if a else "lattice", b, "no guess" if c else "static or guess", "caps" if d else "36", x) for (a, b, c, d), x in sorted(MOVED.items())))
check("static cells and those of the guess move by under 0.05 bit at both counts", max(x for k, x in MOVED.items() if not k[2]) < 0.05)
check("with no guess, at the first count: under 0.05 bit in the standard's game and under 0.11 in the lattice problems", max(MOVED[True, a, True, False] for a in ("whitened", "plain")) < 0.05 and MOVED[False, "whitened", True, False] < 0.11)
print("   ML-DSA-65 as specified, ending in the two lattice problems: Keccak || whitened || whitened at the caps")
for two in (0, 1):
    for Ad, game in GAMES:
        print(f"     {ROUNDS[two]}, {game}: " + " || ".join(text(row(65, TODAY, two, Ad=Ad, aes=x, standard=False, base=True, caps=c)) for x, c in ((None, False), ("whitened", False), ("whitened", True))))
raise SystemExit(1 if bad else 0)
