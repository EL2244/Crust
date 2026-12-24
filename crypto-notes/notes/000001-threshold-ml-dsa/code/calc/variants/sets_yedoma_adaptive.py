"""Yedoma on ML-DSA-44 and ML-DSA-87 under adaptive corruption and quantum queries (proofs/other-sets-yedoma-adaptive.md).

Run: python3 sets_yedoma_adaptive.py      (about two minutes)
Constants of the core, the premises of the lift on sizes, counts for streams from a cipher, and margins beside one stock key of the same set, by the method of security/margins.md.
"""
from math import ceil, comb, lgamma, log, log2, prod

from _sets_cores import CORES
from _sets_margins import MODELS, PRICERS, carry, entry, mg, stock
from _sets_profile import FIVE, FIVE_RUNS, Q, TODAY, TWO
from _sets_yedoma_costs import Par, Slots

bad = []
def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    bad.extend([] if ok else [text])


print("1. The core: the stop at an early reply to Shift, 31 replies; the count of the strong game")
SETS = {44: (509, 28 + 19, 44, 190464, 9, 1024, 18, 1024, 179, 2400), 65: (1021, 26 + 15, 16, 523776, 10, 1536, 20, 1280, 200, 3600),
        87: (509, 22 + 12, 16, 523776, 8, 2048, 20, 1792, 136, 4000)}      # p, slots of w and F, C, G, b, places of w, bits and places of y, cap, printed exponent
for s, (p, j, C, G, b, nw, by, ny, cap, strong) in SETS.items():
    stop = log2(31) - j * log2(p)
    views, unread = nw * log2(C * (G + 2**b) / 2**b) + cap * b - by * ny, log2(31) - by * ny
    check(f"ML-DSA-{s}: stop 2^{stop:.1f}, with 2^-299 in all 2^{log2(2**stop + 2**-299):.2f}; strong game 2^{views:.0f}, answers on 31 other requests 2^{unread:.0f}",
          2**stop + 2**-299 < 2**-298 and max(views, unread) + 1 < -strong)
check("control: on the slots of w alone, ML-DSA-87 would pay 2^%.1f" % (log2(31) - 22 * log2(509)), 31 * 509.0**-22 > 2**-298)

print("2. The lift at each column, with two keys of pages for each value of the first coin: least mean of a lucky share, nats to spare, repeats of a key, six values under keys of pages, ties")
lucky = lambda k, mean: (k * log(mean) - lgamma(k + 1)) / log(2)
for s, p in ((44, TWO), (44, TODAY), (87, FIVE), (87, FIVE_RUNS)):
    d = 8 * p.digest
    least = min(p.ell - p.sums(Q) * log2(Q), p.ell - p.sums(509) * log2(509), log2(Q + 1) + 23 + p.numbers)
    spare = 2.0 ** (least - 12) / 3 - (2**33 + d + 9 + p.ell) * log(2)
    repeats, names = 2 * (p.ell + 1) - d - 1, d + 1
    pages = lucky(6, 2.0 ** (125 + p.ell + 1 - d)) + names
    slack = (1.02 - 1 - 2**-6) * 2**least
    check(f"ML-DSA-{s}, {p.name}: 2^{least:.1f}; 2^{log2(spare):.1f}; 2^{repeats}; 2^{pages:.1f}; at most 2^{log2(31) + p.numbers:.1f}",
          least >= 47 and spare > 256 * log(2) + 2 and repeats <= 1 and lucky(1024, 128) + names < -900 and pages < -276 and slack > 1029 and log2(31) + p.numbers <= 28)
check("control: a coin of 180 bits in the lean column has no nats to spare", 2.0 ** (180 - 16 * log2(509) - 12) / 3 < 2**33 * log(2))
kem, u2, mu = 1 / 2, 1 / 144, 8 / 7      # where the bound is under 1: Kem, u^2, and mu'/mu at n < 2^252
A = mu * (1 + kem) / (1 - 16 * u2 * mu)   # A of the named form of Theorem K1 at two fields, over 2 Q mu
check(f"named inputs: 16 D A is at most {64 * A:.1f} u^2, and E at most {max(4 * A, 4 * mu * (1 + kem + 16 * A * u2)):.1f} Theta 2^-256", 64 * A < 144 and max(4 * A, 4 * mu * (1 + kem + 16 * A * u2)) < 16)

print("3. Strings modulo 509: the reader of a stream, and the blocks of masks at the position of check 1 if regions lie in a row")
first = lambda k: (lgamma(2**21 + 257) - lgamma(k + 1) - lgamma(2**21 + 257 - k)) / log(2) + 4 * k * log2(3 / 512)
check("44 first spare blocks with no good string, among 2^21 + 256: at most 2^%.1f (control, 32 of them: 2^%.1f)" % (first(44), first(32)), first(44) < -500 < first(32) and 256 + 44 * 9 == 652)
check("2^23 blocks hold 2^%.1f refused strings in the mean, and give 2^%.1f numbers with 8 and 10 spare blocks" % (log2(12 * 2**23 * 3 / 512), log2(2**23 * (1 + 4 * 8 + 12 * 10))),
      12 * 2**23 * 3 / 512 < 2**20 and 2**23 * (1 + 4 * 8 + 12 * 10) < 2**31)


def counts(n, levels):
    levels, b = min(levels, n.bit_length()), 2
    while b**levels <= n:
        b += 1
    out = [b] * levels
    for i in range(levels):
        if out[i] > 2 and prod(out) // out[i] * (out[i] - 1) > n:
            out[i] -= 1
    return out


def words_end(bits, residues, words, single):
    """Section 11 of the engine's specification: the block counts in bits, and the first block after their masks."""
    n, last = {"K": bits, "P": residues}, {"K": 7, "P": 6 if single else 7}
    opened = max(last[r] + next(l for l in range(1, 9) if 8**l > n[r]) + 1 for r in n)
    b = counts(bits, opened - 1 - last["K"])
    return b, ceil((sum(2 * x - 2 for x in b) + 1) * words / 2)


ROWS = (("ML-DSA-44, lean", 18 * 28 + 3 * 38, 128 + 28 * 32 + 38 * 16, 3, (50, 50)), ("ML-DSA-44, sizes as specified", 18 * 28 + 3 * 38, 96 + 28 * 32 + 38 * 16, 4, (66, 66)),
        ("ML-DSA-65", 3 * 58, 128 + 43 * 24 + 15 * 16, 4, (58, 46)), ("ML-DSA-87", 3 * 50, 160 + 22 * 32 + 16 * 20 + 12 * 16, 5, (73, 58)))
for name, bits, residues, words, want in ROWS:
    one, more = words_end(bits, residues, words, True), words_end(bits, residues, words, False)
    check(f"{name}: {bits} products in bits, {residues} modulo p; one attempt {one[0]}, {one[1]} blocks; several {more[0]}, {more[1]} blocks", (one[1], more[1]) == want)

SIGMA = {}      # log2 of sigma under one seed for 2^64 batches of 36 new attempts, kept parts and gates among 25, each attempt started
for s, p in ((44, TWO), (87, FIVE)):
    blocks = (Slots(Par(s), p, 25, 8, 9, K=36).batch(4, 36)["aes"] * 2**129) ** 0.5 * 25 / 17      # root of the sum of squares, each input mask under each seed
    SIGMA[s] = 64 + log2(1.01 * ((blocks + 2 * 2 * 652) ** 2 + 3 * 36 * (2**11 + 2 * 652) ** 2)) - 129
    check(f"ML-DSA-{s}: sigma is 2^{SIGMA[s]:.1f} under one seed and 2^{SIGMA[s] + log2(comb(25, 8)):.1f} under all", SIGMA[s] + log2(comb(25, 8)) < -7)


def cipher(d, s, white):
    """Streams from AES (proofs/seed-engine-cipher.md): all seeds count with no guess, the way back pays again, and repeats are a factor, which row() takes."""
    quantum, late = d["model"] == "QROM", "(Ad and Ad != 2)"
    d["let"].update(nk=f"log2(3*(2**Nj + 2**Qp)) + (log2(binom(N, f)) if {late} else 0)", nE="log2(binom(N, f)) + log2(3*(2**Nj + 2**Qp)) + 31",
                    cE="G + th + (P if Ad == 4 else 0)", bE=f"log2(1 + 2**cE) if {late} else 0", rE=f"2*log2(1 + 2**(cE/2)) if {late} else 0")
    d["stat"] = [h for h in d["stat"] if "no repeated block" not in h.get("why", "")]
    for h in d["hash"]:
        if h.get("short") == "search on whitened streams":
            h["log2"] = ("2 + D + " if quantum else "3 + ") + "Qh + nk + 31 - 383"
            h["under"] = {"guess": "gs", "back": "rE" if quantum else "bE"}
    if white:
        d["stat"].append({"log2": "log2(2**(nE + nk + 31 - 383) + 2**(2*(nk + 31) - 383) + 2**(nk - 450))", "under": {"guess": "gs", "back": "bE"}})
    else:
        for t in d["terms"]:
            if t["instance"] == "aes-256":
                t["loss"] = {"hybrid": "nk", "guess": "gs", "back": "bE if Ad == 3 else 0"}
        d["stat"].append({"log2": "2*nk - 256 if Ad in (1, 4) else -999"})
    return d


def proved(d, p, links):
    """The terms of the proof that the entry, as carried to this column, lacks. With relays the named form of Theorem K1 takes the place of the general one."""
    k, m, quantum = 8 * p.key, 8 * p.mac, d["model"] == "QROM"
    let = {"nall": "S + log2(N*(N - 1))", "pairs": "log2(binom(N, 2))", **d["let"]}
    if "np1" in let:
        let["np1"] = "nall"      # pair keys get their cells in each set-up, whatever hides them
    d["let"] = let
    guess = {"guess": "g1"}
    for h in d["hash"]:
        if h.get("short") == "search on fresh seeds":
            h["log2"] = h["log2"].replace("kem", "log2(3) + nall")
        if h.get("short") in ("search on relayed values", "search on strings", "state of a sponge"):
            h["under"] = guess
    for h in d["stat"]:
        if "draws of the simulator" in h.get("why", ""):
            h["log2"] = "Qp - 298"
    if quantum and "relays" in links:
        for h in d["hash"] + d["stat"]:
            h["log2"] = h["log2"].replace("5 + u2 + nct if late", "log2(144) + u2 if late").replace("nct + Th - 255", "Th - 252")
    for t in d["terms"]:
        if t["role"] == "machinery" and "why" not in t:
            t["loss"] = {**t["loss"], **guess}
        if t["instance"].startswith("mlkem") and "relays" in links and "guess" in t["loss"]:
            t["loss"]["guess"] = "gs"
    if "relays" in links and not quantum:      # digests of lists collide; honest calls meet a random secret
        d["hash"].append({"log2": f"2*Qx - {8 * p.digest}", "under": guess, "short": "digests of lists"})
        d["stat"].append({"log2": f"log2(2**(2*own - {8 * p.digest}) + 2**(own + kem - 256) + 2**(own + 2 - {k}))", "under": guess})
    macs = 4 if "relays" in links else 3
    d["stat"].append({"log2": f"log2({macs}) + nall - {m}", "under": {"guess": "g1", **({"back": "ek"} if quantum else {})}})
    if quantum:      # salts of batches that are hashed from fresh bytes (proofs/seed-engine-quantum-specified.md, Theorem 1)
        dg, shown = 8 * p.digest, lambda x: f"({x}) if Ad else -999"
        more = [{"log2": f"log2(2**Col + 2**(2*n - {dg}) + 2**(n + Th - {dg}))"}, {"log2": shown(f"2 + D + Qh + Ns - {dg}"), "root": True, "under": {"back": "rk"}},
                {"log2": shown(f"s + Ns - {dg}"), "root": True, "under": {"back": "rk"}}, {"log2": shown(f"log2(2**n + 2**s + 2**Ns) + Ns - {dg}"), "under": {"back": "ek"}}]
        d["hash"] += [{**h, "short": "hashed salts"} for h in more]
        d["stat"] += [dict(h) for h in more[:1] + more[2:]]
    if quantum:      # uses of the lemma on cells that are given at the draw: (strings at one address, log2 of the strings)
        uses = [(2, "nall")] * 2 if "relays" in links else [(1, "pairs")] if links == "by hand" else []
        late = lambda x: f"({x}) if late else -999"
        for mm, nw in uses:
            d["hash"] += [{"log2": late(f"2 + log2({mm}) + u2k"), "root": True, "under": {"back": "rk"}, "short": "hidden strings"},
                          {"log2": late(f"s + {nw} - {k}"), "root": True, "under": {"back": "rk"}, "short": "hidden strings"},
                          {"log2": late(f"s + {nw} - {k}"), "under": {"back": "ek"}, "short": "hidden strings"}]
            d["stat"] += [{"log2": late(f"n + {nw} - {k}"), "root": True, "under": {"back": "rk"}},
                          {"log2": late(f"log2({mm}*2**n + 2**(n + {nw}) + 2**(2*{nw} - 1)) - {k}"), "under": {"back": "ek"}}]
    return d


def row(s, p, cell, links="as specified", over=None, aes=None):
    c, out = CORES["yedoma", s], {}
    o = {**c["over"], **(over or {}), **({"aes": 1} if aes else {})}
    factor = 2 * 2 ** SIGMA[s] * (comb(25, 8) if o.get("Ad") in (1, 3, 4) else 1) / log(2) if aes else 0      # e^sigma, twice at most
    for kind, names in (("ROM", MODELS[2:3]), ("QROM", MODELS[3:])):
        if aes == "plain" and kind == "QROM" and o.get("Ad") in (1, 3, 4):
            continue
        d = proved(carry(entry("yedoma", kind, **cell), s, p, links=links, core=c["core"], prime=509, white=aes == "whitened"), p, links)
        d = cipher(d, s, aes == "whitened") if aes else d
        for m in names:
            out[m] = (PRICERS[m].level(d, o)[0] - factor - stock(s, m), PRICERS[m].online(d, o) + factor)
    return out


text = lambda r: "; ".join("%+.1f" % r[m][0] for m in r) + " | " + ", ".join("%d" % ceil(r[m][1] - 0.05) for m in r)
CELLS = {"all 25 online": dict(T=9, N=25, f=8, kap=9), "any 17 online": dict(T=17, N=25, f=8)}
FORMS = ((44, TWO, "as specified"), (87, FIVE, "as specified"), (87, FIVE, "relays"), (87, FIVE, "lasting relays"), (87, FIVE, "by hand"))
GAMES = ((0, "static"), (2, "the guess"), (1, "pads set late"), (4, "carriers, F an oracle"), (3, "carriers, F a PRF"))

print("4. Controls")
r = row(87, FIVE, CELLS["any 17 online"])
check("static, any 17 online, set-up as specified: " + text(r), ["%.1f" % r[m][0] for m in r] == ["-13.9", "-9.6", "-8.9"])
for Ad, want in ((0, "+49.3 +43.0 +21.6"), (1, "+49.3 +35.3 +12.8")):
    own = {m: x["margin"] for kind in ("ROM", "QROM") for m, x in mg.row(entry("yedoma-87", kind, T=17), PRICERS, {"Ad": Ad}, False).items()}
    mine = row(87, FIVE, CELLS["any 17 online"], over={"Ad": Ad})
    here = {m: mine[m][0] + stock(87, m) - stock(65, m) for m in mine}
    check(f"Ad = {Ad}: the entry of the margins gives " + " ".join("%+.1f" % own[m] for m in mine) + ", and these terms " + " ".join("%+.1f" % here[m] for m in mine),
          " ".join("%+.1f" % own[m] for m in mine) == want and all(abs(own[m] - here[m]) < 0.15 for m in mine))

print("5. Margins at 17 of 25 with 8 corrupt, on nine slots: gates; depth 2^40; depth 2^64 | online errors")
for name, cell in CELLS.items():
    for Ad, game in GAMES:
        for s, p, links in FORMS:
            print(f"     {name}, {game}, ML-DSA-{s}, {links}: " + text(row(s, p, cell, links, {"Ad": Ad})))

print("6. Streams from AES: the same cells, and the most that a margin moves")
for aes, forms in (("whitened", FORMS), ("plain", FORMS[:1])):
    for name, cell in CELLS.items():
        for Ad, game in GAMES:
            for s, p, links in forms:
                a, b = row(s, p, cell, links, {"Ad": Ad}), row(s, p, cell, links, {"Ad": Ad}, aes)
                most = max(a[m][0] - b[m][0] for m in b)
                check(f"{aes}, {name}, {game}, ML-DSA-{s}, {links}: " + text(b) + " | %.2f" % most,
                      most < (0.5 if links == "by hand" and Ad in (1, 3, 4) else 0.05) and abs(a["gates"][0] - b["gates"][0]) < 0.05)
print("     counts of ciphertexts under adaptive corruption among 25 with 8 corrupt: relays %.1f, authentic %.2f" % (600 / 16, 600 / 32))
raise SystemExit(1 if bad else 0)
