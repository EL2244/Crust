"""Prices and rounds for the variants of Serac (proofs/serac-variants.md), in the model of moulin_cores_costs.py.

Run:  python3 moulin_variants_costs.py              (about two minutes)
      python3 moulin_variants_costs.py --controls   doubles the gates of a nonce and of a core; the checks of section 1 must then fail

An entry gives kB sent by the busiest party (by a helper) / kB received by a signer for a later signature, at a mean number of rounds
after the message. Gates and rounds of the circuits are those that moulin_variants_table.py counts.
"""
from itertools import combinations
from math import ceil
from pathlib import Path

src = (Path(__file__).resolve().parent / "moulin_cores_costs.py").read_text().split('print("1. Controls")')[0]
for old, new in (("nb = ceil(6 / round", "nb = ceil(OPT['first'] / round"),
                 ("whole(e, size), whole(e, kits)", "whole(e, ceil(size / OPT['share'])), whole(e, kits)"),
                 ("(a + ahead) / (1 - void)", "(a + ahead + waste(0.985 * window) / (test * fit)) / (1 - void)"),
                 ("topped, per, no = tries *", "topped, per, no = (tries - (not first) * waste(0.985 * window) / (test * fit) / (1 - void)) *"),      # the attempt ahead lies on another nonce, so a closed one opens no top
                 ("41, 41 * kb)", "KIT['n'], KIT['n'] * kb)"),
                 ("1280 * (6 * min(nb, 99) + 1))", "1280 * (6 * min(nb, 99) + (3 if e.g else 1)))"),
                 ("made, count, kb, kn, tries = 6, 6, 4, 4, 6", "made, count, kb, kn, tries = 6, 6, 4 + 2 * bool(e.g), 4 + 2 * bool(e.g), 6"),
                 ("kit * e.show * e.win / e.M", "kit_sent(e)"), ("kn * (kit + pool", "kn * (kit_got(e) + pool"),
                 ("more, after = more + calls * 2 * keys * 8 * e.keys, 1", """more, after = more + calls * 2 * keys * 8 * e.keys, 1
                                    if e.g:      # a check by points with a trace of the number, a list for the verdict, and the response on a pass
                                        size8, late = e.check(top)
                                        online += last + calls * (size8 + 40 + 32 * (T - 1) - keys - 3680) + 3680 / fit
                                        got, after, more = got + calls * (T - 1) * (72 + heard(e, top)), late + 1 + test, 0""")):
    assert src.count(old) == 1, old
    src = src.replace(old, new)
OPT = dict(gates=91, products=91, drawn=65, first=6, share=1)
exec(src)
Dealt, Packed, BASE, SE = PK["DE"]["Dealt"], PK["Packed"], dict(OPT), PK["SE"]
KIT["n"], seeds_nonce, any_batch = 41, nonce, batch
batch = lambda e, rows, n, products: any_batch(Dealt(e.M, e.f, e.T, e.g) if n == 62 and e.k > 1 else e, rows, n, products)      # a pool has single wires only
ONE, FOUR = dict(gates=76, products=86), dict(gates=90, products=133)
SHORT = dict(gates=624, drawn=40 + 216 + 46 + 41 * 21 + 49 + 7000)
RING = dict(n=62, gates=585, lifts=62 * 63 // 2, drawn=40 + 216 + 46)
waste = lambda p, m=None: (lambda m: sum((1 - p) ** (i - 1) * p * (m - i) for i in range(1, m + 1)) / (1 - (1 - p) ** m))(m or OPT["share"])
single = lambda e: (5 * e.tq + 2) / 3 / (e.M - e.f)      # bits from a party for a drawn bit in a lane of a wire of degree f


def kit_sent(e):
    if not e.g:
        return (KIT["gates"] + KIT["lifts"]) / 8 * e.show * e.win / e.M
    return ((KIT["gates"] + KIT["lifts"]) * (2 * e.f + 1) / e.M + (KIT["gates"] + KIT["drawn"] + 62 * 62) * single(e) + 63 * (5 * e.tq + 1) / (e.M - e.f)) / 8


def kit_got(e, packed=False):
    if not e.g:
        return (KIT["gates"] + KIT["lifts"]) / 8
    bit, place = (5 / 3, 5) if packed or e.k > 1 else (e.dw, 5 * e.dv + 1 - e.dv)      # bits received for a drawn bit and for a place of a blind
    return (KIT["gates"] + KIT["lifts"] + (KIT["gates"] + KIT["drawn"] + 62 * 62) * bit + 63 * place) / 8


heard = lambda e, top: (lambda size, rounds: size - 32 * rounds * (e.T - 2))(*e.check(top))      # bytes of a peer's Check, less its MACs for others


def nonce(e, n, m=5, gates=None):
    y = seeds_nonce(e, n, m, OPT["gates"])
    g, d, times = TWICE * OPT["gates"], OPT["drawn"], 2.96e-9 if e.show < 0.15 and getattr(e, "small", False) else 0
    if not e.g:
        return dict(y, rows=TWICE * OPT["products"], stream=y["stream"] - times * e.keys * CO.AES)
    squares, ring = sum(n - i for i in range(m)) + n + n / 5, (m + 1.2) * n
    y = dict(y, rows=OPT["products"], every=ring * single(e), stream=e._masks(g + d + 2 * ring))
    if e.k == 1:
        return dict(y, show=g + squares, masks=g - m + d, down=ring * e.dw)
    units = g + 3 * squares * (2 * e.f + 1) / e.M + 3 * m * (e.d + 1) / e.M      # thirds of a bit; five more places by values under the lifted bits
    return dict(y, show=units, masks=g + d, down=g + squares + m + (g + d) / 3 + ring * 5 / 3 - units - (g + d) * e.rd / (e.M - e.f))


class OneBlock(Packed):
    """With the binary top each packed wire keeps to one of the 17 blocks of a stage."""
    blocks = 34

    def _fill(s, m, n):
        w = 3 * s.k * m["k"]
        if n == 1280:
            return ceil(n / w) * w / n
        s.attfill = max(s.blocks, ceil(1536 / w)) * w / 1536
        return s.attfill


any_rows = rows


def rows(e, alone, *a, only=None, **k):
    if not isinstance(e, OneBlock):
        return any_rows(e, alone, *a, only=only, **k)
    out = []
    for plan in [only] if only else [(s, h) for s in (1, 2, 3) for h in (1, 0)]:
        e.blocks = 17 * plan[0]
        out += any_rows(e, alone, *a, only=plan, tops=("binary",), **k)
    return out


def under(opt, kit, work):
    keep = dict(KIT)
    OPT.update(opt); KIT.update(kit)
    out = work()
    OPT.update(BASE); KIT.update(keep)
    return out


def run(name, e, alone, at, opt={}, kit={}, **k):
    res = under(opt, kit, lambda: rows(e, alone, **k))
    x = pick(res, at[1])
    print("  ", name, "|", " | ".join(show(pick(res, r)) for r in at), "| %.2g s;" % x["secs"], x["at"].split(",")[0], x["plan"], x["at"].split("; ")[-1], flush=True)
    return x


def slots(M, f, T, k):
    """Seeds with k slots among M preparers. Up to seven slots fit GF(32) beside 25 holders, and under 3f + 1 preparers the check folds."""
    PK["FAM"].setdefault((M, f, k), PK["family"](M, f, k))
    e = Slots(M, f, T, k)
    e.small = k < 8
    e.opt = dict(l=260 if e.small else 256, lr=260 if e.small else 256, flat=M > 3 * f)
    return e


print("1. Controls")
x = pick(rows(Slots(25, 8, 17, 9), False, nonces=36), 8.2)
check("with no change the model sends %.1f kB at 17 of 25 on nine slots, the 38 of the main file" % x["kB"], round(x["kB"]) == 38)
e = Dealt(25, 12, 13, 5)
x, y = min(z["kB"] for z in rows(e, True, dict(STOCK, scales=(320,), box=True), tops=("binary",), only=(3, 1))), NU["best"](e, "binary", 3, size=128)[0]
check("on keys of five, with the nonce and test of Nunatak on cores, it sends %.0f kB, the %.0f of that design's script within 3%%" % (x, y), abs(x / y - 1) < 0.03)
if TWICE > 1:
    print(len(bad), "of 2 checks fail")
    sys.exit(len(bad) != 2)

A, B = (7.3, 9.4, 12.4, 15.5), (6.2, 8.2, 10.5, 13.5)
print("\n2. Fewer preparers, 8 corrupt. Anchors: each set of f misses one, by a run over all sets; keys for covers at a party; MB of set-up; then 17 signers, and nine alone")
for M, k in ((25, 9), (23, 7), (22, 6), (21, 5), (20, 4), (19, 3), (17, 1)):
    if k > 1:
        e = slots(M, 8, 17, k)
        g = max(g for g in range(1, M + 1) if M - 8 > g * (k - 1))
        groups = [sum(1 << j for j in range(i, 8 + g * (k - 1) + 1, g)) for i in range(g)]
        held = lambda f: all(any((G & ~c).bit_count() >= k for G in groups) for c in (sum(1 << j for j in C) for C in combinations(range(M), f)))
        check(f"{M} prepare, {k} slots: all {comb(M, 8):,} sets of 8 miss an anchor, and some set of 9 meets them all; up to {PK['FAM'][M, 8, k][3]:,} keys; "
              f"{(comb(M, 8) * (M - 10) + PK['FAM'][M, 8, k][1] * (k - 1)) * 32 / M / 1e6:.1f} MB", held(8) and not held(9))
    x = run("17 sign", slots(M, 8, 17, k) if k > 1 else Seeds(17, 8, 17), False, B, nonces=4 * k if k > 1 else 32)
    y = pick(rows(slots(M, 8, 17, k) if k > 1 else Seeds(17, 8, 17), False, first="fill", only=x["profile"], nonces=4 * k if k > 1 else 32), 99)
    print("      fill %.1f MB sent, %.1f received, %.0f core-minutes" % (y["kB"] / 1e3, y["down"] / 1e3, y["secs"] / 60))
    x = run("nine alone", slots(M, 8, 9, k) if k > 1 else Seeds(17, 8, 9), True, A, tops=("binary",), nonces=4 * k if k > 1 else 32)
    y = pick(rows(slots(M, 8, 9, k) if k > 1 else Seeds(17, 8, 9), True, first="fill", only=x["profile"], tops=("binary",), nonces=4 * k if k > 1 else 32), 99)
    print("      fill %.1f MB sent by the busiest helper, %.1f by a signer, %.1f received, %.0f core-minutes" % (y["helper"] / 1e3, y["signer"] / 1e3, y["down"] / 1e3, y["secs"] / 60))

CASES = (("3 of 5 alone", Seeds(5, 2, 3), True, A, {}), ("9 of 17 alone", Seeds(17, 8, 9), True, A, {}), ("13 of 25 alone", Seeds(25, 12, 13), True, A, {}),
         ("17 sign", Seeds(17, 8, 17), False, B, {}), ("17 of 25, nine slots", slots(25, 8, 17, 9), False, B, dict(nonces=36)), ("21 prepare, five slots", slots(21, 8, 17, 5), False, B, dict(nonces=20)))
print("\n3. Rows at the first 1 and the short coin: as in the main file; one block; four blocks. Then rounds from a cold start")
cuts = []
for name, e, alone, at, k in CASES:
    x = run(name, e, alone, at, **k)
    run("   one block", e, alone, at, ONE, SHORT, **k)
    run("   four blocks", e, alone, at, FOUR, SHORT, **k)
    top, b, r, r2, pre, low = x["profile"][2:8]
    m = min(e.matrices(), key=lambda m: e.total([(e.core(b, m, top), 1, 1536)])[0] * (1 + CO.cut(m["weight"], b) * 1536 / Q))
    tail = lambda products: 3 if e.opt.get("flat") else len(SE["blocks"](int(products * e.show))) + 4      # levels read the products of one slot
    cut, core, att = SE["sizes"](r2, low), 128 * 1536 * e.core(b, m, top, pre)["rows"], 128 * 1536 * e.attempt(r, r2, top, low, low)["rows"]
    new, old, lone = (SE["core_rounds"](e.f, m, b, cut, top, **o) + tail(n) for o, n in (({}, core + att), (dict(new=False), att), (dict(alone=True), core)))
    cuts.append((cut, r2 - 4, pre, low))
    n0, n1, n4, p0, p1 = (r + tail(c) for r, c in ((65, 32 * 1280 * 91), (62, 32 * 1280 * 86), (19, 32 * 1280 * 133), (93, 256 * 815), (27, 256 * 1500)))
    print(f"      batches: groups {cut}, attempts on new blocks {new}, on carried ones {old}, blocks alone {lone}; nonces {n0}, {n1}, {n4}; pools {p0}, {p1}. Cold start: main file {p0 + n0 + new if alone else max(p0, n0 + new)};",
          f"four blocks, short coin and the pool named at the deposit {max(p1 + alone, n4 + new)}; with a batch of blocks alone {max(p1 + alone, max(n4, lone) + old)}")
fits = lambda cut, n, pre, low: (sum(cut), sum(2 ** s - 1 - s for s in cut), len(cut) - 1) == (n, pre, low)
check("the groups of each row give the digits, products and carries of its profile", all(fits(*c) for c in cuts))
check("control: groups of three and two digits fit no row", not any(fits((3, 2), *c[1:]) for c in cuts))
print("\n4. Several attempts on a nonce: a first batch of six attempts on six, three and two nonces; fill with one and three attempts a nonce; later signatures with one, two and three")
print("   attempts closed by a release, at a chance of 0.3 to reach it: %.2f for two, %.2f for three" % (waste(0.3, 2), waste(0.3, 3)))
rise = []
for name, e, alone, at, k in CASES:
    plan, later = pick(rows(e, alone, **k), at[1])["profile"], [under(dict(share=s), {}, lambda: pick(rows(e, alone, **k), at[1])) for s in (1, 2, 3)]
    rise.append(100 * (later[2]["kB"] / later[0]["kB"] - 1))
    print("  ", name, [show(under(dict(first=n), {}, lambda: pick(rows(e, alone, first=True, only=plan, **k), 99))) for n in (6, 3, 2)],
          ["%.1f/%.1f MB" % (y["kB"] / 1e3, y["down"] / 1e3) for y in (under(dict(share=s), {}, lambda: pick(rows(e, alone, first="fill", only=plan, **k), 99)) for s in (1, 3))],
          [show(y) for y in later])
print("   with three attempts a nonce later signatures send %.1f to %.1f%% more" % (min(rise), max(rise)))


def signs(groups, p, r, kits=4):
    """The chance that a batch in two stages signs. An attempt passes the window with chance p, takes a kit at its last stage, and its release
    signs with chance r and closes the rest of its group."""
    x = sqrt(p / 0.985)
    if not groups or not kits:
        return 0
    go, shut = lambda n: signs(((groups[0] - 1,) if groups[0] > 1 else ()) + groups[1:], p, r, n), signs(groups[1:], p, r, kits - 1)
    return (1 - 0.985 * x) * go(kits) + 0.985 * x * ((1 - x) * go(kits - 1) + x * (r + (1 - r) * shut))


print("   chance that six attempts with four kits sign, on six, three and two nonces:", [["%.2f" % signs(g, p, r) for g in ((1,) * 6, (2,) * 3, (3,) * 2)] for p, r in ((0.305, 0.90), (0.297, 0.86))])
print("\n5. The number modulo 2^62 on dealt values, second kind, one block and the short coin: within 9.1, 11.2, 13.5 and 17 rounds")
e, DE = PK["DE"]["make"](25, 12, 25, 3, lift="bits"), PK["DE"]
lists, units = {"ring": DE["F"] + 5 * DE["RH"] + 144, "binary": DE["F"] + DE["K"] + 64}, (RING["gates"] + RING["lifts"] + (RING["gates"] + RING["drawn"] + 62 * 62) * e._lifted(1) + 63 * e._blind()[1]) / 8
e = Dealt(25, 12, 25, 3)
check("a peer's Check brings %d and %d B with the ring and the binary top, the %.0f and %.0f of seed_dealt_costs.py within 1.5%%" % (heard(e, "ring"), heard(e, "binary"), *lists.values()), all(abs(heard(e, t) / x - 1) < 0.015 for t, x in lists.items()))
check("control: with two MACs and bare points the ring top misses", abs((64 + e._pair("ring")) / lists["ring"] - 1) > 0.5)
check("a kit brings %.0f B on keys of three among 25, as in the units of that script" % units, abs(under(ONE, RING, lambda: kit_got(e)) - units) < 1e-9)
check("control: at the rates of packed wires it brings over 300 B more", under(ONE, RING, lambda: kit_got(e, True)) > units + 300)
for name, make, gs, k in (("17 of 25, 8 corrupt, five packed", lambda g: OneBlock(25, 8, 17, g, 5), (2, 3, 5), dict(nonces=30, kits=255)), ("17 sign, 8 corrupt", lambda g: Dealt(17, 8, 17, g), (2, 3, 5), dict(kits=255)),
                          ("25 sign, 12 corrupt", lambda g: Dealt(25, 12, 25, g), (2, 3, 5, 7), dict(kits=255)), ("9 sign, 4 corrupt", lambda g: Dealt(9, 4, 9, g), (2, 3), dict(kits=255)), ("5 sign, 2 corrupt", lambda g: Dealt(5, 2, 5, g), (2,), dict(kits=255))):
    for g in gs:
        e = make(g)
        x = run(f"{name}, keys of {g}", e, False, (9.1, 11.2, 13.5, 17), ONE, RING, **k)
        y, z = (under(ONE, RING, lambda: pick(rows(e, False, first=w, only=x["profile"], **k), 99)) for w in (True, "fill"))
        run("      four blocks", e, False, (9.1, 11.2), FOUR, RING, **k)
        print("      a kit %.2f kB; first signature %s; fill %.1f MB sent, %.1f received" % (under(ONE, RING, lambda: kit_sent(e)) / 1e3, show(y), z["kB"] / 1e3, z["down"] / 1e3))
levels = lambda n: len(PK["DE"]["blocks"](n))
print("   rounds of a batch by the rule of the dealt file, where drawn bits stand after Deal and gates run from round 2: nonces with one and four blocks",
      4 + 62 + levels(32 * 1280 * 86 / 3), 4 + 19 + levels(32 * 1280 * 133 / 3), "; a pool", 4 + 26 + levels(255 * 1500 / 3))
ML = part("helped_lines.py", "good, missed =")
print("   with its zero masks from further keys of six parties Moulin on lines sends", [round(ML["packed"](35, g, 6) / 1e3) for g in (2, 3)], "on packed keys of two and three; with dealt covers this form sends",
      [show(under(ONE, RING, lambda: pick(rows(OneBlock(25, 8, 17, g, 5, zero=False), False, only=(2, 1), nonces=30, kits=255), 99))) for g in (2, 3)])
print("   Moulin on lines, a majority signs, with keys of groups counted as in helped_lines.py: packed at 17 of 25, with masks of full degree on pair keys", [round(ML["packed"](35, g) / 1e3) for g in (2, 3, 5)], "and with zero masks on the keys of three and five", [round(ML["packed"](35, g, g) / 1e3) for g in (3, 5)], "; 17, 25, 9 and 5 sign", [[round(ML["majority"](T, T // 2, 35, g)[0] / 1e3) for g in gs] for T, gs in ((17, (2, 3, 5)), (25, (2, 3, 5, 7)), (9, (2, 3)), (5, (2,)))])
print("   Nunatak on cores in three stages, nine in turns among 17 on packed keys of 2, 3 and 5:", ["%.0f/%.0f at %.1f" % (x[0], x[1], x[3]) for x in (NU["best"](Packed(25, 8, 9, g, 5), "binary", 3, size=128, among=17) for g in (2, 3, 5))])
sys.exit(1 if bad else 0)
