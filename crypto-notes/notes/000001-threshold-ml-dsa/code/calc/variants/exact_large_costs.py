"""Price of the standard's tests on the engine for large groups (proofs/exact-on-large.md).

Run:  python3 exact_large_costs.py              (about a minute)
Gates come from _exact_gates.py on the codes of _large_codes.py, and units from _large.py. kB are for the busiest party and a later signature.
"""
import sys
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import ceil, comb, log2
from pathlib import Path

import _exact_gates as EG
from _exact_gates import ONE, ZERO, Circuit, fresh, lines, tally
from _large import Large, blocks
from _large_codes import CODES, exact

HERE, Q, P, bad = Path(__file__).resolve().parent, 8380417, 1021, []
space = {"__file__": str(HERE / "exact_seeds_costs.py"), "__name__": "part"}
exec((HERE / "exact_seeds_costs.py").read_text().split('if __name__ == "__main__"')[0], space)
wave, band = space["wave"], space["band"]
RAW = {"w": (1536, 1536, 26, (2, 2, 2, 4, 6), (6, 5)), "K": (768, 912, 17, (2, 2, 2, 3, 5), (6, 4)), "F": (512, 608, 15, (2, 2, 4, 5), (6, 4))}      # places, lines, slots, tree, digits


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def triple(c, T, keep, more):
    """L + 3K + more on 'keep' digits, for T = L + 1024 K."""
    L, K = (T + [ZERO] * 10)[:10], T[10:]
    return c.add([L[i:i + 1] + K[i:i + 1] + (K[i - 1:i] if i else []) + [ONE] * (more >> i & 1) for i in range(keep)], keep)


def digit(c, T, top):
    """Two folds if the line can pass 20 * 1024, else one."""
    return triple(c, triple(c, T, 11, 0), 10, 3) if top >> 10 > 19 else triple(c, T, 10, 3)


@lru_cache(None)
def counts(key):
    m, out = exact(CODES[key]), {}
    for name, first in (("fold", False), ("ripple", True)):
        c = Circuit(1)
        try:
            for x in lines(c, m, fresh(m, 23), 2**23 - 1, raw=first):
                c.part = ""; U, h, near = EG.nonce_first(c, x)[:3] if first else EG.nonce(c, x[0])
        except (AssertionError, ValueError):
            continue
        t = dict(tally(c, m["k"]), top=h[2][1], flag=near[1])
        out["nonce"] = min(out.get("nonce", t), t, key=lambda y: y["kept"])
    c, k = Circuit(1), m["k"]
    num = [[(0, 1 if i < k else -99)] * 23 for i in range(len(EG.columns(m)))]
    for T, hi, _ in lines(c, m, num, 2**23 - 1): c.part = ""; w1, near, pay = EG.rounding(c, T); c.part = ""
    out["rounding"] = dict(tally(c, k), flag=near[1], Q=hi >> 23)
    c = Circuit(1)
    for T, hi, _ in lines(c, m, fresh(m, 10), 1023): d = digit(c, T, hi)
    out["digit"] = dict(tally(c, k), last=max(x[1] for x in d))
    for kind in "wy":
        c, pay = Circuit(1), [(0, 0)] * 9
        root, lone = EG.trim(c, (0, 0), pay, (0, 0), (0, 0) if kind == "w" else ZERO, (0, 0)); one = tally(c); c.count.clear(); c.part = ""
        for T, hi, _ in lines(c, m, fresh(m, 10, -99), 1023, [[(pay + [(0, 0)], 1023)] + [([(0, 0)], 1)] * (kind == "w")] * k):
            n = triple(c, T, 11, 3); top = 1023 + 3 * ((hi >> 10) + 1)
            lo, up = c.onehot(n[:5]), c.onehot(n[5:10], root)
            extra = c.onehot(n[5:5 + (top // 32 - 32).bit_length()], c.mul(root, n[10]))
        out["mask", kind] = dict(tally(c, k) + one, rows=top // 32 + 1, last=max(x[1] for x in lo + up + extra))
    c = Circuit(1)
    for T, _, _ in lines(c, m, fresh(m, 23), 2**23 - 1): EG.fold(c, T, 23, 20)
    out["key"] = tally(c, k)["kept"] / 5 + out["digit"]["kept"] + 10
    out["numbers"] = len(EG.columns(m)) / k
    return out


@lru_cache(None)
def sorting(part, bits=77):
    n, raw, J, fan, _ = RAW[part]
    full, width = 8, 11 if part == "w" else 10
    for x in fan: full *= x
    caps, late = EG.caps_for(full, "w" if part == "w" else "y", J, 8, fan, bits); c = Circuit(1)
    ok, slots = EG.sort(c, [(0, 0)] * raw + [ZERO] * (full - raw), [[(0, 0)] * width] * raw + [[ZERO] * width] * (full - raw), J, 8, list(fan), caps, late); t = tally(c)
    kind, size, lost = "w" if part == "w" else "y", 8, EG.tail(n, EG.NEAR["w" if part == "w" else "y"], J)
    for cap, x in zip(caps, fan): lost += ceil(raw / size) * EG.tail(size, EG.NEAR[kind], cap) * (cap < J); size *= x
    lost += sum(EG.tail(min(n, full // fan[-1] * (i + 1)), EG.NEAR[kind], cap) for i, cap in enumerate(late[:-1]) if cap < J)
    return dict(caps=(caps, late), lost=lost, kept=t["kept"], rows=t["products"] - (J * 8 * (width + 1) - 2) * (raw // 8), products=t["products"], last=max(w[1] for s in slots for w in s[2]))


def filled(part):      # the chance that the lines of a part hold enough kept places
    n, raw, p = RAW[part][0], RAW[part][1], EG.KEEP_Q
    return sum(comb(raw, i) * p**i * (1 - p)**(raw - i) for i in range(n, raw + 1))


def row(N, f, T, g, size=2, at_once=1, online=None, private=True, reuse=True, b=10, w=8, lanes=4, first=False, merged=False):
    """size: attempts of a batch for each slot and lane. online: fewer than N parties, on wires of fewer slots. private: D' goes to its dealer, and its input comes in points.
    first: one batch of each kind with all items new, and one signature. merged: one batch makes the attempts and the next parts and gates."""
    e, c, fill = Large(N, f, g, None, w, lanes, g == 2), counts((N, f)), 1.02      # fill: groups of lines that are not full
    wide = Large(N, f, g, None, w, lanes); gate = wide.gate()      # on keys of three the wedge runs on columns for gates on bits, and on points for all else
    k2 = (online - 2 * f + 1) // 2 if online else e.k
    def fewer(n, kind, drawn=False):      # a wire of k2 slots, drawn or aimed from a place by elements
        w_, l, deg = *e._shape(kind)[:2], f + k2 - 1
        deal = e.listed(N - deg - 2, 0, deg) / e.out / k2
        return n * w_ / l * (deal + (0 if drawn else (e.k / k2 > 1) * (e.k - 1) / e.out / e.k)), n * w_ / l * (e.out - k2 * drawn) / N / k2
    a, y, e1, e2, e3 = wave(at_once)
    D, made, part = c["numbers"], {"w": a, "K": (y if reuse else a) / filled("K"), "F": a / filled("F")}, Counter()
    tied = Counter()      # bits that ties read, in a batch of attempts (True) and in one of parts
    gates, sigs = e3 * 1.002, size * e.k * e.l / a
    if first: made, gates, sigs = dict.fromkeys("wKF", e.k * e.l), e.k, 1
    res = lambda n: dict(n=n, kind="residue")
    def add(name, times, unit): part[name, 0] += times * unit[0] / 8; part[name, 1] += times * unit[1] / 8
    def line(name, times, kept, bits, p, late=False):      # adders, the dealers' bits, and the row of residues
        tied[p == "w"] += times * bits * (fill * (D - late) + late)
        times *= fill; add(name, times * kept, gate); add(name, times * bits * (D - late), e.owned(chosen=True)); add(name, times, e.mixed(D, bits))
    nonces = sum(made[p] * RAW[p][1] for p in "KF")
    line("nonces", nonces, c["nonce"]["kept"] + 1, 23, "KF"); add("nonces", 3 * nonces, e.opened())
    n = 1536 * made["w"]
    line("rounding", n, c["rounding"]["kept"], 23, "w", True)
    add("rounding", n, (e.opened(**res(23))[0], 23 / N if private else 23))
    add("rounding", 23 * n, (e.owned()[0] + 1 / N, e.owned(chosen=True)[1] if private else e.owned()[1] + 1))
    rows = prods = 0
    for p, (_, raw, J, _, dig) in RAW.items():
        s, mask, t = sorting(p), c["mask", "w" if p == "w" else "y"], made[p]
        add("sorting", t * s["kept"], gate); rows += t * s["rows"]; prods += t * s["products"]
        d = 2 * J * t * 123 / 104      # spare digits
        line("digits", d, c["digit"]["kept"], 10, p); add("digits", d * 4 + J * t * 12, e.opened())
        add("digits", J * t * sum(2**x - 1 for x in dig), e.gate(**res(10)))
        line("masks", J * t, mask["kept"], 10, p)
        add("masks", J * t * ceil(raw / 2**dig[0]), fewer(10, "residue", True) if online else e.drawn(10, "residue"))      # masks of Fetch
        if k2 < e.k: add("unpack", J * t * (sum(2**x - 1 for x in dig) + 1), fewer(10, "residue")); add("unpack", J * t * (mask["rows"] + 33), fewer(1, "wire"))      # at k2 = k the batch's own wires serve
    if online: add("unpack", 2 * made["w"] + gates, (8 * 32 * (1 + e.drawn(1, "residue", True)[0]), 8 * 32 * 2))      # tags under one secret key
    sq = (e.drawn(**res(23))[0] + e.opened(**res(23))[0], e.drawn(**res(23))[1] + 2 * 23 * e.out / N / e.k)      # a bit from a square, with root and inverse in points
    add("gate", gates * 1536 * b, sq); add("gate", gates * 1536, e.gate(**res(23)))
    kept = nonces * (c["nonce"]["products"] + 1) + n * c["rounding"]["products"] + rows
    small, dealers = sum(made[p] * RAW[p][2] for p in RAW), CODES[N, f][0]
    leaves, x = tied[True] + tied[False], None
    for share, bits, squares in ((1, leaves, 3 * b * 1536 * gates),) if merged else ((n / (n + nonces), tied[True], 0), (nonces / (n + nonces), tied[False], 3 * b * 1536 * gates)):      # a batch of attempts, and one of parts and gates
        z = e.batch(2 * share * (kept + small * 400) * sigs / e.k / e.l, (), bits * sigs, dealers, ((32.5, small * 45 * sigs / e.k), (32, squares * sigs / e.k + 1)), n_p=20)
        part["batch", 0] += z["sent"] / sigs; part["batch", 1] += z["down"] / sigs; x = x or z
    part["batch", 0] += 32 * private * dealers / N / sigs; part["batch", 1] += 32 * private * dealers / sigs      # the note that goes with an input in points
    O = online or N; pan = (e.d + 1) / O
    fet = {p: RAW[p][2] * ceil(RAW[p][1] / 2**RAW[p][4][0]) for p in RAW}
    pp, pb = sum(fet[p] + 2**RAW[p][4][0] for p in RAW), 3 * 58
    lv = sum(2 * i - 2 for i in blocks(pp)) * 32.5 + sum(2 * i - 2 for i in blocks(pb)) * 32
    share = band(1, 2**b)
    on = a * (768 + fet["w"] * 10 / 8 + 26 * 11 / 8) + y * ((fet["K"] + fet["F"]) * 10 / 8 + 32 * 11 / 8)
    ends = 32 * w + 32.5 + 2 * 64.5 + 2 * 32 * (1 + share[0])      # Open, Blind and the list of check 1; Blind and the list of checks 2 and 3
    early = (y - e3) * (at_once == 1) * (2 * blocks(pp)[0] - 2) * 32.5      # the first level runs beside the last Mark
    part["after", 0] += on + early + e3 * (lv + ends + (2 + share[0]) * 32 * (O - 1) + 4416 * pan + share[0] * share[1] * 3) + 3680 * pan
    part["after", 1] += on + early + e3 * (lv + 32 * w + 100 + (f + 2) * (64.5 + 32 * (1 + share[0])) + 4416) + a * 272      # the last term: requests
    add("kits", made["w"] * 8 * (lv + 3 * (32 * w + 33)), fewer(1, "residue", True)); add("kits", 8 * (made["w"] * 64.5 + gates * 128), e.drawn(1, "residue", True))
    add("kits", made["w"] * 8 * 32 * w * (1 - 1 / w), (1 / e.out, 1 / N))      # the blind over bits holds only one bit in each slot of a wire
    levels = len(blocks(pp))
    rounds = e1 * 4 + e2 * 7 + e3 * (6 + (at_once > 1) + levels + 3 + 1 + 2 + 1 + 3 * share[0]) - (e3 - 1)
    ahead = 1 + 3 + c["rounding"]["flag"] + sorting("w")["last"] + c["mask", "w"]["last"] + x["rounds"]      # the salts come before Deal, which is round 1, and D' opens in round 3
    before = 1 + max(c["nonce"]["flag"], c["nonce"]["top"]) + 1 + sorting("K")["last"] + c["mask", "y"]["last"] + x["rounds"]      # the salts, and one more AND, with the bit chosen
    held = (1520 * 23 + 6144 * w / lanes + sum(J * (10 * (sum(2**i for i in dig) + 1 + ceil(raw / 2**dig[0])) + 70 * w / lanes) for _, raw, J, _, dig in RAW.values()) + 8 * (lv + 3 * (32 * w + 33))) / e.k / 8e3 + (58 * 12 + 1520 + 8 * 64.5) / 8e3      # shares of wires; public values, and the single mu* of the kit
    up, down = (sum(v for (_, i), v in part.items() if i == j) / 1e3 for j in (0, 1))
    wires, wk = (kept + small * 400) / e.k / e.l, wide.work()
    secs = (3 * wires * wk["products"] + prods / e.k / e.l) / 2e10 + 3 * wires * wk["stream"] * w / 3.7e10 + (leaves * (4 + 9.5 / N) + 2 * wires * w * 5) * 14e-9
    return dict(up=up, down=down, all=N * up - (N - T) * 768 * a / 1e3, rounds=rounds, ahead=ahead, before=before, held=held, parts={k[0]: round(float(v) / 1e3, 1) for k, v in part.items() if k[1] == 0}, downs={k[0]: round(float(v) / 1e3, 1) for k, v in part.items() if k[1] == 1}, keys=e.keys, k=e.k, batch=size * e.k * e.l, secs=secs, sigs=sigs)


def grown(code, n, whole):
    """For n lines at one position: the factor on the inner additions, the numbers that each dealer enters, and the lines in use of the last group.
    A group that is not full is cut to the words that its lines read."""
    M, R, E = code
    full, rest = divmod(n, M)
    steps = len(E) + len(R) - 2      # additions of two words before the last adder; the inner sum takes len(R) - 1 of them
    best = steps * M, set(range(M)), set(range(rest))
    for u in range(1, M * (not whole) * (rest > 0)):
        for order in set(permutations(E)):
            L = S = {u * i % M for i in range(rest)}; cost = 0
            if len(S) == rest:
                for i, x in enumerate(order):
                    S = S | {(y - x) % M for y in S}; cost += len(S) * (1 if i < len(E) - 1 else len(R) - 1)
                best = min(best, (cost, S, L), key=lambda t: t[0] + 0.4 * len(R) * len(t[1]))
    cost, S, L = best
    load = [full * (1 + len(R)) + (rest > 0) * ((d in L) + sum((d + r) % M in S for r in R)) for d in range(M)]      # x1 on the lines in use, the others on S - r
    return (full * steps * M + cost * (rest > 0)) / (steps * n), load, L


def read(code, L):
    """The numbers of each dealer that the lines L read, from the matrix of the code."""
    cols = EG.columns(exact(code))
    return [sum(any(x[i] for i in L) for x in cols[d::code[0]]) for d in range(code[0])]


def link(e, a, b):
    """The link of a dealer with a numbers modulo q and b modulo p at each position. It has a tree of its own, and sums only for a modulus under which it has numbers.
    Gives its depth, bytes that it sends and that another holder receives, its list, and the two coins of the batch."""
    one, two = (e.batch(1, (), m * (23 * a + 10 * b) * e.k * e.l, m, n_rho=9 * (a > 0), n_p=20 * (b > 0)) for m in (1, 2))
    up, down = (two[k]["link"] - one[k]["link"] for k in ("up", "parts"))      # a second dealer adds one link, in the mean over all holders
    return dict(depth=one["depth"], up=e.M * up, down=down + one["listed"] / e.M, listed=one["listed"], coins=(one["up"]["link"] - up, one["parts"]["link"] - down))


if __name__ == "__main__":
    c = counts((25, 12))
    got = (c["nonce"]["kept"] - 9) / EG.KEEP_Q + 9, c["rounding"]["kept"], c["digit"]["kept"] / EG.KEEP_P, c["mask", "w"]["kept"]
    check("the code for 12 corrupt among 25 gives %.0f, %.0f, %.0f and %.0f kept bits, as printed on seeds (173, 161, 78, 156)" % got, [round(x) for x in got] == [173, 161, 78, 156])
    check("control: the code for 8 corrupt does not", round(counts((25, 8))["rounding"]["kept"]) != 161)
    check("a gate among 100 costs %.2f and %.2f bit, as printed for the engine" % Large(100, 33).gate(), [round(x, 2) for x in Large(100, 33).gate()] == [0.23, 0.08])
    print("\nKept bits: a line of a nonce, a rounding, a digit, a mask")
    SIZES = ((25, 8, 17, (2, 3, 5), dict(w=5, lanes=3)), (34, 11, 23, (2, 3), dict(w=6, lanes=3)), (50, 16, 34, (2, 3), {}), (64, 21, 43, (2, 3), {}), (100, 33, 67, (2, 3), {}))
    for N, f, *_ in SIZES:
        c = counts((N, f))
        print((N, f), "%.0f, %.0f (Q+ %d), %.0f, %.0f (%d rows), numbers %d" % (c["nonce"]["kept"] + 1, c["rounding"]["kept"], c["rounding"]["Q"], c["digit"]["kept"], c["mask", "w"]["kept"], c["mask", "w"]["rows"], c["numbers"]))
    print("sorting, and the chance that a part fills:", {p: (int(sorting(p)["kept"]), sorting(p)["caps"], round(filled(p), 4) if p != "w" else 1) for p in RAW})
    lost = sum(sorting(p)["lost"] for p in RAW)
    check("overflow in an attempt that passes: 2^%.1f" % log2(lost), log2(lost) < -70.5)
    print("Band opens at %.1f%% of the passes, on %.0f places in the mean" % (100 * band(1)[0], band(1)[1]))
    print("\nkB sent; received | after the message | rounds after it; of a batch of attempts | attempts a batch, keys, core-seconds | batches of twice the size | 2f + 1 online | four and eight at once | no K carried | first")
    for N, f, T, gs, o in SIZES:
        for g in gs:
            r, s, big = row(N, f, T, g, **o), row(N, f, T, g, online=2 * f + 1, **o), row(N, f, T, g, size=4, **o)
            many = [row(N, f, T, g, at_once=k, **o) for k in (4, 8)]; one = row(N, f, T, g, first=True, **o)
            print((N, f, g), "%.0f; %.0f | %.1f | %.1f; %d | %d, %d, %.2f | %.0f; %.0f | %.0f; %.0f | %.0f in %.1f, %.0f in %.1f | %.0f | %.1f; %.1f MB" % (
                r["up"], r["down"], r["parts"]["after"], r["rounds"], r["ahead"], r["batch"], r["keys"], r["secs"], big["up"], big["down"], s["up"], s["down"],
                *[x[k] for x in many for k in ("up", "rounds")], row(N, f, T, g, reuse=False, **o)["up"], one["up"] / 1e3, one["down"] / 1e3))
    print("one batch for attempts and the next parts and gates: kB sent; received on pair keys, sent on keys of three, and at twice the size")
    for N, f, T, gs, o in SIZES:
        r, s, big = row(N, f, T, 2, merged=True, **o), row(N, f, T, 3, merged=True, **o), row(N, f, T, 2, size=4, merged=True, **o)
        print((N, f), "%.0f; %.0f | %.0f | %.0f; %.0f | links and checks bring %.2f of the download, %.2f in two batches" % (r["up"], r["down"], s["up"], big["up"], big["down"], r["downs"]["batch"] / r["down"], row(N, f, T, 2, **o)["downs"]["batch"] / row(N, f, T, 2, **o)["down"]))
    short = 1 - sum(comb(123, i) * EG.KEEP_P**i * (1 - EG.KEEP_P)**(123 - i) for i in range(104, 124))
    print("123 lines give 104 digits but for %.0e; a first batch fills all positions with" % short, [round((filled("K") * filled("F"))**(Large(N, f, 2, None, **o).k * o.get("lanes", 4)), 2) for N, f, T, gs, o in SIZES])
    print("memory for a ready attempt, with one bit for a line of a part, kB:", [round(row(N, f, T, 2, **o)["held"], 1) for N, f, T, gs, o in SIZES])
    for N, f, T in ((50, 16, 34), (100, 33, 67)):
        r = row(N, f, T, 2); print("\nparts", N, "sent", r["parts"], "received", r["downs"])
        print("   rounds of a batch of parts %d; all parties send %.1f MB and receive %.1f" % (r["before"], r["all"] / 1e3, N * r["down"] / 1e3))
        print("   public D' and lists: %.0f received; gates of 9 bits: %.0f sent" % (row(N, f, T, 2, private=False)["down"], row(N, f, T, 2, b=9)["up"]))
        print("   online parties: kB sent on pair keys and keys of three", [(O, round(row(N, f, T, 2, online=O)["up"]), round(row(N, f, T, 3, online=O)["up"])) for O in range(2 * f + 1, 2 * f + 18, 4)])
    print()
    _, load, L = grown(CODES[100, 33], 10, False)
    check("ten lines among 100 read %d to %d numbers of a dealer, as the matrix of the code says" % (min(load), max(load)), load == read(CODES[100, 33], L))
    check("control: the lines one place further do not", load != read(CODES[100, 33], {(i + 1) % 97 for i in L}))
    e = Large(50, 16); x = e.batch(1, (), 48 * (23 + 4 * 10) * e.k * e.l, 48, n_p=20)
    same = lambda z: abs(48 / 50 * z["up"] + z["coins"][0] - x["up"]["link"]) + abs(48 * (z["down"] - z["listed"] / 50) + z["coins"][1] - x["parts"]["link"]) < 1e-6
    check("48 equal links add up to the link of a batch among 50", same(link(e, 1, 4)))
    check("control: links with a second number modulo q do not, at depth %d for %d" % (link(e, 2, 4)["depth"], x["depth"]), not same(link(e, 2, 4)))
    print("key generation, kB sent by the busiest dealer of lines; received by a holder that reads all lists, with groups cut to the words that the lines in use read, and with whole groups | depths of the trees of cut groups")
    for N, f, T, gs, o in SIZES:
        e, c = Large(N, f, 2, None, **o), counts((N, f)); dealers, out = CODES[N, f][0], []
        per = 5 * ceil(2816 / EG.KEEP_P * 1.03 / (e.k * e.l) / 5); n = per * e.k * e.l      # coefficients at a position, and in all
        for whole in (False, True):
            (gq, q, _), (gp, p, _) = grown(CODES[N, f], per // 5, whole), grown(CODES[N, f], per, whole)      # additions over those of a full group, and numbers by dealer
            nq, np_, links = sum(q) / (per // 5), sum(p) / per, [link(e, a, b) for a, b in zip(q, p)]      # one batch has no turns: dealer j holds entry j in each group
            inner = len(CODES[N, f][2]) + len(CODES[N, f][1]) - 2
            kept = c["key"] + inner * ((gq - 1) * 25 / 5 + (gp - 1) * 12)
            dealt, wide = [(nq * 23 / 5 + np_ * 10, e.owned(chosen=True)), (1, e.mixed(nq, 23 / 5)), (1, e.mixed(np_, 10))], e.opened(23, "residue")
            units = [(kept, e.gate()), (2, e.drawn(23, "residue")), (3, e.gate(23, "residue")), (2, wide), (0.2, (wide[0], 23 / N)),      # cubes open to all, and step 2 toward a dealer
                     (10, e.opened()), (1, e.unpack(33, "residue"))]
            x = e.batch(2 * n * kept / e.k / e.l + sum(z["depth"] for z in links) / e.k, (), 0, None, ((32.5, n / e.k), (32, 4 * n / e.k)))      # the check, with the rows of all trees
            up, down = (n * sum(t * u[i] for t, u in units) / 8 + 1536 * 23 / 8 + 32 + x[k] + links[0]["coins"][i] for i, k in ((0, "sent"), (1, "down")))      # with t and rho
            cq, cp = (N * e.k * e.l * (b * e.owned(chosen=True)[0] + e.mixed(1, b)[0]) / 8 for b in (23, 10))      # what a dealer lists for one number at each position
            up += max(a * cq + b * cp + z["up"] for a, b, z in zip(q, p, links))
            down += n * sum(t * u[1] for t, u in dealt) / 8 + sum(z["down"] for z in links) - (dealers == N) * min(z["listed"] for z in links)
            notes = min(dealers, per // 5)      # the dealers that enter a number in points note 32 bytes
            out += [(up + 32) / 1e3, (down + 32 * notes) / 1e3]
            depths = depths if whole else dict(sorted(Counter(z["depth"] for z in links).items()))
        print((N, f), "%.0f; %.0f | %.0f; %.0f |" % tuple(out), depths)
    sys.exit(1 if bad else 0)
