"""A cheaper batch for Yedoma: bytes, rounds and work, in the units of exact_seeds_costs.py and exact_rounds_costs.py.

Run:  python3 exact_coarse_costs.py              (about ten minutes)
      python3 exact_coarse_costs.py --controls   leaves out the second sorting and the fetch of dropped digits, holds the place in each name of a pool of nonces at 10 bits, starts early numbers at round 0,
                                                 takes the leaders from lines modulo p among 10, tests K after each pass on w and joins products one by one; the six counts by hand must then fail
lay(R, M, f, slots, ...) puts the loads of coarse lines into the name space R of exact_rounds_costs.py, and lift(R) takes them out again. model() gives R and the rows.
"""
import contextlib
import inspect
import io
import sys
from collections import Counter
from functools import lru_cache
from math import ceil, comb, log2
from pathlib import Path

import _exact_coarse as XC
import _exact_gates as EG

HERE, bad, WRONG = Path(__file__).resolve().parent, [], "--controls" in sys.argv
# For each setting: code, cuts, window, radix, attempts in a pool and blocks, for the rounding and for nonces.
POOLS = {(3, 1, 1): (("leaders 1", (13,), 4, True, 4, 16), ("leaders 1", (10,), 11, False, 8, 16)),
         (5, 2, 1): (("leaders 2", (12,), 4, True, 4, 8), ("leaders 2", (9,), 11, False, 8, 16)),
         (9, 4, 1): (("9,4:base", (11, 12), 4, True, 4, 1), ("9,4:base", (8, 8), 11, False, 4, 1)),
         (13, 6, 1): (("13,6:3,7,10", (10,) * 7, 3, True, 4, 1), ("13,6:3,7,10", (6, 7, 8, 7, 8, 7, 8), 11, False, 8, 1)),
         (17, 8, 1): (("17,8:base", (10, 10, 12), 4, True, 8, 1), ("17,8:base", (6, 7, 8), 11, False, 8, 1)),
         (25, 12, 1): (("25,12:2,5,9", (8, 10, 11, 11, 10, 11), 4, False, 8, 1), ("25,12:2,5,9", (4, 6, 7, 7, 6, 7), 11, False, 8, 2)),
         (4, 1, 2): (("leaders 1", (13,), 4, True, 4, 16), ("leaders 1", (10,), 11, False, 8, 16)),
         (7, 2, 3): (("leaders 2", (12,), 4, True, 4, 8), ("leaders 2", (9,), 11, False, 4, 8)),
         (10, 3, 4): (("10,3:4,6,9", (10, 11, 11, 11, 11), 3, True, 4, 1), ("10,3:4,6,9", (5, 8, 8, 8, 8), 11, False, 4, 1)),
         (13, 4, 5): (("13,4:3,5,8b", (10, 11, 10, 11, 11), 3, True, 7, 1), ("13,4:3,5,8b", (7, 8, 5, 8, 8), 11, False, 7, 1)),
         (25, 8, 9): (("25,8:2,3,7", (10, 10, 11, 10, 11), 4, True, 4, 2), ("25,8:2,3,7", (5, 6, 8, 6, 8), 11, False, 4, 2))}
HALVES = (26, 18, 14, 77)      # slots if the fresh part is three halves: K has 896 places and F has 384
passes = lambda n: (1048183 / 2**20) ** n
# ahead() of exact_seeds_costs.py prices a unit of 'joined' as 57 local products of bits. Under weights by pairs each product is local, and only the sums of its factors take such a unit.
JOIN = 1 if WRONG else 57
joined = lambda x: x["products"] / JOIN + x["merged"]
EG.DIGITS.update({896: (5, 5), 384: (5, 4)})


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def pools(cell, parts, bits, spread, names=None, early=False, ahead=False):
    """Counts for one place of w and for one place of a nonce, and for the second sorting of each part. names: bits of a place of a nonce, if these are more than its part needs.
    early: the numbers of the rounding that absorb nothing enter with the nonces. ahead: they enter one round before D'. 'plain' marks what lies on codes with no leaders."""
    (cw, cy), out, plain = POOLS[cell], {}, not POOLS[cell][0][0].startswith("lead")
    n = cy[4]; sizes = (parts[2][0],) * n + (parts[1][0],) * max(1, round(0.316 * n)) if len(parts) == 3 else (1280,) * max(1, n // 2)
    for kind, cfg, sz in (("y", cy, sizes), ("w", cw, (1536,) * cw[4])):
        more = dict(names=10 if WRONG else names) if kind == "y" else dict(early=-(out["y"]["end"] if early else ahead) * (plain and not WRONG))
        r = XC.pool_counts(cfg[0], cfg[1], kind, cfg[2], cfg[3], sz, cfg[5], 6, spread and kind == "w", bits, **more); by, N = r["by"], sum(sz)
        gone = by["fetch", "kept"] * WRONG
        out[kind] = dict(kept=(by["kept"] - gone) / N, open1=by["open1"] / N, open2=by["open2"] / N, in_q=r["numbers"] / N, products=r["rows"] / N,
                         joined=joined(dict(products=by["products"], merged=r["merged"])) / N, lines=r["N"] / N, plain_q=plain * r["numbers"] / N, plain_lines=plain * (kind == "y") * r["N"] / N, group=plain * XC.NAMED[cfg[0]]["t"] * XC.NAMED[cfg[0]]["M"], end=r["end"], last=r["last"], J=r["J"], r=r)
        for size, J in parts:
            reach = [x for x, s in zip(r["reach"], sz) if s == size]
            if reach:
                cp = [XC.compact_counts(x, J, 22 if size == 1536 else 21 if size == 1280 else 20) for x in reach]
                out[size] = {k: sum(x[k] for x in cp) / len(cp) * (not WRONG) for k in ("kept", "rows", "products", "merged")}; out[size]["last"] = max(x["last"] for x in cp)
    return out


KEYS = ("kept", "open1", "open2", "in_q", "products", "joined", "plain_q", "plain_lines")
def loads(cell, code, parts, uses, bits=77, spread=False):
    """Places for these uses of the parts (size, slots), by kind, with the keys of load() in exact_seeds_costs.py. code: the key of the code modulo p."""
    x, pc, t = pools(cell, parts, bits, spread), EG.place_counts(*code), Counter()
    for (n, J), u in zip(parts, uses):
        y = x["w" if n == 1536 else "y"]
        for k in KEYS: t[k] += n * u * y[k]
        t["group_q"] += u * y["group"]; t["grouped"] += u * bool(y["group"])      # numbers in a group of lines, for each part on a code with no leaders
        if n == 1536: t["open_q"] += n * u * (not POOLS[cell][0][0].startswith("lead"))
        else: t["lines"] += n * u * y["lines"]
        t["kept"] += u * x[n]["kept"]; t["products"] += u * x[n]["rows"]; t["joined"] += u * joined(x[n])
        for b in EG.DIGITS[n]:
            for k in ("kept", "open1", "open2", "products", "in_p", "prod_p"): t[k] += u * J * pc["digit", b].get(k, 0)
            t["open1"] += u * J * b
        for k, v in XC.mask_counts(code, "w" if n == 1536 else "y").items(): t[k] += u * J * v * (k != "last")
    return t


def rounds(cell, code, parts, bits=77, spread=False):
    """Rounds of the program: all in one batch, and with parts made ahead."""
    x = pools(cell, parts, bits, spread); m = XC.mask_counts(code, "w")["last"]; plain = not POOLS[cell][0][0].startswith("lead")
    w = lambda **o: plain + pools(cell, parts, bits, spread, **o)["w"]["last"] + x[1536]["last"] + m      # plain: the round of D'
    return x["y"]["end"] + w(early=True), max(plain + w(ahead=True), x["y"]["last"] + max(x[n]["last"] for n, _ in parts[1:]) + m)


def lay(R, M, f, slots, halves=False, first=False, spread=None, anew=False):
    """halves: the fresh part is three halves. first: K is spent only if w and F pass. anew: each use of K has a mask set of its own."""
    Y, cell = R["Y"], (M, f, slots); keep = R.setdefault("_kept", {k: Y[k] for k in ("load", "ahead", "batch", "parts_of", "MAIN")} | {"_" + k: R[k] for k in ("SLOTS", "MAIN", "again")})
    spread = slots > 1 if spread is None else spread
    nK, nF = (896, 384) if halves else (768, 512); main = HALVES if halves else keep["MAIN"]; share = passes(nF) if first else 1
    parts_of = lambda J, reuse: [(1536, J[0])] + ([(nK, J[1]), (nF, J[2])] if reuse else [(1280, J[1])])
    mixed = Y["led"](M, f) and not POOLS[cell][0][0].startswith("lead")      # among 10 coarse lines have no leaders, while exact lines and lines modulo p keep theirs
    def ahead(M, f, t, gates, slots, everywhere=False):
        assert not everywhere
        u, d, w = keep["ahead"](M, f, t, gates, slots); keys = comb(M - 1, f); known = ((M - 1) * comb(M - 2, f) + keys) / M
        gone = 1.6 * t["in_p"] * (known - keys / f) * WRONG
        return u, d, w + (t["plain_q"] * 40 / 23 * known - 40 * t["plain_lines"] * keys + gone) * (1.5 if slots > 1 else 1) / Y["CO"].AES
    Y.update(parts_of=parts_of, MAIN=main, ahead=ahead if mixed else keep["ahead"], batch=(lambda *a, **o: keep["batch"](*a, **o | dict(rows_q=True))) if mixed else keep["batch"],
             load=lambda code, J, reuse, a, y: loads(cell, code, parts_of(J, reuse), (a, y * share, a) if reuse else (a, a), min(J[-1], 84) if len(J) == 3 else J[-1], spread)
             + Counter({k: v * y * (1 - share) * anew * reuse for k, v in R["again"](code).items()}))
    R.update(MAIN=main, SLOTS=((26, 24, 64), (main[1], nK // 32, 32), (main[2], nF // 32, 32)), share=share,
             again=lambda code: Counter({k: v * main[1] / 17 for k, v in keep["_again"](code).items()}))
def lift(R):
    for k, v in R.get("_kept", {}).items(): (R if k[0] == "_" else R["Y"])[k.lstrip("_")] = v


def model():
    sys.argv = sys.argv[:1]
    R = {"__file__": str(HERE / "exact_rounds_costs.py"), "__name__": "rounds"}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE / "exact_rounds_costs.py").read_text().split('\nif __name__ == "__main__":')[0], R)
    Y = R["Y"]; like = lambda M, f: Y["LIKE"].get((M, f), (M, f))
    text, plain, counts = (HERE / "exact_seeds_costs.py").read_text(), Y["after"], Y["part_counts"]
    text = text[text.index("def after("):text.index("def led(")]      # with F before K, the steps on K and check 1 follow a pass on w and F
    for a, b in (("    share, mean =", "    yk = y * (1 if WRONG else REACH)\n    share, mean ="), ("a * jw + y * jy", "a * jw + yk * rows[1][0] + y * rows[2][0]"), ("k == 1: verdict(y,", "k == 1: verdict(yk,"), ("2 * y + 2 * e3", "y + yk + 2 * e3"),
                 ("send(y, fetch(rows[1:], 1), fetch(rows[1:], slots))", "send(yk, fetch(rows[1:2], 1), fetch(rows[1:2], slots)); send(y, fetch(rows[2:], 1), fetch(rows[2:], slots))"), ("(y - e3)", "(yk - e3)")):
        assert a in text, a; text = text.replace(a, b)
    exec(text, Y.update(WRONG=WRONG, REACH=passes(512)) or Y); staged, Y["after"] = Y["after"], plain
    text, named = inspect.getsource(EG.sort), dict(vars(EG))      # the same sorting, with a name for the products that give the rank in a block
    for a, b in (("        rho = [c.place(", "rank"), ("        rho = [c.xor(", "slot place")):
        assert text.count(a) == 1, a; text = text.replace(a, f"        c.part = {b!r}\n{a}")
    exec(text, named)
    @lru_cache(None)
    def ranks(n, J, bits):
        s, c = EG.sort_counts(n, J, bits), EG.Circuit(1); named["sort"](c, [(0, 0)] * n, [[(0, 0)] * (11 if n == 1536 else 10)] * n, J, s["g"], list(s["fan"]), s["caps"], s["late"])
        return c.count["rank", "products"]
    def by_pairs(*c, **o):
        """A row of exact_seeds_costs.py whose sorting joins its products by the rule of the pools."""
        def parts(M, f, n, J, bits=77):
            x, s = counts(M, f, n, J, bits), EG.sort_counts(n, J, bits); B, cap = n // s["g"], s["caps"][0]
            return dict(x, sort=dict(x["sort"], rows=s["rows"] - ranks(n, J, bits) + B * cap, products=joined(dict(products=s["products"], merged=(2 + cap) * J * B + n * (12 if n == 1536 else 11)))))
        Y["part_counts"] = parts; x = Y["row"](*c, **o); Y["part_counts"] = counts; return x
    def row(M, f, T=None, slots=1, halves=False, first=False, **o):
        """A row of exact_seeds_costs.py on the loads of coarse lines. first: F is tested in a stage of its own, before K."""
        lay(R, M, f, slots, halves, first, slots > 1 and (T or M) == M); Y["after"] = staged if first else plain
        J = o.pop("J", Y["MAIN"]); reuse = o.get("reuse", True); x = Y["row"](M, f, T, slots, J=J, **o); Y["after"] = plain
        base = x["ahead"] - (lambda pc: pc["nonce"]["top"] + pc["rounding"]["open_q"] + pc["rounding"]["flag"] + EG.part_counts(*like(M, f), 1536, J[0], J[-1])["rounds"])(EG.place_counts(*like(M, f)))
        one, two = rounds((M, f, slots), like(M, f), Y["parts_of"](J, reuse), J[-1], slots > 1 and (T or M) == M)
        x.update(ahead=base + one, split=base + two)
        if first: x["rounds"] += (2 if (T or M) > 3 * f else 3) * Y["wave"](1)[1] * R["share"]
        lift(R); return x
    EG.FANS.update({896: EG.FANS[768][:1], 384: EG.FANS[512][:1]})
    old_sort = EG.sort_counts; EG.sort_counts = lambda n, J, bits=77: old_sort({896: 768, 384: 512}.get(n, n), J, bits)      # only the count of rounds of the base form reads it
    return R, Y, like, row, by_pairs, ranks


if __name__ == "__main__":
    R, Y, like, row, by_pairs, ranks = model()
    print("Controls")
    got = [round(Y["row"](*c, **o)["up"]) for c, o in (((17, 8), {}), ((25, 8), dict(slots=9, approve=True)))]
    lay(R, 17, 8, 1); lift(R); back = round(Y["row"](17, 8)["up"])
    check(f"without the loads of coarse lines the rows are the printed ones: {got}, and again after a change and its return: {back}", got == [285, 46] and back == 285)
    x = pools((17, 8, 1), [(1536, 26), (768, 17), (512, 15)], 77, False); J, N = x["w"]["J"], x["w"]["r"]["N"]
    line, slot = 14 + 15 + 2 * 14 - 1 + 2 + 7 + 11 - 1, 22 * 17 + (12 + 7) * 18 + 84 + 17 + 11 + 16
    hand = (N * line + J * slot + sum(v for k, v in x["w"]["r"]["by"].items() if isinstance(k, tuple) and k[1] == "kept" and (k[0].startswith("wide") or k[0] == "mend")) - 2 * sum(J - r for r in x["w"]["r"]["reach"])) / (8 * 1536)
    check("a place of w among 17 keeps %.1f bits in its pool, by hand %.1f, and the second sorting %.0f for an attempt" % (x["w"]["kept"], hand, x[1536]["kept"]), abs(x["w"]["kept"] - hand) < 0.1 and x[1536]["kept"] > 2000)
    z = [pools((17, 8, 1), [(1536, 26), (1280, 20)], 77, False, n)["y"]["r"] for n in (None, 12)]; got = [y["by"]["names", "kept"] / y["J"] for y in z]
    check("a wide slot for four parts of 1,280 places keeps %d bits for names, and %d on twelve bits of a place; by hand 11 + 8 and 12 + 8" % tuple(got), got == [19, 20])
    got = [pools(c, [(1536, 26), (896, 18), (384, 14)], 77, False, **o)["w"]["last"] for c in ((17, 8, 1), (25, 12, 1)) for o in ({}, dict(early=True), dict(ahead=True))]
    c = (EG.Circuit if WRONG else XC.Early)(1); w = c.mul(c.every([(0, -9)] * 9 + [EG.ONE]), (0, 1))      # four rounds of products from round -9 end before round 1
    check("inner adders that run beside the nonces shorten a pool of roundings from %d to %d rounds among 17 (%d with parts made ahead) and from %d to %d among 25 with 12 corrupt (%d), and a product of early wires is not late" % tuple(got), got[1] <= got[2] < got[0] and got[4] <= got[5] < got[3] and w[1] == 2)
    lay(R, 10, 3, 4); got = [Y["ahead"](10, 3, Counter(t), 0, 4)[2] * Y["CO"].AES / 1e3 for t in (dict(in_p=3e3), dict(in_q=69e2, lines=1e2), dict(in_q=46e2, lines=1e2, plain_q=46e2, plain_lines=1e2))]; lift(R)
    hand = [1.5 * x / 1e3 for x in (3e3 * 58.8 + 1.6e3 * 84, 69e2 * 58.8 + 40e2 * 84, (46e2 + 80e2) * 58.8)]      # 84 seeds at a party, and 58.8 under a value that one party knows
    check("among 10 a hundred lines modulo p, exact lines and coarse lines on two numbers take %.0f, %.0f and %.0f kbit of stream, by hand %.0f, %.0f and %.0f" % (*got, *hand), all(abs(a / b - 1) < 1e-6 for a, b in zip(got, hand)))
    got = [row(*c, **o)["post"] - row(*c, False, True, **o)["post"] for c, o in (((25, 8, 25, 9), dict(approve=True)), ((25, 8, 17, 9), {}))]
    hand = [1.6226 * (1 - 0.8254) * x / 1e3 for x in (17 * 11 / 8 + 24 * 64.5, 17 * 11 / 8 + 17 * 24 * 10 / 8 + (2 * Y["blocks"](1400, 4)[0] - 2) * 32.5)]
    check("F before K saves %.2f kB after the message among 25 and %.2f with 17 online, by hand %.2f and %.2f" % (*got, *hand), all(abs(a - b) < 0.01 for a, b in zip(got, hand)))
    unit = Y["ahead"](17, 8, Counter(joined=1), 0, 1)[2] * Y["CO"].GF
    check("a unit of joined work is %.0f local products, and the pools divide by %d" % (unit, JOIN), abs(unit - JOIN) < 0.01)
    if WRONG:
        print(len(bad), "checks fail"); sys.exit(len(bad) != 6)
    tail = lambda n, J, k: EG.tail(n, EG.NEAR[k], J)
    for name, ps in (("three kept polynomials", ((1536, 26, "w"), (768, 17, "y"), (512, 15, "y"))), ("three halves", ((1536, 26, "w"), (896, 18, "y"), (384, 14, "y")))):
        own = sum(tail(*p) for p in ps); full = 3 * 2.0**-76.9      # checked below
        least = (0.1954 * own + full * (3 + 3.9) / 3) * 2**70      # earlier pools that read a kept part: 3.9 for an attempt at most, in the mean
        check(f"{name}: slots of the test overflow with 2^{log2(own):.1f} on a pass, a pool is full with 2^{log2(full / 3):.1f}, releases lie within 2^{log2(least / 0.1946) - 70:.1f}, and within 2^-70 from a pass rate of {least:.3f}", least < 0.17)
    print("\nTable 1. One place: code; cuts; window; wide slots for a pool; kept and opened bits in the pool, second sorting, entered bits | base form: line with flags, sorting, entered | kbit for an attempt, base form and coarse lines | rounds")
    for (M, f, s), (cw, cy) in POOLS.items():
        x, pc = pools((M, f, s), [(1536, 26), (768, 17), (512, 15)], 77, s > 1), EG.place_counts(*like(M, f))
        old = Y["ahead"](M, f, Y["load"](like(M, f), Y["MAIN"], True, 1, 0.316), 0, s)[0] * 8e-3
        lay(R, M, f, s); new = Y["ahead"](M, f, Y["load"](like(M, f), Y["MAIN"], True, 1, 0.316), 0, s)[0] * 8e-3; lift(R)
        z = lambda y: y["kept"] + y["open1"] + y["open2"]
        print((M, f, s), "w:", cw[0], cw[1], cw[2], "radix" * cw[3], f"{x['w']['J']} for {cw[4]}; {z(x['w']):.1f}, {x[1536]['kept'] / 1536:.1f}, {x['w']['in_q']:.0f} | {pc['rounding']['kept']:.0f}, 8.0, {pc['rounding']['in_q']:.0f}",
              "|| y:", cy[1], cy[2], f"{x['y']['J']} for {cy[4]}; {z(x['y']):.1f}, {x[512]['kept'] / 512:.1f}, {x['y']['in_q']:.0f} | {pc['nonce']['kept'] + pc['nonce']['open1']:.0f}, 7.9, {pc['nonce']['in_q']:.0f}", f"|| {old:.1f}, {new:.1f}",
              "| E, Qc:", [(y["r"]["P"]["E"], y["r"]["P"]["K"], y["r"]["P"]["tight"], y["r"]["P"]["safe"]) for y in (x["w"], x["y"])], "| fan, caps, late:", [(y["r"]["fan"], y["r"]["caps"], y["r"]["late"]) for y in (x["w"], x["y"])], flush=True)
    print("\nShapes of pools of nonces, for two polynomials and for three halves: parts F, parts K: lines, wide slots, fan, caps, caps on prefixes. Then blocks and nodes of the second sorting")
    worst = 0
    for cell, (cw, cy) in POOLS.items():
        code, n = XC.NAMED[cy[0]], cy[4]; P = XC.plan(code, cy[1], "y", cy[2], False)
        for nF, nK in ((512, 768), (384, 896)):
            for m in sorted({int(0.316 * n), ceil(0.316 * n), n}):
                L = XC.layout(code, P, "y", ceil((n * nF + m * nK) / EG.KEEP_Q) + 70, cy[5], 6, 77, 82); worst = max(worst, L["delta"])
                print(cell, nF, n, m, ":", L["N"], L["J"], L["fan"], L["caps"], L["late"])
        x = pools(cell, [(1536, 26), (896, 18), (384, 14)], 77, cell[2] > 1); worst = max(worst, x["w"]["r"]["delta"], x["y"]["r"]["delta"])
        print(cell, "second sorting:", sorted({(j, y["g"], y["fan"]) for k, j, wd in (("w", 26, 22), ("y", 18, 20), ("y", 14, 20)) for r in x[k]["r"]["reach"] for y in [XC.compact_counts(r, j, wd)]}), flush=True)
    check("the sum over all caps of a pool is at most 2^%.2f in these shapes, which have a margin of 70 lines" % log2(worst), worst < 2**-76.9)
    line = lambda r: "%.0f; %.0f | %.1f | %d, %d | %.2g" % (r["up"], r["down"], r["rounds"], r["ahead"], r["split"], r["secs"])
    print("\nProducts that give the rank in a block, in the sorting of the main file for w, K and F:", [ranks(n, J, 77) for n, J in ((1536, 26), (768, 17), (512, 15))])
    print("\nTable 2. kB sent; received | rounds after the message | rounds of a batch, with parts made ahead | core-seconds: base form || coarse lines || and three halves || coarse lines and F before K || eight at once: base form, coarse lines with three halves || core-seconds of the base form, with products joined as in the pools, and the change")
    for M, f, T, s in [(M, f, M, s) for M, f, s in POOLS] + [(4, 1, 3, 2), (10, 3, 7, 4), (13, 4, 9, 5), (25, 8, 17, 9)]:
        o = dict(approve=True) if s > 1 and T == M else {}
        print((M, f, T, s), line(Y["row"](M, f, T, s, **o)), "||", line(row(M, f, T, s, **o)), "||", line(row(M, f, T, s, True, **o)), "||", line(row(M, f, T, s, False, True, **o)),
              "|| %.0f, %.0f" % (Y["row"](M, f, T, s, k=8, **o)["up"], row(M, f, T, s, True, k=8, **o)["up"]),
              "|| %.3g; %+.0f%%, %+.0f%%" % (z := by_pairs(M, f, T, s, **o)["secs"], *[100 * (row(M, f, T, s, h, **o)["secs"] / z - 1) for h in (False, True)]), flush=True)
    print("\nTable 3. Fewer rounds, within 4.5, 5, 6, 8 and 12 rounds; three rounds within 3.1, 3.3, 3.5 and 4: base form, then coarse lines and all levers")
    for c in ((4, 1, 4, 2), (10, 3, 10, 4), (13, 4, 13, 5), (25, 8, 25, 9), (4, 1, 3, 2), (10, 3, 7, 4), (13, 4, 9, 5), (25, 8, 17, 9), (3, 1, 3, 1), (5, 2, 5, 1), (9, 4, 9, 1), (17, 8, 17, 1), (25, 12, 25, 1)):
        def both():
            res, tri = R["plans"](*c), [R["three"](*c, k, e, ah) for k in range(1, 31) for e in range(k + 1) for ah in (False, True)]
            return res, tri
        say = lambda res, tri: " | ".join(R["show"](R["pick"](res, r)) for r in (4.5, 5, 6, 8, 12)) + " ; " + " | ".join(R["show"](R["pick"](tri, r)) for r in (3.1, 3.3, 3.5, 4))
        old = say(*both()); best = None
        lay(R, c[0], c[1], c[3], False, False, False); a, tri = both()
        lay(R, c[0], c[1], c[3], True, False, False); b = R["plans"](*c)
        lay(R, c[0], c[1], c[3], False, True, False, True); d = [x for x in R["plans"](*c) if x["at"].startswith("whole")]; lift(R)
        print(c, old, "\n      coarse lines:", say(a, tri), "\n      all levers:  ", say(a + b + d, tri), flush=True)
    sys.exit(1 if bad else 0)
