#!/usr/bin/env python3
"""Beside the changes of the engine (proofs/glaze-menu.md): the base of Y with hashed projections and nonces ahead, and the counts on roads not taken (Table E4).
Run: python3 glaze_menu_engine_roads.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute)

kB sent; received by one party (mean rounds), by the count of _glaze_menu_engine.py. That count sends nonces ahead only with words, so the base takes words and keeps the openings that Y admits.
Masks on the roads are lower bounds for plans of the form of section 6. With w wires the terms 1, wires and products of two span 2 + w (w + 1) / 2 dimensions at most, since w - 1 of them repeat others.
Each factor L adds 1 + w (w - 1) / 2 at most, since L and L times a wire are terms already. A plan needs one dimension for each value of its sum.
The bounds take sums that are linear in bits, with the printed counts of values for 6 to 19 bits, which need not be the least.
Classes with a smaller L come from the fit of _lasting_fit.py, at the least rows that meet the conditions of a class of Y.
Controls: the count with no change returns the cells of row 44 in glaze_menu_engine.out and of row 401 in glaze_menu_sharing.out, each printed plan lies within the bound on its values and passes it without the factors, and the fit returns the cut of each class.
"""
import _glaze_menu as menu
import _lasting_samples_relation as relation
from _glaze_menu_engine import *

by, show = {r.no: r for r in menu.ROWS + menu.MENU}, menu.show
ROUNDS, HASHED = (16, 18, 22, 26), Eng(0, 0, 0, 0, 0, 1)
as_y = lambda x: x["at_once"] == 99 or x["at_once"] == 2 and x["j"] == 1 and x["R"] <= 4
ahead = lambda r: [x for x in firsts_e(r, True, HASHED._replace(words=1), aheads=(1,)) if as_y(x)]
cells = lambda found: [best(found, m) for m in ROUNDS]
reach = lambda w, f: 2 + w * (w + 1) // 2 + f * (1 + w * (w - 1) // 2)
least_masks = lambda count: min(w + f for w in range(1, 12) for f in range(12) if reach(w, f) >= count)
masks = lambda name: wired.shape(name, 64)[0] - 3
printed = lambda count, rounds: min(masks(x) for x, v in wired.PLANS.items() if v[3] == rounds and v[5] >= count)


def pool_bytes(r, x, eng, classes=None, hashed=None):
    """Bytes of the session of a cell, on other classes or with other projections."""
    old, levers.CLASSES = levers.CLASSES, classes or levers.CLASSES
    prog = next(p for p in programs(r.chain, r.comb, eng) if p[0] == x["program"])
    out = session.__wrapped__(r, x["k"], x["j"] * x["stages"], x["groups"], prog, eng, x["node"], 1.0, x["key"], x["hashed"] if hashed is None else hashed)[0]
    levers.CLASSES = old
    return np.array(out)


@functools.cache
def fitted(cap, dmax, hashed, rows=None):
    """The class at these rows, or at the least rows that meet all conditions."""
    goal = levers.bounds(dict(slots=cap, hashed=hashed))
    for m in [rows] if rows else itertools.count(ceil(-goal[0] / log2(dmax + 1))):
        y = levers.fitter.fit(cap, 32, dmax, m, *goal[:2])
        if rows or y and not levers.fitter.failed(dict(y, hashed=hashed), *goal):
            return dict(y, hashed=hashed)


if __name__ == "__main__":
    ok = []
    def check(holds, text): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text, flush=True)
    print("1. row, form | first signature, pools repeat, within 16; 18; 22; 26 rounds")
    for no, first_ in ((44, "725; 427, 594; 361, 485; 317, 452; 308"), (401, "724; 429, 593; 361, 483; 317, 451; 308")):
        r = by[no]
        plain, hashed, both_, whole = firsts_e(r, True, NONE, aheads=(1,)), firsts_e(r, True, HASHED, aheads=(1,)), ahead(r), firsts_e(r, True, ALL, aheads=(1,))
        key = lambda found: {(tuple(x["cost"]), x["rounds"]) for x in found}
        check(", ".join(show(x).split(" (")[0] for x in cells(plain)) == first_ and len(both_) == 2 * len(hashed) and key(hashed) <= key(both_),
              "control, %d as Y | %s; each of its %d ways with either projection comes once more with nonces ahead" % (no, "; ".join(map(show, cells(plain))), len(hashed)))
        for name, found in (("hashed projections", hashed), ("and nonces ahead", both_), ("all changes", whole)):
            print("     %d, %s | %s" % (no, name, "; ".join(map(show, cells(found)))))
        print("     %d, all changes against the line with nonces ahead save, both ways, %% | %s" % (no, "; ".join("%.1f" % (100 - 100 * sum(x["cost"]) / sum(y["cost"])) for x, y in zip(cells(whole), cells(both_)))))
    r = by[44]
    later = [often_e(r, m, NONE) for m in (7.5, 10)]
    more = [pool_bytes(r, dict(x, key=False), NONE, hashed=True) - pool_bytes(r, dict(x, key=False), NONE, hashed=False) for x in later]
    check(all(min(x) > 0 for x in more), "a set that signs often makes its session ahead, so a round saved there does not count, and hashed projections add %s kB to it: the cells stay %s" % (" and ".join("%.1f; %.1f" % tuple(x / 1e3) for x in more), "; ".join(map(show, later))))
    best_ = cells(firsts_e(r, True, ALL, aheads=(1,)))
    more = lambda x, eng: (pool_bytes(r, x, eng, hashed=True) - pool_bytes(r, x, eng, hashed=False)) / 1e3
    check(all(max(more(x, ALL)) < 2 for x in best_), "with all changes hashed projections add to a session on row 44, in these four cells: %s" % ", ".join("%.2f; %.2f" % tuple(more(x, ALL)) for x in best_))
    print("2. Roads at a chain of 18")
    over = lambda f: sum(reach(1 + v[0] + len(v[1]), f * len(v[2])) < v[5] for v in wired.PLANS.values())
    check(over(1) == 0 < over(0), "4 to 10 masks reach %s values at most, and no printed plan passes its bound; control, %d plans pass the bound with no factor" % (", ".join(str(max(reach(n - f, f) for f in range(n))) for n in range(4, 11)), over(0)))
    one = printed(values(18), 4)
    split_ = {a: least_masks(values(a)) + least_masks(values(18 - a)) + 2 for a in range(6, 13)}
    check(min(split_.values()) > one, "two parts, each on a sum, with one more wire each for their product: at least %s masks if the first has 6 to 12 bits; halves on printed plans take %d in four rounds and %d in five, where one sum takes %d and %d"
          % (", ".join(map(str, split_.values())), 2 * printed(values(9), 3) + 3, 2 * printed(values(9), 4) + 3, one, printed(values(18), 5)))
    print("     a first part of two bits takes one product in place of a sum: at least %d masks, and %d in five rounds on printed plans" % (least_masks(values(16)) + 2, printed(values(16), 4) + 2))
    low = {m: (18 + m, (least_masks(values(m)) if m >= 6 else m - 2) + least_masks(19)) for m in (2, 3, 6, 9)}
    slots = {m: (a + b + 10) / (1 - 2.0 ** -m) for m, (a, b) in low.items()}
    check(min(slots.values()) > 18 + one + 10, "the count modulo m from m bits of its own | m: sources, masks at least, slots for a coin that is not void | %s | one sum: 18, %d, %d" % ("; ".join("%d: %d, %d, %.1f" % (m, *low[m], slots[m]) for m in low), one, 28 + one))
    print("     a smaller L | cap on slots, projections, cell of row 44 | rows and cut of the class; for each smaller d_max the least rows, the cut and the change in bytes of the session | a bit of each slot, bytes | change in a signature, both ways")
    for cap, hashed, x in ((16384, 0, best_[2]), (16384, 1, best_[2]), (65536, 0, dict(often_e(r, 7.5, ALL), key=True))):
        old = next(y for y in levers.CLASSES if (y["slots"], y["hashed"]) == (cap, hashed))
        fits = [fitted(cap, d, hashed) for d in range(old["dmax"] - 1, 0, -1)]
        change = [pool_bytes(r, x, ALL, [y], hashed) - pool_bytes(r, x, ALL, [old], hashed) for y in fits + [dict(old, t=old["t"] + 1)]]
        gain = 100 * min(sum(y) for y in change[:-1]) * (x.get("pools") or 1 / x["made"]) / sum(x["cost"])
        check(fitted(cap, old["dmax"], hashed, old["m"])["t"] == old["t"] and gain > -0.5, "%d, %s, %s | %d, %d; %s | %.0f | %+.2f%% at best" % (
              cap, "hashed" if hashed else "tossed", show(x), old["m"], old["t"], "; ".join("%d: %d, %d, %+.0f, %+.0f" % (y["dmax"], y["m"], y["t"], *z) for y, z in zip(fits, change)), -change[-1][0], gain))
    check(fitted(16384, 1, 0, 260)["t"] == 61, "at d_max 1 and 260 rows the cut is still %d" % fitted(16384, 1, 0, 260)["t"])
    off = lambda width, bits: 1 - 2 * math.pi ** 2 * (width / 2 ** bits) ** 2 / log(2)  # log2 of the distance of low bits from uniform
    most = lambda width: max(n for n in range(1, 30) if off(width, n) < -100)
    kb = lambda entries, bits: entries * bits * (r.t - 1) / 8e3
    y_bits, a_width = int(log2(relation.SIGMA / 16)), 2 ** 12 / sqrt(257)
    print("     low bits from free values, in the %d proofs of a call: y is rounded at a width of 16 steps, which leaves %d bits, %.1f kB (%d bits, %.1f kB are uniform within 2^-100); in an entry of a %d bits, %.1f kB, are uniform within 2^%.0f, and one more within 2^%.0f"
          % (r.t - 1, y_bits, kb(relation.ROWS_G, y_bits), most(relation.SIGMA), kb(relation.ROWS_G, most(relation.SIGMA)), most(a_width), kb(257, most(a_width)), off(a_width, most(a_width)), off(a_width, most(a_width) + 1)))
    print("all controls hold" if all(ok) else "A CONTROL FAILS")
    sys.exit(0 if all(ok) else 1)
