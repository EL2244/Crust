"""Pingo with helpers for 2^44 attempts of each party: rows, conditions, losses and prices, on the keys, widths and B of proofs/glaze-helpers-whole.md.

Run: python3 sized_pingo_helped.py            (about four minutes)
     python3 sized_pingo_helped.py --rows     also writes _sized_helped_rows.json, which the toy reads
"""
import contextlib
import io
import json
from functools import reduce

import _dealt_costs
import _helped_model as H
import _wider_check as W
from _helped_model import *
from _helped_rows import ROWS, margin_of, name, turns, whole
from _shared_lack import add, beyond, cheater, honest
from _sized_pingo import EACH, J, NARROW, WIDE, count, lack, least, loss, sized

HERE, BITS, LEVEL = Path(__file__).absolute().parent, H.bits, W.level


def part(file, mark):
    space = {"__file__": str(HERE / file), "__name__": file}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE / file).read_text().split(mark)[0], space)
    return space


DEALT = part("helped_dealt_costs.py", "found = [[")
SUMS = {r: totals(r[4], min(r[3], r[4] - 1), r[7] / 1e4, margin_of(r, r[7] / 1e4)) for r in ROWS}
rate = lambda r: passing(r[5], r[6], whole(r))
logq = lambda r, each=EACH: count(r[2], r[1], r[3], each)
both = lambda p: (at_rounds(p, 5), other(p, 5, 3))
saved = lambda new, old: f"{100 * (1 - new / old):.0f}%"


def price(r, form, top, chain, step=WIDE, a=4):
    """Schedules of a row at this level and chain, in the model of its form."""
    if form == "d":
        return DEALT["schedules"](top, rate(r), chain, r[11], a)
    H.bits = lambda m, t, f, _: BITS(m, t, f, step)
    with sized(72, step):
        if form == "o":
            return online(r[1], r[3], r[4], top, rate(r), chain, *turns(r))
        return ahead(r[3], top, rate(r), chain, form, 1000 if r[3] < 6 else 4000, r[3] / (r[2] - r[3] - 1))


def lost(r, top, chain, step=WIDE, each=EACH):
    """Bits lost at 2^-192. Honest proofs number at most N Q* and T' Q, each with one kappa at most. Dealt masks cost nothing."""
    (kind, _, n, f, a), q = r[:5], logq(r, each)
    proofs = 0 if "d" in r[10] else min(n * 2.0**each, a * 2.0**q)
    c0 = 0.51 * J * proofs * (305 + (r[7] / 1e4 * 2**14 / STEP / 7)**2 / 4.0**14) / 4.0**step
    edge = max(2.0**-9, 2 * proofs * (311 + 128) * 2.0**(-2 * step - 0.9)) if proofs else 0
    return loss(c0, lack(SUMS[r], top, chain, q), a, f, q, 1 if kind == "stock" else 1 + 2.0**-13.9, edge=edge) - (0 if proofs else 192 / 2**12)


def window(top, chain):
    """(room of the last case, K*, whether Lemma 9 (c) and the engines admit this level and chain)"""
    v0, v1 = ceil(top / STEP), ceil((top + WINDOW) / STEP)
    word = 256 * round(((v0 + v1) / 2 + 4096 - 128) / 256)
    room = min(word - (v1 - 1), v0 + 8192 - (word + 255)) * STEP
    return room, word // 256, room > 7.39 and chain * log(2) + 7.3 < (8192 + v0) * STEP and 8192 * STEP - 7.3 > v1 * STEP and chain <= 21 and word < 8192


print("1. Controls: at 2^72 attempts the rule returns level and chain of the printed rows, and the models their bytes")
assert all(least(SUMS[r], 72)[:2] == (r[8] / 100, r[9]) for r in ROWS)
print("   all", len(ROWS), "rows; seen to fail: at 2^70 it returns", sum(least(SUMS[r], 70)[:2] == (r[8] / 100, r[9]) for r in ROWS), "of them")
for k, form, rounds, printed in ((0, "o", 5, (9.5, 13.5)), (20, "o", 5, (27.7, 80.9)), (25, "o", 5, (14.3, 39.9)), (27, "d", 5, (54.8, 238)), (6, "coin", 10, (28, 21)), (15, "plain", 8, (59, 93))):
    at = lambda top: both(price(ROWS[k], form, top, ROWS[k][9])) if rounds == 5 else best(price(ROWS[k], form, top, ROWS[k][9]), rounds)[1:3]
    x, y = at(ROWS[k][8] / 100), at(ROWS[k][8] / 100 * 1.1)
    print(f"   {name(ROWS[k])}, {form}: {x[0]:.1f}, {x[1]:.1f}, printed {printed}; at a level a tenth higher {y[0]:.1f} (seen to fail)")
    assert all(abs(u / v - 1) < 0.02 for u, v in zip(x, printed)) and y[0] > 1.03 * printed[0]

print("2. Number, row, forms | log2 Q | level, chain: printed; sized | Q (Z - 1); 0.03 lower (control) | room to the last case; K* | attempts | bits lost; on narrow masks")
found = {}
for k, r in enumerate(ROWS):
    top, chain, z = least(SUMS[r], logq(r))
    found[r], (room, last, fits), low_ = (top, chain), window(top, chain), lack(SUMS[r], top - 0.03, chain, logq(r))
    far = max(beyond(u, 7.3) + beyond(d, 7.3) for u, d in SUMS[r])
    x = lost(r, top, chain), lost(r, top, chain, NARROW)
    print(f"   {k + 1} {name(r)}, {r[10]} | {logq(r):.2f} | {r[8] / 100:.2f}, {r[9]}; {top:.2f}, {chain} | {z:.3f}; {low_:.2f} | {room:.2f}; {last} | {exp(top) / -expm1(-WINDOW) / rate(r):.1f}"
          f" | {x[0]:.2f}; " + ("-" if "d" in r[10] else f"{x[1]:.2f}"))
    assert z + r[4] * 2.0**(logq(r) - 86) <= 0.28 < low_ and fits and far < 2.0**-245 and max(x) < 0.62
print("   each row meets the window, the last case, the tail and the range of the chain; seen to fail: a chain of 22,", window(1, 22)[2], "; a level of 9,", window(9, 21)[2])
LISTED = [r for k, r in enumerate(ROWS, 1) if k not in (2, 9, 24)]
seeds = max(2.0**-219 + 2.0**q * (a * 2.0**-159 + 2.0**-238 + f * 2.0**-169.9 + 2.0**-228 + 2.0**-230) for q, a, f in [(logq(r), r[4], r[3]) for r in LISTED if "d" not in r[10]] + [(count(25, 17, 8), 17, 8)])
dealt = 2.0**-219 + 2.0**44 * (25 * (2.0**-159 + 2 * 2.0**-170) + 12 * (2.0**-160 + 2.0**-169.9) + 2.0**-350)
pieces = max(2 * min(r[2] * 2.0**44, r[4] * 2.0**logq(r)) * 439 for r in LISTED if "d" not in r[10])
wide = lambda r, b, pair: lack(totals(r[4], min(r[3], r[4] - 1), b, margin_of(r, b)), *pair, logq(r))
print(f"   a row must be whole (controls): Q (Z - 1) is 2^{log2(wide(ROWS[0], 0.17, found[ROWS[0]])):.1f} on row 1 at B = 0.17, and {wide(ROWS[26], ROWS[26][7] / 1e4, found[ROWS[27]]):.1f} for the pair of row 28 on row 27")
print(f"   terms over attempts, blocks and pools: 2^{log2(seeds):.1f} on seeds, 2^{log2(dealt):.1f} on dealt masks; kept pieces 2^{log2(pieces):.1f}, times their term on narrow masks 2^{log2(pieces) - 68.9:.1f}")
assert pieces * 2.0**-68.9 < 2.0**-9
entry = lambda m, t, w: 2.0**(BITS(m, t, t // 2, w) - 1) + 17 * comb(t - 1, t // 2) * 2.0**(m + w) + 2.0**32
longest = {w: [ceil(log2(2.0**129 + 2 * entry(63, t, w)**2 + entry(32, t, w)**2 + entry(33, t, w))) for t in (17, 21, 25)] for w in (WIDE, NARROW)}
print(f"   bits of the longest equation, (R9), at T = 17, 21 and 25: {longest[WIDE]} as printed, and {longest[NARROW]} on narrow masks")
assert longest[WIDE] == [249, 257, 264] and max(longest[NARROW]) < 249

print("3. Online and dealt | printed row: kB sent; received at five rounds | sized: sent at 4.5; 5; 6; 8 rounds | received at 5; 8 rounds, attempts used, log2 signatures of a party that takes part in each"
      " | saved | narrow masks: sent; received")
for r in ROWS:
    for form, a in ([("o", 0)] if "o" in r[10] else [("d", a) for a in (4, 1, 2, 6)] if "d" in r[10] else []):
        old, p = both(price(r, form, r[8] / 100, r[9], a=a)), price(r, form, *found[r], a=a)
        used = other(p, 5, 5)
        print(f"   {name(r)}" + (f", a = {a}" if a else "") + f" | {old[0]:.1f}; {old[1]:.1f} | " + "; ".join(f"{at_rounds(p, n):.1f}" for n in (4.5, 5, 6, 8))
              + f" | {both(p)[1]:.1f}; {other(p, 8, 3):.1f}, {used:.1f}, {EACH - log2(used):.1f} | {saved(both(p)[0], old[0])}; {saved(both(p)[1], old[1])} | "
              + ("-" if a else "%.1f; %.1f" % both(price(r, form, *found[r], NARROW))), flush=True)
r = ROWS[25]
print("   twelve teams, an active signer of one fixed set: %.1f; %.1f as printed (control: 28.2; 62.3), %.1f; %.1f sized" % tuple(
    x for pair in ((r[8] / 100, r[9]), found[r]) for x in both(online(r[1], r[3], r[4], pair[0], rate(r), pair[1], 1, 1, turns(r)[2]))))
print("   a pool of 1,000 on row 28 at a = 4, kB sent; received: %.0f; %.0f as printed, %.0f; %.0f sized" % tuple(
    other(price(ROWS[27], "d", *pair), 5, c) for pair in ((ROWS[27][8] / 100, ROWS[27][9]), found[ROWS[27]]) for c in (6, 7)))
DEALT["TESTS"] = _dealt_costs.TESTS = 142
print("   a link of 142 tests in place of 160 keeps its printed term, and gives %.1f; %.1f on the last row" % both(price(ROWS[-1], "d", *found[ROWS[-1]])))
DEALT["TESTS"] = _dealt_costs.TESTS = 160

print("4. Ahead | form, rounds: a signer sends, a helper sends; a signer receives, on the printed row -> sized (saved by a signer; by all parties; log2 signatures) -> on narrow masks")
pools, prepared = {}, {}
for r in (r for r in ROWS if "a" in r[10]):
    out, (n, a) = [], (r[2], r[4])
    for form, many in (("plain", (6, 8)), ("coin", (8, 10, 15))):
        plans = price(r, form, r[8] / 100, r[9]), price(r, form, *found[r]), price(r, form, *found[r], NARROW)
        for rounds in many:
            x, y, z = (best(p, rounds) for p in plans)
            size = lambda u: u[2] * (n - a) / r[3] * (1000 if r[3] < 6 else 4000) / u[6] / 1000
            if r in LISTED:
                pools.setdefault(form, []).append((size(x), size(y))), prepared.setdefault(form, []).append(y[6])
            out.append(f"{form}, {rounds}: {x[1]:.1f}, {x[2]:.1f}; {x[3]:.1f} -> {y[1]:.1f}, {y[2]:.1f}; {y[3]:.1f} ({saved(y[1], x[1])}; "
                       f"{saved(a * y[1] + (n - a) * y[2], a * x[1] + (n - a) * x[2])}; {EACH - log2(y[6]):.1f}) -> {z[1]:.1f}; {z[3]:.1f}")
    print(f"   {name(r)} | " + " | ".join(out), flush=True)

print("   listed rows: MB of a pool at a helper, printed -> sized; most attempts prepared for a signature: " + "; ".join(
    f"{form} {min(x for x, _ in v):.1f} to {max(x for x, _ in v):.1f} -> {min(y for _, y in v):.1f} to {max(y for _, y in v):.1f}; {max(prepared[form]):.0f}" for form, v in pools.items()))

print("5. Past the count, on all listed rows at the steps 43 and 34")
span = lambda v, d=1: f"{min(v):.{d}f} to {max(v):.{d}f}"
cases = [(r, step) for r in LISTED for step in ((WIDE,) if "d" in r[10] else (WIDE, NARROW))]
print("   bits lost: " + ", ".join(f"2^{e}: " + span([lost(r, *found[r], step, e) for r, step in cases]) for e in (44, 45, 46, 48, 50, 52)))
reach = lambda r, step, x, start: next(e / 10 for e in range(start, 600) if lost(r, *found[r], step, e / 10) > x) - 0.1
print("   log2 of the counts up to which 0.77 bit is not lost on Gaussian keys: " + "; ".join(f"step {w}: " + span([reach(r, w, 0.77, 440) for r, step in cases if step == w and r[0] != "stock"]) for w in (WIDE, NARROW))
      + "; 192 bits, on all keys: " + span([reach(r, step, 192, 520) for r, step in cases]))
print("   the term for kept pieces passes 2^-9 at the step 34 from 2^%.1f on" % min(EACH - 9 + 68.9 - log2(878 * min(r[2] * 2.0**44, r[4] * 2.0**logq(r))) for r in LISTED if "d" not in r[10]))


def search(r, top):
    """The estimate of sized_pingo_rows.py: log2 of the attempts after which releases at high totals of the cheaters give the second part of the honest rest within 0.15."""
    a, b = r[4], r[7] / 1e4
    f = min(r[3], a - 1)
    (start, mass), (low_, bad) = reduce(add, [honest(b)] * (a - f)), reduce(add, [cheater(b, margin_of(r, b), 1)] * f)
    n = start + np.arange(len(mass))
    w = mass * np.exp(STEP * n)
    centre, upto = (w * n).sum() / w.sum(), np.cumsum(w)
    lean = np.where(n > centre, np.append(np.cumsum((w * (n - centre))[::-1])[::-1][1:], 0), -np.cumsum(w * (n - centre))) / np.maximum(upto, 1e-300) * STEP / ((a - f) * b * b)
    some = np.append(np.cumsum(bad[::-1])[::-1], 0)[np.clip(ceil(top / STEP) - n - low_, 0, len(bad))]
    return log2(44 * r[6]**2 * (a - f) / a / 49 / ((1 - 2**(-1 / 256)) * 2.0**(-n / 256) * upto * lean**2 * some).sum())


print("   the search among tosses (estimated), log2 attempts: " + span([search(r, found[r][0]) for r in LISTED], 0) + ", where f + 1 draw " + span([search(r, found[r][0]) for r in LISTED if r[4] == r[3] + 1], 0)
      + "; on the printed pairs " + span([search(r, r[8] / 100) for r in LISTED], 0))
print("   to toss 2^44 attempts a party sends for the coins, PB; days at 1 Gbit/s: " + ", ".join(
    f"{name(r)}{a and f', a = {a}' or ''}: {c * 2**44 / 1e15:.2f}; {c * 8 * 2**44 / 1e9 / 86400:.0f}" for r, a in ((ROWS[0], 0), (ROWS[19], 0), (ROWS[20], 0), (ROWS[27], 4), (ROWS[27], 6), (ROWS[27], 12))
    for c in [_dealt_costs.engine(25, 25, found[r][1], a, 2**16)[0][0] if a else coin_bits(r[4], found[r][1]) / 8]))

print("6. Sketches and estimates, each in the model of its file, with widths chosen again and the chain of 2^72 attempts: printed; model at 2^72; at the count")


def at_count(q, run, *spaces):
    new = lambda *a, **k: LEVEL(*a, **k, budget=0.265 * 2.0**(72 - q))
    W.level = new
    for s in spaces:
        s["level"].cache_clear()
    try:
        return run()
    finally:
        W.level = LEVEL


def line(what, printed, q, run, *spaces, within=0.01):
    x, y = at_count(72, run, *spaces), at_count(q, run, *spaces)
    print(f"   {what}: {printed}; {x[0]:.1f}, {x[1]:.1f}; {y[0]:.1f}, {y[1]:.1f} at level {y[2]:.2f} for {x[2]:.2f}; saved {saved(y[0], x[0])}", flush=True)
    assert abs(x[0] / printed - 1) < within and y[0] < x[0]


def fitted(design, rests, variance, key=W.GAUSS, centred=False):
    r = W.fit_row(design, rests, variance, key, centred=centred)
    return *both(r["points"]), r["top"]


print("   kB sent, received at five rounds")
for what, t, n, f, act, load, checks, rests, v, a, printed, centred in (
        ("any 17 of 25 take part, dealt", 17, 25, 8, 17, 1, 1, 25 * comb(24, 16), W.ramp(17, 25, 8), 4, 44.3, 35.8), ("11 of 21, dealt", 21, 21, 10, 21, 1, 1, 21, 1.01 / 11, 4, 45.9, 38.0),
        ("13 of 25, dealt", 25, 25, 12, 25, 1, 1, 25, 1.01 / 13, 4, 56.7, 46.1), ("17 of 33, dealt", 33, 33, 16, 33, 1, 1, 33, 1.01 / 17, 4, 83.0, 64.0),
        ("13 of 40, dealt, pairs", 25, 40, 12, 20, 1 / 2, 5 / 8, 20, 1.01 / 8, 4, 28.5, 23.3), ("17 of 50, dealt, pairs", 33, 50, 16, 25, 1 / 2, 0.66, 25, 1.01 / 9, 3, 47.9, 38.0)):
    d = W.Design(t, f, act, load, checks, a=a, kappas=1, gates=act < t)
    line(what, printed, count(n, t, f), lambda: fitted(d, rests, v))
    line("   with a centred row", centred, count(n, t, f), lambda: fitted(d, rests, v, centred=True))
for t, f, act, printed in ((50, 16, 25, 57), (100, 33, 50, 220)):  # as in ideas/across/large-groups.md: fitted on keys of three, priced on pair keys
    d, e = (W.Design(t, f, act, 1 / 2, 1, a=a, kappas=1) for a in (2, 1))
    on_pairs = lambda r: (*both(W.hull(e.schedules(r["top"], r["passes"], r["n"], r["bits"]))), r["top"])
    line(f"{act} pairs, all {t} check, pair keys", printed, 44, lambda: on_pairs(W.fit_row(d, act, 1.01 / (act - f))))
line("9 of 18, stock pairs", 73.6, count(18, 17, 8), lambda: fitted(W.Design(17, 8, 9, 1 / 2, 17 / 18, kappas=1, wide_at=9), 9, 1.0, W.STOCK))
line("9 of 17, all draw, with a centred row", 22.2, 44, lambda: fitted(W.Design(17, 8, 17), 17, W.ramp(17, 17, 8), centred=True))
line("12 teams of 25, with a centred row", 11.7, count(25, 17, 8), lambda: fitted(W.Design(17, 8, 12, 1 / 2, 1 / 2 + 5 / 26, kappas=1), 12, 1.01 / 4, centred=True))
print("   f + 1 sign alone within 15.5 rounds: kB from the busiest party, and received by a signer (on cores) or with a centred row (ahead)")
C = part("glaze_cores_costs.py", 'print("1. Controls")')
for f, cores, stock, gauss in ((4, 88, 32, 21), (6, 108, 63, 32), (8, 129, 134, 52), (10, 146, 293, 91), (12, 172, 633, 156)):
    n = 2 * f + 1
    line(f"{f + 1} of {n}, on cores", cores, 44, lambda: (lambda x: (x["kB"], x["down"], x["level"]))(C["pick"](C["rows"](C["Seeds"](n, f, f + 1), C["triangle"](f), exact=True), 15.5)), C, within=0.03)
    if f > 6:
        for what, v, key, printed in (("stock", 1.25, W.STOCK, stock), ("Gaussian", 1.25 * 1.01, W.GAUSS, gauss)):
            line(f"   helpers ahead, {what} pieces", printed, 44, lambda: (lambda x: (x[1][1], x[2][1], x[0]["top"]))(C["ahead"](f, n, v, key, f + 5)))
for f, printed in ((10, 314), (12, 807)):
    n = 2 * f + 1
    line(f"{f + 1} of {n}, helpers ahead on a ramp, any set", printed, 44, lambda: (lambda x: (x[1][1], x[2][1], x[0]["top"]))(C["ahead"](f, n, W.ramp(f + 1, n, f), W.GAUSS, n * comb(n - 1, f))))

stored, rows = HERE / "_sized_helped_rows.json", [[*r[:8], round(100 * found[r][0]), found[r][1], *r[10:]] for r in ROWS]
if "--rows" in sys.argv:
    stored.write_text(json.dumps(rows))
assert rows == json.loads(stored.read_text())
