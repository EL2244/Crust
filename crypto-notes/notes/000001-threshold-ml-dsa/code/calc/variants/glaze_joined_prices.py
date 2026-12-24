#!/usr/bin/env python3
"""The prices of proofs/glaze-joined.md: the levers one after another, the rows, and the levers that are priced and not taken.
Run: python3 glaze_joined_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; a few minutes on four cores)

All prices are kB sent; kB received, for each party and later signature, with the pool. Messages are counted by their fields, the pool by
code/calc/moulin/costs.py, and the format pass is read from the runs in code/glaze/joined/runs, through _glaze_joined_passes.py and a fit
(glaze_joined_passes.py tests it). Rounds after the message hold with spare commitments ready: a block counts two, and the Commit of a repeated block adds none.
A step that moves B, the level or the chain finds them again by the programs of _glaze_joined.py, at the budget of the final row.
The lines by vector OLE are estimates. They put the values of the lean statement unchanged on these rows, with a share of the link in each message,
though a widened latent needs more values, and they charge correlations for spent blocks at the rate of a full pool.
Controls: at the blocks and calls that each of three runs took, the count returns the measured bytes of the built form, and the lines by vector OLE
meet the count of _vole_bytes.py and the message of glaze_lean.out, which the values of Glaze's statement miss.
"""
import json
from multiprocessing import Pool

import _vole_bytes
from _glaze_joined import *

# The rows of the built form, from specs/glaze-centred.md; the rows for 201, 204 and 207 are chosen by the same model and stand in no table.
BUILT = {201: (97500, 21500, 40000, 5110, 1314, 10), 202: (105000, 23000, 45000, 7150, 2468, 13), 203: (110000, 24500, 45000, 8060, 3175, 15),
         204: (97500, 22500, 40000, 4150, 1760, 11), 205: (100000, 21500, 45000, 4520, 2212, 13), 206: (105000, 22500, 40000, 5500, 2189, 13),
         207: (97500, 21000, 40000, 3500, 770, 9), 211: (115000, 25000, 50000, 9690, 2465, 13), 212: (130000, 28000, 50000, 13270, 4518, 19),
         213: (135000, 29000, 60000, 15330, 5930, 23), 214: (122500, 26000, 50000, 8100, 3877, 17)}
# Widths, level and chain chosen again for 64 centrings and 4,096 points.
WIDER = {201: (100000, 25500, 55000, 1084, 9), 202: (100000, 26500, 50000, 2133, 12), 203: (107500, 27000, 50000, 2841, 14),
         211: (120000, 28500, 60000, 2187, 13), 212: (130000, 30500, 55000, 4282, 18), 213: (135000, 31500, 60000, 5654, 22)}
mean_block = lambda level: exp(level / 1000) / (1 - exp(-W))
full = lambda r, k: max(a for a in (j * SLOTS // 4 * 4 // k * k for j in (1, 2, 3, 4)) if a // k <= 5500 and fits(4 * up(a, 4), r.chain, r.comb, "inside") or a <= SLOTS)

# The lean statement by vector OLE (proofs/glaze-lean.md, section 3): values of a leaf, of the call and of masks, the degree, values for kappa, and the bytes of z.
SLICE = _vole_bytes.Slice(275, 106, 50, 11, 385, 44 * 27 / 8)


# The lengths of Glaze's proof, of the lean one and of that on its key block. The first measures 55,611 B, as a mean of 25 proofs that spread over 1.2 kB.
PROOF, LEAN_PROOF, LEAN_KEY = map(int, re.findall(r"; (\d+) B", open(os.path.join(HERE, "glaze_lean.out")).read())[:3])


def by_vector_ole(form, k, over, size, idle):
    """Bytes that a call brings from one other signer, the part of them that a shared proof sends once, the part that comes ahead of the call
    (roots, names and correlations), and the values for kappa of a pool with their name."""
    v = _vole_bytes
    differences, check, rest = v.message(SLICE)
    listed, stores = (v.DIGEST + v.NAME) * over, v.correlations(form, over, size / k, SLICE, one_way=idle)
    once = differences + rest - v.SEED + v.DIGEST * ceil(log2(max(k, 2))) + listed
    return once + check + v.SEED + v.NAME * (form == "shared") + stores, once, listed + stores, (SLICE.key * v.EL, v.NAME + v.SEED)


def price(r, form="joined", rule=RULE, best=True, link="inside", proof=None, k=None, up_call=0, down_call=0, up_block=0, each=(0, 0), share=1.0, more=0, engine=None, g=4, most=None, took=None):
    """A row in one of the forms: built, sent (challenges sent, one sum, short masks, T - 1 proofs), lean, joined, pairwise, shared.
    took holds the blocks and calls of a run, which then stand in place of the expected ones."""
    f, s, a = r.fmt, r.signers, mean_block(r.level)
    k = k or max(2, round(a))
    passes = hints(f, rule, r.dev2, r.dev0, *((k, 1 / a) if best else ())) * math.prod(boxes(f, r.dev1))
    calls = 1 / passes
    blocks, calls = took or (calls / (1 - (1 - 1 / a) ** k), calls)
    attempts, cells, depth = k * blocks * share, 352 * f.k, max(1, ceil(log2(k)))
    size = full(r, k) if link == "inside" else SLOTS
    size = min(size, most // k * k) if most else size
    coins = [x / size + y for x, y in zip(pool(engine or s, g * up(size, g), r.chain, r.comb, link, g), each)]
    listed, checked = ceil(log2(size + size / k)), s - 1 if form == "built" else r.t - 1
    other, once, ahead, kappa = by_vector_ole(form, k, blocks / calls, size, (s - 1 - checked) / checked) if form in ("pairwise", "shared") else (0, 0, 0, (0, 0))
    named = attempts / size * checked * sum(kappa), attempts / size * (kappa[0] + checked * kappa[1])
    one = {"built": PROOF + 354 + 128 * listed, "sent": PROOF + 354 + 128 * listed, "lean": LEAN_PROOF + 96 + 96 * listed,
           "joined": (proof or block()[0]) + 48 * depth + 2, "pairwise": other, "shared": other}[form]
    out = {"joined": one + 20, "pairwise": checked * one, "shared": once + checked * (one - once)}.get(form, one)
    key = {"lean": LEAN_KEY, "joined": KEY_PROOF + 70}.get(form, 0) / size
    node = 48 if form == "joined" else 0
    sent = attempts * (cells + 5.5 + coins[0] + key) + blocks * (96 + node + up_block) + calls * (out + (736 if form == "built" else 640) * f.l + up_call)
    if form == "built":
        got = attempts * (cells + coins[1]) + blocks * 96 * s + calls * (checked * one + 6 * s)
    else:
        got = attempts * (HASH[f.name] + coins[1] + key * s) + blocks * (100 + 48 * s if node else 64 + 64 * s)
        got += calls * (checked * one + 22 * s * (not other or s > r.t) + cells + 64 * depth + 37.5 * s + 26 + down_call)
    sent, got = sent + named[form == "shared"], got + named[0]
    return dict(sent=sent / 1e3, got=got / 1e3, rounds=2 * blocks + (2 + more) * calls, attempts=attempts, passes=passes, k=k, coins=coins, size=size, one=one,
                over=blocks / calls, ahead=calls * checked * ahead + named[0])


show = lambda x: "%.0f; %.0f" % (x["sent"], x["got"])
both = lambda x: x["sent"] + x["got"]


def refit(r, goal):
    """D_0, B, the slack, the level and the chain for the widths, m_1 and comb of a row, at the budget goal."""
    holds = lambda d: (lambda x: x[0] <= -40.5 and x[1] < -195)(row_ripple(r, d0=d))
    for _ in range(3):
        least = {128: 160, 64: 260}[r.comb] if r.signers == r.t and r.m1 == 0 else next(d for d in [0, 100] + list(range(160, 170)) + list(range(260, 275)) if holds(d))
        r = r._replace(d0=least)
        fails, miss = key_fails(r, 20000), 0.005 if r.signers > r.t else 0.015
        r = r._replace(b5=next(b for b in range(round(0.9 * r.b5), 2 * r.b5) if fails(r._replace(b5=b).big_b)[0] <= miss))
    m0, s, _ = r.derived
    r = r._replace(slack=ceil(optimize.brentq(lambda x: slack_fails(r.big_b, s / 2 ** 64, m0, r.wide, x) + 165.15, 2e-4, 0.01) / UNIT))
    return relevel(r, goal)


def relevel(r, goal, signers=None):
    s = signers or r.signers
    budget, h, spread = Budget(s, r.big_b, r.wide, row_margin(r), r.comb), [r.honest[0]], r.big_b * sqrt(s)
    least = optimize.brentq(lambda x: log(max(budget.total(x, 60, h), 1e-300) / goal), 8.6 * spread, 10.8 * spread)
    found = []
    for n in range(4, 30):
        level = next((x for x in range(ceil(1000 * least), ceil(1000 * least) + 100) if budget.total(x / 1000, n, h) <= goal), None)
        found += [r._replace(level=level, chain=n)] if level else []
        if len(found) == 3:
            return min(found, key=lambda x: both(price(x, k=max(2, round(mean_block(found[-1].level))))))


def ladder(r):
    d1, d2, d0, b5, level, chain = BUILT[r.no]
    old = r._replace(dev1=d1, dev2=d2, dev0=d0, b5=b5, level=level, chain=chain, m1=0, comb=128, d0=160)
    goal, was = row_budget(r).total(r.level / 1000, r.chain, [r.honest[0]]) + 0.002, dict(rule=OLD_RULE, best=False)
    fitted = refit(old, goal)
    widened = refit(fitted._replace(m1=round(r.m1 * b5 / r.b5)), goal)
    combed = refit(widened._replace(comb=64), goal) if r.comb == 64 else widened
    steps = [price(old, "built", link="mac", **was), price(old, "sent", link="mac", **was), price(old, "lean", link="four", **was), price(old, link="four", **was),
             price(old, **was), price(fitted, **was), price(widened, **was), price(combed, **was), price(r, k=r.k, best=False), price(r, k=r.k)]
    return steps, relevel(r, goal, r.signers - 1)


def joint(r, q, work, more):
    """Positions common to all proofs of a call: the degree tests are summed, and the top of the trees is one tree over caps of 2^h nodes."""
    size, _, _, shape = block(q=q, work=work)
    wide, checked = 17 * (shape["nc"] + q) * 5.5, r.t - 1

    def at(h):
        top = nodes(q, 2 ** 14) - nodes(q, 2 ** 14, h)
        own = size - wide + 17 * q * 5.5 - 48 * top
        return price(r, k=r.k, proof=own, up_call=wide + 64, down_call=wide + 48 * top + 64 * r.signers * more + 48 * q * (r.signers - 1 - checked),
                     up_block=48 * 2 ** h, more=more)
    return min((at(h) for h in range(0, 11)), key=both)


def several(m):
    """The shortest proof for m opened leaves under one commitment, per leaf."""
    found = (argument(132 + 685 * m, 470 * m, m * (27 + 70 * 26 / 8 + 32), s, beta, q, eta, 14, (8, 14), SHORT + log2(m))
             for s in range(14, 60, 2) for beta in range(2, 9) for q in range(19, 30) for eta in range(15, 30))
    return min(x[0] for x in found if x[2] <= -192) / m


def meets(r, form, values):
    """Whether the price by vector OLE is that of _vole_bytes.call on these values. The two counts differ in the lists of scores and shares."""
    x = price(r, form, k=r.k)
    up_, down, each_up, each_down = _vole_bytes.call(form, r.fmt.k, r.signers, r.t - 1, r.k, x["over"], x["size"], s=values)
    sent = x["attempts"] * (352 * r.fmt.k + 5.5 + x["coins"][0] + each_up) + (up_ + 640 * r.fmt.l) / x["passes"]
    got = x["attempts"] * (x["coins"][1] + each_down) + down / x["passes"]
    return abs(1e3 * x["sent"] - sent) < 1 and abs(1e3 * x["got"] - got) * x["passes"] < 110


if __name__ == "__main__":
    with Pool(4) as workers:
        runs = dict(zip((r.no for r in ROWS), workers.map(ladder, ROWS, 1)))
    by = {r.no: r for r in ROWS}
    # The runs on all signer sets in benchmarks/rows/glaze-keygen.jsonl, on rows 25, 26 and 3 there: kB sent and received, blocks and calls for a later signature, and signatures.
    stored = {(x["setting"]["row"], x["what"]): x for x in map(json.loads, open(os.path.join(HERE, "../../../benchmarks/rows/glaze-keygen.jsonl"))) if x["setting"].get("sets") == "all" and "pool" in x["setting"]}
    measured = {n: (stored[no, "bytes-later"]["value"] / 1e3, stored[no, "in-bytes-later"]["value"] / 1e3, stored[no, "blocks"]["value"], 1 / stored[no, "format-pass"]["value"], stored[no, "blocks"]["runs"])
                for n, no in ((202, 25), (203, 26), (211, 3))}
    earlier = lambda n: by[n]._replace(**dict(zip(("dev1", "dev2", "dev0", "b5", "level", "chain"), BUILT[n])), m1=0, comb=128, d0=160)
    as_run = lambda n, form: price(earlier(n), form, OLD_RULE, False, "mac", took=measured[n][2:4])
    near = lambda x, a, b, room: abs(x["sent"] / a - 1) < room and abs(x["got"] / b - 1) < room
    ok = all(near(as_run(n, "built"), *x[:2], 0.01) and not near(as_run(n, "sent"), *x[:2], 0.03) for n, x in measured.items())
    message = sum(map(int, re.search(r"a message has ([\d +]+) B", open(os.path.join(HERE, "glaze_lean.out")).read())[1].split("+")))
    seen = [[meets(r, form, s) for r in ROWS for form in ("pairwise", "shared")] + [abs(sum(_vole_bytes.message(s)) - message) < 6] for s in (SLICE, _vole_bytes.Slice())]
    ok = ok and all(seen[0]) and not any(seen[1])
    print("controls: as built, at the blocks and calls of three runs; by vector OLE, against _vole_bytes.py and glaze_lean.out: %s" % (
        "within 1%, where the form with sent challenges misses each run by over 3%; bytes sent to the byte, bytes received within 110 B a call, and misses with Glaze's values" if ok else "MISSED"))
    print("   row | measured, on signatures | the count at the blocks and calls of the run | the count at the expected ones, and its gap to the run | blocks of the run; expected")
    for n, x in measured.items():
        y = runs[n][0][0]
        print("   %d %s | %.0f; %.0f on %d | %s | %s, %+.1f%%; %+.1f%% | %.2f; %.2f" % (n, by[n].name, *x[:2], x[4], show(as_run(n, "built")), show(y),
              100 * y["sent"] / x[0] - 100, 100 * y["got"] / x[1] - 100, x[2], y["attempts"] / y["k"]))
    names = ["as built", "sent challenges, one sum, short masks, T - 1 proofs", "lean statement, link for four", "shorter argument, lists of nodes", "links inside the engine, full pools",
             "B, D_0, slack, level and chain fitted", "widened latent", "comb of 64", "wider steering, widths chosen again", "best passing attempt"]
    for title, nos in (("1. The levers at the six cells", (201, 202, 203, 211, 212, 213)), ("2. All sign, and N = T", (204, 205, 214, 206, 207))):
        print(title + " | " + " | ".join(by[n].name for n in nos))
        for j, name in enumerate(names):
            print("%s | %s" % (name, " | ".join(show(runs[n][0][j]) for n in nos)))
        print("fall of both together, %% | %s" % " | ".join("%.0f" % (100 - 100 * both(runs[n][0][-1]) / both(runs[n][0][0])) for n in nos))
        print("rounds, as built and joined | %s" % " | ".join("%.1f, %.1f" % (runs[n][0][0]["rounds"], runs[n][0][-1]["rounds"]) for n in nos))
    print("3. row | kB sent; received | rounds | attempts prepared | format passes | B of the pool per attempt, sent; received | attempts in a pool | B of a proof with its path")
    for r in ROWS:
        x = runs[r.no][0][-1]
        print("%d %s | %.1f; %.1f | %.2f | %.1f | %.3f | %.0f; %.0f | %d | %.0f" % (r.no, r.name, x["sent"], x["got"], x["rounds"], x["attempts"], x["passes"], *x["coins"], x["size"], x["one"]))
    six = [by[n] for n in (201, 202, 203, 211, 212, 213)]
    line = lambda name, f: print("%s | %s" % (name, " | ".join("%s, %+.1f%%, %.1f" % (show(x), 100 * both(x) / both(runs[r.no][0][-1]) - 100, x["rounds"]) if x else "none" for r in six for x in [f(r)])))
    print("4. Priced and not taken: kB sent; received, change of both together, rounds | " + " | ".join(r.name for r in six))
    line("64 centrings, 4,096 points", lambda r: price(r._replace(**dict(zip(("dev1", "dev2", "dev0", "level", "chain"), WIDER[r.no]))), rule=(64, 12, 1 / 256)))
    codes = {13: block(17, 2, 24, 16, 13), 15: block(15, 3, 18, 16, 15), 16: block(13, 4, 16, 15, 16)}
    for n, x in codes.items():
        assert x[2] <= -192
        line("a code of 2^%d points, %.1f kB, %.1f times the values to hash" % (n, x[0] / 1e3, 2 ** n * x[3]["wide"] / 2 ** 14 / block()[3]["wide"]), lambda r: price(r, k=r.k, proof=x[0]))
    line("blocks of 0.7 times the size", lambda r: price(r, k=max(2, round(0.7 * r.k))))
    line("a link for eight attempts", lambda r: price(r, k=r.k, proof=block()[0] + 22 + 4 * 4.3, g=8))
    tried = lambda r: exp(9.4 * r.big_b)
    line("a host that goes first, for the others (estimated)", lambda r: price(runs[r.no][1], engine=r.signers - 1, down_call=28000 - block()[0] + 352 * r.fmt.k * tried(r)))
    for m in (2, 4, 8):
        line("one proof for %d messages, %.1f kB each" % (m, several(m) / 1e3), lambda r: price(r, k=r.k, proof=several(m)))
    line("common positions, summed tests, one cap", lambda r: joint(r, 21, (8, 14), 1))
    q = next(q for q in range(8, 30) if block(q=q, work=(8, 0))[1][3] <= -131)
    line("the same with %d tossed positions (2^%.1f a call)" % (q, block(q=q, work=(8, 0))[1][3]), lambda r: joint(r, q, (8, 0), 2))
    line("vector OLE, pairwise (estimated)", lambda r: price(r, "pairwise", k=r.k))
    line("vector OLE, shared (estimated)", lambda r: price(r, "shared", k=r.k))
    for title, x in (("row 203", [price(by[203], form, k=by[203].k) for form in ("pairwise", "shared")]),
                     ("the baseline's row, with the link for four", [price(earlier(203), form, OLD_RULE, False, "four") for form in ("pairwise", "shared")])):
        print("   87, 17 of 25 by vector OLE, on %s: %s and %s; a call brings %.0f and %.0f B from one other signer" % (title, show(x[0]), show(x[1]), x[0]["one"], x[1]["one"]))
    print("   a message has %.0f B with no path, a batch serves %d or %d blocks, and the set-up with 16 partners takes %.1f MB each way"
          % (sum(_vole_bytes.message(SLICE)), *(_vole_bytes.slices(form, SLICE) for form in ("pairwise", "shared")), _vole_bytes.setups(17, 16) / 1e6))
    print("5. A narrower key, of widths (0.7, 0.45): row | kB sent; received | rounds | attempts prepared | format passes | change of both together against the row on (1.0, 0.663) | by vector OLE, pairwise and shared (estimated)")
    for r in NARROWER:
        x = price(r, k=r.k)
        print("%d %s | %.1f; %.1f | %.2f | %.1f | %.3f | %+.1f%% | %s and %s" % (r.no, r.name, x["sent"], x["got"], x["rounds"], x["attempts"], x["passes"],
              100 * both(x) / both(runs[{221: 203, 222: 202, 223: 201, 225: 205}[r.no]][0][-1]) - 100, show(price(r, "pairwise", k=r.k)), show(price(r, "shared", k=r.k))))
