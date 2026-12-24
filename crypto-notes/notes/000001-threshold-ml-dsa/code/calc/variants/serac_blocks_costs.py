"""Serac with blocks of attempts (proofs/serac.md), on the counts of moulin_cores_costs.py.

Run:  python3 serac_blocks_costs.py              (about two minutes)
      python3 serac_blocks_costs.py --controls   counts no core for the attempts of a block after the first; the last check of section 1 must then fail

A block of K attempts opens its tops in one round and its low parts together, a stage a round. The tops of the next block, of A attempts,
ride on the first of these rounds. Attempts inside the window are released C at a time, one or two, apart or in a chain. An entry gives kB sent by the busiest party /
kB received by a signer for a later signature, at a mean number of rounds after the message, and may mix two schedules under one profile,
which fixes the constants, the groups of digits and the number of stages.
"""
import contextlib
import io
import sys
from functools import lru_cache
from math import comb, exp, sqrt
from pathlib import Path

from scipy.special import ndtr

import _cores as CO
from _local_cores import hints

HERE, Q, WRONG, bad = Path(__file__).resolve().parent, CO.Q, "--controls" in sys.argv, []
sys.argv = sys.argv[:1]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


space = {"__file__": str(HERE / "moulin_cores_costs.py"), "__name__": "serac"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "moulin_cores_costs.py").read_text().split('print("1. Controls")')[0], space)
PK, Seeds, Slots, STOCK, KIT, nonce, batch, busiest = (space[k] for k in ("PK", "Seeds", "Slots", "STOCK", "KIT", "nonce", "batch", "busiest"))
for x in ((4, 1, 2), (5, 1, 2), (10, 3, 4)):
    PK["FAM"][x] = PK["family"](*x)


@lru_cache(None)
def schedule(window, good, stages, K, A, C, after, late, test=None):
    """Means for one signature: tops, cores spent, attempts at the last stage, kits, calls of Release, nonces, rounds. late: Mask takes a round of
    its own, on called attempts only. test: the calls of a round form a chain, in which a refusal opens the next call and a pass shuts it."""
    x = window ** (1 / stages)

    @lru_cache(None)
    def calls(n):      # calls, rounds, the chance of a signature and nonces, while n attempts inside the window wait
        if n == 0:
            return 0, 0, 0, 0
        g = min(n, C)
        ends = [((1 - good) ** g, g)] if test is None else [((1 - test) ** i * (test - good), i + 1) for i in range(g)] + [((1 - test) ** g, g)]
        spent, more = g if test is None else sum((1 - test) ** i for i in range(g)), lambda at: sum(p * calls(n - i)[at] for p, i in ends)
        return g + more(0), after + late + more(1), 1 - sum(p for p, _ in ends) + more(2), spent + more(3)

    def block(n):      # tops of the next block, cores, last stage, calls, rounds, chance of a signature
        alive = [0.985 * x ** s for s in range(stages)]
        rounds = 1 + sum(1 - (1 - a) ** n for a in alive[1:]) - (0 if A else 0.015 ** n)
        p, out = 0.985 * window, [A, (1 if WRONG else n) * sum(alive) / stages, n * alive[-1], 0, rounds, 0, 0]
        for i in range(n + 1):
            c = calls(i)
            for at, v in ((3, c[0]), (4, c[1]), (5, c[2]), (6, c[3])):
                out[at] += comb(n, i) * p ** i * (1 - p) ** (n - i) * v
        return out
    first = block(K)
    if A:
        later = block(A)
        total = [f + (1 - first[5]) * l / later[5] for f, l in zip(first, later)]
        tops, rounds = K + total[0], 1 + total[4]
    else:
        total = [f / first[5] for f in first]
        tops, rounds = K / first[5], total[4] + 1 / first[5]
    return dict(tops=tops, cores=total[1], last=total[2], kits=total[3] if late else total[2], calls=total[3], nonces=total[6], rounds=rounds)


def configs(e):
    T, f, h = e.T, e.f, max(e.T - e.f, 1)
    for top in e.tops:
        for b in (18, 19):
            m = min(e.matrices(), key=lambda m: e.total([(e.core(b, m, top), 1, 1536)])[0] * (1 + CO.cut(m["weight"], b) * 1536 / Q))
            for r, r2 in ((11, 9), (11, 10), (10, 10), (10, 9)):
                for pre, low, masks in e.digits(r2):
                    core, att = e.core(b, m, top, pre), e.attempt(r, r2, top, low, masks)
                    joint = comb(e.M, f) * 255 / 12 / 256 if top == "ring" else 0
                    spread, lost = sqrt(T * 1200 ** 2 / h + CO.noise(T, r, r2) ** 2 + joint), core["cut"] + 16
                    window, hint = (1 - (32 * 196 + lost) / Q) ** 1536, hints(round(spread, -2), round(196 + lost / 32, -1))[0]
                    for k in STOCK["scales"]:
                        step = k * Q / 2 ** 17
                        sigma, B, circle = sqrt(step ** 2 * (9 + T * 1.7 / h) + T * 32 * 1183 ** 2 / h), 843 / (3 * step), 2 ** 17 / (9 * step)
                        test = exp(-9.05 * B) * (1 - exp(-circle / 64)) * 64 / circle
                        good = test * (1 - 2 * ndtr(-(2 ** 19 - 196) / sigma)) ** 1280 * hint
                        yield dict(top=top, core=core, att=att, window=round(window, 5), good=round(good, 5), test=round(test, 5), name=f"{top}, b {b}, cells {r}, {r2}, k {k}, Shows {pre} and {low:.3g}")


def price(e, alone, c, plan, size=128, nonces=32, kits=256, chain=False):
    T, f, top, core, att = e.T, e.f, c["top"], c["core"], c["att"]
    s = schedule(c["window"], c["good"], *plan[:4], 2 if alone else 1, plan[4], c["test"] if chain else None)
    void = T * 1536 / Q
    tries, cores, last, kn, calls, fresh = s["tops"] / (1 - void), s["cores"], s["last"], s["kits"], s["calls"], s["nonces"]
    made, per, no = cores + tries * void, tries / size, nonce(e, 17)
    fx = e.batch(1536 * (core["rows"] * made + att["rows"] * tries) / per, 1536 * core["leaves"] * made / per, (top == "ring") * 1536 * (3 * made + tries) / per)
    key = (type(e).__name__, e.M, e.f, e.T, e.show, nonces, kits)
    if key not in FIXED:
        FIXED[key] = batch(e, 1280 * no["rows"] * nonces, 17, 1280 * (6 * nonces + 1)), batch(e, KIT["gates"] * kits, 41, 41 * kits)
    stock, pool = FIXED[key]
    kit = (KIT["gates"] + KIT["lifts"]) / 8
    every = fresh / nonces * stock["sent"] + kn * (kit * e.show * e.win / e.M + pool["sent"] / kits)
    got = fresh / nonces * stock["down"] + kn * (kit + pool["down"] / kits) + tries * 768 + 4416 * cores + calls * 200
    more = kn * (KIT["gates"] + KIT["drawn"]) * e.keys + fresh / nonces * stock["stream"] + kn / kits * pool["stream"]
    if alone:
        tags = e.tags_ahead(top)
        fx["sent"], fx["stream"] = fx["sent"] + size * tags, fx["stream"] + size * tags * 8 * e.keys
        helper = (calls * 256 * 37 + kn * (64 * 33 + 37 + 70 * T) + kn / kits * 130 * 37) * f / (e.M - T)
        online = tries * 768 + 4416 * cores + last * e.check(top)[0] + kn * 7 + calls * (70 + 70 * T + 3680)
        more += kn * 70 * (T + 1) * 8 * e.keys
    else:
        keys = (f + 1) * (33 + 37 + 33 + (130 if top == "ring" else 33))
        helper, online = 0, tries * 192 * e.opening(4) + 192 * e.opening(23) * cores + kn * 7 + calls * (keys + 3680)
        more += calls * 2 * keys * 8 * e.keys
    y = busiest(e, [(core, made, 1536), (att, tries, 1536), (no, fresh, 1280)], online, fx, per, every, helper)
    return dict(kB=max(y[:3]), down=y[4] + got / 1e3, secs=y[5] + more / CO.AES, rounds=s["rounds"], after=online / 1e3, plan=plan, at=c["name"], tops=tries, cores=cores, kits=kn, calls=fresh)


FIXED, TESTS = {}, []
plans = lambda most: [(st, K, A, C, late) for st in (1, 2, 3) for K in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20) for A in (0, 1, 2, 3, 4, 5, 6) for C in range(1, most + 1) for late in (0, 1) if A <= K and C <= K]
PLANS = plans(2)


def sweep(e, alone, tops=("binary", "ring"), **k):
    e.tops = tops
    cs = list(configs(e))
    keep = []
    for plan in ((1, 1, 1, 1, 0), (2, 1, 1, 1, 0), (1, 8, 2, 2, 0), (1, 12, 3, 2, 0)):      # the three best constants for each of four plans
        keep += sorted(cs, key=lambda c: price(e, alone, c, plan, **k)["kB"])[:3]
    keep = list({c["name"]: c for c in keep}.values())
    return [price(e, alone, c, p, **k) for c in keep for p in PLANS if alone or not p[4]]


def at(res, rounds):
    """The least bytes at this mean number of rounds, by one schedule or a mix of two under one profile."""
    own = {}
    for x in res:
        own.setdefault((x["at"], x["plan"][0]), []).append(x)
    return min((y for y in (least(v, rounds) for v in own.values()) if y), key=lambda y: y["kB"], default=None)


def least(res, rounds):
    hull = []
    for x in sorted(res, key=lambda x: (x["rounds"], x["kB"])):
        if hull and x["kB"] >= hull[-1]["kB"]:
            continue
        while len(hull) > 1 and (hull[-1]["kB"] - hull[-2]["kB"]) * (x["rounds"] - hull[-2]["rounds"]) >= (x["kB"] - hull[-2]["kB"]) * (hull[-1]["rounds"] - hull[-2]["rounds"]):
            hull.pop()
        hull.append(x)
    if rounds < hull[0]["rounds"]:
        return None
    for a, b in zip(hull, hull[1:] + hull[-1:]):
        if rounds <= b["rounds"] or a is b:
            t = 0 if a is b else (rounds - a["rounds"]) / (b["rounds"] - a["rounds"])
            mix = {k: (1 - t) * a[k] + t * b[k] for k in ("kB", "down", "secs", "after", "tops", "cores", "kits", "calls")}
            return dict(mix, near=a if t < 0.5 else b)


def row(name, e, alone, marks, **k):
    res = sweep(e, alone, **k)
    xs = [at(res, r) for r in marks]
    TESTS.extend((x["calls"], x["tops"]) for x in xs if x)
    print("  ", name, "|", " | ".join("-" if x is None else "%.0f/%.0f" % (x["kB"], x["down"]) for x in xs))
    x = xs[1]
    print("      at %.1f: %.1f tops, %.1f cores, %.1f kits, %.2f nonces, %.0f kB after the message, %.2g core-seconds; near: stages, K, A, C, late mask %s, %s; plans near the other marks: %s"
          % (marks[1], x["tops"], x["cores"], x["kits"], x["calls"], x["after"], x["secs"], x["near"]["plan"], x["near"]["at"], [y and y["near"]["plan"] for y in xs]), flush=True)
    if not alone:
        ys = [at(sweep(e, alone, chain=True, **k), r) for r in marks]
        print("      calls in a chain |", " | ".join("%.0f/%.0f" % (y["kB"], y["down"]) for y in ys), "| at %.1f: %.1f tops, %.1f cores, %.2f nonces, %.2g core-seconds" % (marks[1], ys[1]["tops"], ys[1]["cores"], ys[1]["calls"], ys[1]["secs"]), flush=True)
    return xs


print("1. Controls: blocks of one attempt with one top ahead return the printed rows; a mix stays under one profile; blocks of eight spend eight cores")
for name, e, alone, k, printed in (("17 of 25 on slots", Slots(25, 8, 17, 9), False, dict(nonces=36), ((43, 5.8), (38, 7.8))), ("13 of 25 alone", Seeds(25, 12, 13), True, {}, ((212, 7.2), (182, 9.4))),
                                   ("5 sign, 2 corrupt", Seeds(5, 2, 5), False, {}, ((105, 5.7), (94, 7.7)))):
    e.tops = ("binary", "ring")
    cs = list(configs(e))
    got = [min((price(e, alone, c, (st, 1, 1, 1, 0), **k) for c in cs), key=lambda x: x["kB"]) for st in (1, 2)]
    check(name + ": %.1f kB at %.2f rounds and %.1f at %.2f, printed %s" % (got[0]["kB"], got[0]["rounds"], got[1]["kB"], got[1]["rounds"], printed),
          all(abs(g["kB"] - p[0]) < 0.6 + p[0] / 200 and abs(g["rounds"] - p[1]) < 0.07 for g, p in zip(got, printed)))
    if name == "17 of 25 on slots":
        check("bytes received there: %.0f and %.0f kB, printed 222 and 188" % (got[0]["down"], got[1]["down"]), WRONG or abs(got[0]["down"] - 222) < 3 and abs(got[1]["down"] - 188) < 3)
e = Slots(4, 1, 3, 2)
e.tops = ("binary", "ring")
x = min((price(e, False, c, (2, 1, 1, 1, 0), nonces=32) for c in configs(e)), key=lambda x: x["kB"])
print("   Serac as printed, in two stages among four with one corrupt, on two slots: %.0f/%.0f at %.1f rounds" % (x["kB"], x["down"], x["rounds"]))
e = Slots(25, 8, 17, 9)
e.tops = ("binary", "ring")
names = [c["name"] for c in configs(e)]
short = {x.split(", Shows")[0] for x in names}
check("the %d sets of constants on nine slots have %d names, and only %d with the groups of digits left out (control)" % (len(names), len(set(names)), len(short)), len(set(names)) == len(names) > len(short))
pair = lambda name, stages: [dict(dict.fromkeys(("kB", "down", "secs", "after", "tops", "cores", "kits", "calls"), v), rounds=r, at=n, plan=(st,)) for r, v, n, st in ((3, 10, "a", 1), (5, 6, name, stages))]
got = [at(pair(*x), 4)["kB"] for x in (("b", 1), ("a", 2), ("a", 1))]
check("10 kB at 3 rounds and 6 at 5 give, at 4 rounds, %.0f under other constants, %.0f under other stages and %.0f under one profile (control)" % tuple(got), got == [10, 10, 8])
s = schedule(0.3, 0.9, 1, 8, 0, 1, 1, 0)
check("each attempt inside the window costs %.3f cores at any block size: %.3f in blocks of eight" % (1 / 0.3, s["cores"] / (s["tops"] * 0.985 * 0.3)), abs(s["cores"] / (s["tops"] * 0.985 * 0.3) - 1 / 0.3) < 1e-9)
if WRONG:
    sys.exit(len(bad) != 1)
SECOND, FIRST = (3.1, 3.2, 3.5, 4, 5, 6), (4.1, 4.2, 4.5, 5, 6, 7)
print("\n2. The second kind on slots, all M prepare and 2f + 1 sign: at", SECOND, "rounds")
for name, e, n in (("3 of 5, 1 corrupt, four prepare", Slots(4, 1, 3, 2), 32), ("3 of 5, 1 corrupt, five prepare", Slots(5, 1, 3, 2), 32), ("5 of 7, 2 corrupt", Slots(7, 2, 5, 3), 33), ("7 of 10, 3 corrupt", Slots(10, 3, 7, 4), 32),
                   ("9 of 13, 4 corrupt", Slots(13, 4, 9, 5), 35), ("17 of 25, 8 corrupt", Slots(25, 8, 17, 9), 36)):
    row(name, e, False, SECOND, nonces=n)
print("\n3. The second kind on all seeds, 2f + 1 prepare and sign: at", SECOND, "rounds")
for f in (1, 2, 3, 4, 8, 12):
    row(f"{2 * f + 1} sign, {f} corrupt", Seeds(2 * f + 1, f, 2 * f + 1), False, SECOND)
print("\n4. The first kind, f + 1 sign alone: at", FIRST, "rounds")
for f in (2, 4, 8, 12):
    row(f"{f + 1} of {2 * f + 1}", Seeds(2 * f + 1, f, f + 1), True, FIRST)
row("nine of 25 on slots, 8 corrupt", Slots(25, 8, 9, 9), True, FIRST, tops=("binary",), nonces=36)
PLANS = plans(3)
x = at(sweep(Seeds(25, 12, 13), True), 4.1)
most, tops = (max(v) for v in zip(*TESTS))
check("with calls apart a signature opens %.1f tops and calls Release on %.3f attempts at most, so 2^64 signatures stay within 2^65 calls; control: with three at a time 13 of 25 send %.0f/%.0f at 4.1 and call it on %.2f" % (tops, most, x["kB"], x["down"], x["calls"]), most <= 2 < x["calls"])
sys.exit(1 if bad else 0)
