"""Prices of Serac (ideas/test-hidden/serac.md), on the counts of the engine on seeds.

Run:  python3 moulin_cores_costs.py              (about a minute)
      python3 moulin_cores_costs.py --controls   doubles the gates of a nonce and of a core; the checks of section 1 must then fail

An entry gives kB sent by the busiest party (by the busiest helper) / kB received by a signer for a later signature, at a mean number of
rounds after the message, with batches of attempts, nonces and kits made ahead. The search runs over places, cells, tops, the scale k,
stages and one attempt opened ahead or none. First signatures and fills are printed apart, and the set-up, key generation and the store
are not counted. Kits count as they are used, where the stored runs with f + 1 signers count whole pools. Work is a count at the rates
of streams in _cores.py and of products and labels in seed_engine_costs.py, with the times in nonce, and for a signature the stored runs took about half of it or less (section 7, which reads their rows).
"""
import contextlib
import io
import json
import random
import sys
from itertools import combinations
from math import ceil, comb, exp, log2, sqrt
from pathlib import Path

from scipy.special import ndtr

import _cores as CO
from _local_cores import hints

HERE, Q, TWICE, bad = Path(__file__).resolve().parent, CO.Q, 2 if "--controls" in sys.argv else 1, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def part(name, mark):
    space = {"__file__": str(HERE / name), "__name__": name}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE / name).read_text().split(mark)[0], space)
    return space


PK, NU = part("seed_packed_costs.py", "pair = lambda"), part("nunatak_cores_costs.py", "show = lambda x")
Seeds, Slots = PK["SE"]["Cores"], PK["Slots"]
STOCK = dict(eta=4, nu=843, n=17, scales=(320, 384, 480))
SD2, LEVEL, COMPARED, KIT = 1.7, 9.05, 60, dict(gates=10 * 62 + 47 + 11 + 40 + 40 + 57, lifts=41 * 42 // 2 - 1 + 41, drawn=10 * 51 + 48 + 41 * 21 + 49 + 7000)      # moulin_cores_table.py; 7,000 bits stand for the products on 42 pieces of 64 bits


squares = lambda n, m: sum(n - i for i in range(m))      # bit i is lifted modulo 2^(n - i), and a square modulo 2^n takes n bits


def nonce(e, n, m=5, gates=None, compared=COMPARED):
    """Bits for one place of a nonce: products of the index, the comparison, the choice, squares of lifted bits, and a fifth of a value of u."""
    gates = TWICE * (gates or 2 ** m - m - 1 + compared + m)
    lifts = squares(n, m) + n      # the sign has an odd weight
    times = (4 * 0.73 + 2.2 * 1.75 if e.show < 0.15 else 4 * 0.38 + 2.2 * 1.04) * 1e-9      # units for pieces of 16 and 32 bits times eight or five coordinates (ring_piece_times.py sets measured times beside them)
    sent = (gates + lifts + n / 5) * (1.01 if e.show < 1 else 1)
    return dict(show=sent, deal=0, dealers=0, every=0, signer=0, deal_down=0, down=0, masks=0, leaves=0, full=0, rows=gates,
                stream=e._masks(gates + lifts + n / 5) + (compared + m) * e.keys + (times * e.keys + 16e-6) * CO.AES)      # the last term: 256 products in the ring for u


def batch(e, rows, n, products):
    """A batch of gates on bits beside products in a ring of n bits, whose check costs n / 4 times that of the ring of four bits."""
    x, y = e.batch(rows, 0), e.batch(rows, 0, products)
    return {key: x[key] + (y[key] - x[key]) * n / 4 for key in x}


def spread(kinds, pool):
    """kinds: (parties, own load, least and largest share). The shares of the pool that leave the busiest party least: all fill up to one level."""
    shares = lambda level: [min(max(level - own, low), high) for _, own, low, high in kinds]
    held = lambda level: sum(k[0] * x for k, x in zip(kinds, shares(level)))
    ends = sorted(own + x for n, own, *span in kinds if n for x in span)
    a, b = next(((a, b) for a, b in zip(ends, ends[1:]) if held(b) >= pool), ends[-2:])
    return shares(a + (b - a) * (pool - held(a)) / (held(b) - held(a)) if held(b) > held(a) else b)


def busiest(e, items, online, fx, per, every, helper):
    """kB from a signer, from a helper of the panel of 2f + 1, which deposits 'helper' bytes, from another helper and from all, if inputs (and gates,
    beside spare preparers) go where the load is least; kB received; seconds. Where all preparers send each gate, no party falls under its own gates."""
    p, H = lambda key: sum(l[key] * c * n for l, c, n in items), e.M - e.T
    sh, sg = p("show") * e.show / 8, p("signer") / 8 + online
    pool, cap = e.win * sh + p("deal") / 8, sh + sum(l["deal"] * c * n / l["dealers"] for l, c, n in items if l["dealers"]) / 8
    own = sum(l["deal"] * c * n for l, c, n in items if not l["dealers"]) / 8 / e.T
    base, low, panel = p("every") / 8 + p("masks") * e.mask / 8 + fx["sent"] * per + every, sh if e.win == e.M else 0, 2 * e.f + 1 - e.T if helper else H
    x, y, z = spread(((e.T, sg, low + own, cap + own), (panel, helper, low, cap), (H - panel, 0, low, cap)), pool)
    sent = (base + sg + x) / 1e3, (base + helper + y) / 1e3 * (H > 0), (base + z) / 1e3 * (H > panel)
    return (*sent, e.T * sent[0] + panel * sent[1] + (H - panel) * sent[2], *CO.Engine.total(e, items, 0, fx, per)[1:])


whole = lambda e, n: n if e.g else ceil(n / round(1 / e.show)) * round(1 / e.show)      # a nonce or a kit lies in one slot


def rows(e, alone, key=STOCK, size=128, nonces=32, kits=256, tops=("binary", "ring"), turn=1.0, outside=True, margin=None, first=False, only=None):
    """alone: the first kind, with tags and deposits. Else the second kind, where 2f + 1 or more sign. turn: the share of messages that a party signs;
    it approves the others by MACs, in one more round. outside: holders that take no turn fill the panels, and else the approvers do.
    only: a schedule, or the whole profile of a row, which a key keeps for its first batch and its fills.
    The top ahead rides on the first stage, so after a challenge that is refused (0.015 of all) it travels alone."""
    T, f, out = e.T, e.f, []
    h = max(T - f, 1)
    for top in tops:
        for b in (18, 19):
            m = min(e.matrices(), key=lambda m: e.total([(e.core(b, m, top), 1, 1536)])[0] * (1 + CO.cut(m["weight"], b) * 1536 / Q))
            for r, r2 in ((11, 9), (11, 10), (10, 10), (10, 9)):
                for pre, low, masks in e.digits(r2):
                    core, att = e.core(b, m, top, pre), e.attempt(r, r2, top, low, masks)
                    core = dict(core, show=TWICE * core["show"])
                    joint = comb(e.M, f) * 255 / 12 / 256 if top == "ring" else 0
                    spread, lost, edge = sqrt(T * 1200 ** 2 / h + CO.noise(T, r, r2) ** 2 + joint), core["cut"] + 16, margin or 49 * key["eta"]
                    window, hint = (1 - (32 * edge + lost) / Q) ** 1536, hints(round(spread, -2), round(edge + lost / 32, -1))[0]
                    for k in key["scales"]:
                        step = k * Q / 2 ** 17
                        sigma, B, circle = sqrt(step ** 2 * (9 + T * SD2 / h) + T * 32 * 1183 ** 2 / h), key["nu"] / (3 * step), 2 ** key["n"] / (9 * step)
                        test, fit = exp(-LEVEL * B) * (1 - exp(-circle / 64)) * 64 / circle, (1 - 2 * ndtr(-(2 ** 19 - 196) / sigma)) ** 1280 * hint
                        box = key.get("box") and min((e.nonce(b0, m) for b0 in (18, 19, 20)), key=lambda y: e.total([(y, 1, 1280)])[0] * (1 + y["cut"] * 5000 / Q))
                        if box:
                            test, fit = (1 - (16 * 196 + box["cut"]) / Q) ** 1280 / 0.985, 0.99
                        for stages in (1, 2, 3, 6):
                            for ahead in (1, 0):
                                profile = (stages, ahead, top, b, r, r2, pre, low, k)
                                if only and profile[:len(only)] != only:
                                    continue
                                x, a = window ** (1 / stages), 1 / (0.985 * window * test * fit)
                                opened, void = 0.985 * sum(x ** i for i in range(stages)), T * 1536 / Q
                                cores, last, calls, tries = a * opened / stages, a * 0.985 * x ** (stages - 1), 1 / (test * fit), (a + ahead) / (1 - void)
                                made, count, fresh, nb, kb, kn = cores + tries * void, size, calls, nonces, kits, last
                                if first:      # one batch of six attempts on six new cores and nonces, and four kits; nonces fill whole rows of slots
                                    made, count, kb, kn, tries = 6, 6, 4, 4, 6
                                    fresh = nb = ceil(6 / round(1 / e.show)) * round(1 / e.show)
                                if first == "fill":      # a whole batch on new items, with its nonces and one pool, and nothing that follows a message; nonces and kits fill whole rows of slots
                                    made, count, fresh, kn, tries, cores, last, calls = size, size, whole(e, size), whole(e, kits), size, 0, 0, 0
                                    nb, kb = fresh / ceil(fresh / nonces), kn      # a whole number of batches of nonces
                                topped, per, no = tries * (first != "fill"), tries / count, dict(box, show=TWICE * box["show"]) if box else nonce(e, key["n"])      # Top is charged on void attempts too, which close before it: an overcount by the share void, under 0.5% up to 25 signers
                                kn, nb = (0, 1e9) if box else (kn, nb)
                                fx = e.batch(1536 * (core["rows"] * made + att["rows"] * tries) / per, (1536 * core["leaves"] * made + 1280 * no["leaves"] * fresh) / per, (top == "ring") * 1536 * (3 * made + tries) / per)
                                stock, pool = batch(e, 1280 * no["rows"] * min(nb, 99), key["n"], 1280 * (6 * min(nb, 99) + 1)), batch(e, KIT["gates"] * kb, 41, 41 * kb)
                                kit = (KIT["gates"] + KIT["lifts"]) / 8
                                every = fresh / nb * stock["sent"] + kn * (kit * e.show * e.win / e.M + pool["sent"] / kb)
                                got = fresh / nb * stock["down"] + kn * (kit + pool["down"] / kb) + topped * 768 + 4416 * cores + calls * 200
                                more = kn * (KIT["gates"] + KIT["drawn"]) * e.keys + fresh / nb * stock["stream"] + kn / kb * pool["stream"]
                                if alone:
                                    tags = e.tags_ahead(top)
                                    fx["sent"], fx["stream"] = fx["sent"] + count * tags, fx["stream"] + count * tags * 8 * e.keys
                                    helper = fresh * 256 * 37 + kn * (64 * 33 + 37 + 70 * T) + kn / kb * 130 * 37
                                    online = topped * 768 + 4416 * cores + last * (e.check(top)[0] + 7) + calls * (70 + 70 * T + 3680)
                                    more, after = more + kn * 70 * (T + 1) * 8 * e.keys, 2
                                    if box:
                                        helper, online = 0, topped * 768 + 4416 * cores + calls * (3680 + e.check(top)[0]) + 1600 / fit
                                else:
                                    keys = (f + 1) * (33 + 37 + 33 + (130 if top == "ring" else 33))
                                    helper, online = 0, topped * 192 * e.opening(4) + 192 * e.opening(23) * cores + last * 7 + calls * (keys + 3680)
                                    more, after = more + calls * 2 * keys * 8 * e.keys, 1
                                y = busiest(e, [(core, made, 1536), (att, tries, 1536), (no, fresh, 1280)], online, fx, per, every, helper)
                                one = lambda item, n: e.total([(item, 1, n)])
                                out.append(dict(kB=max(y[1], turn * y[0] + (1 - turn) * (y[1 + outside] + 0.032 * T)), helper=y[1], down=y[4] + got / 1e3, secs=y[5] + more / CO.AES,
                                                rounds=(1 + 0.015 * a if ahead else a) + a * opened + after * calls + (turn < 1), rates=(x, test * fit, after), made=(fresh, fresh / nb, kn), plan=(stages, ahead), profile=profile, after=online / 1e3, all=y[3] / 1e3, signer=y[0],
                                                at=f"{top}, b {b}, cells {r}, {r2}, k {k}, sigma {sigma:.0f}, B {B:.4f}, test {test:.3f}, window {window:.3f}, format {fit:.3f}, stages {stages}, ahead {ahead}; "
                                                   f"{a:.2f} attempts, {cores:.2f} cores, {calls:.2f} nonces, {last:.2f} kits; a core {one(core, 1536)[0]:.1f}, a nonce {one(no, 1280)[0]:.1f} kB"))
    return out


pick = lambda res, rounds: min((x for x in res if x["rounds"] <= rounds), key=lambda x: x["kB"], default=None)
show = lambda x: "-" if x is None else "%.0f (%.0f)/%.0f at %.1f" % (x["kB"], x["helper"], x["down"], x["rounds"])


def table(name, e, alone, at=(7.3, 9.4, 12.4, 15.5, 22), full=9.4, **k):
    res = rows(e, alone, **k)
    print("  ", name, "|", " | ".join(show(pick(res, r)) for r in at))
    if full:
        x, small = pick(res, full), 8 if e.show == 1 else ceil(8 * e.show) * round(1 / e.show)
        print(f"      at {x['rounds']:.1f}: {x['at']}; {x['after']:.0f} kB after the message, all parties {x['all']:.2f} MB, {x['secs']:.2g} core-seconds;",
              "first signature", show(pick(rows(e, alone, **dict(k, first=True, only=x["profile"])), 99)), "; fill %.1f MB sent, %.1f received, %.0f core-minutes" % (lambda y: (y["kB"] / 1e3, y["down"] / 1e3, y["secs"] / 60))(pick(rows(e, alone, **dict(k, first="fill", only=x["profile"])), 99)),
              f"; batches of 32, {small} and 64:", show(pick(rows(e, alone, **dict(k, size=32, nonces=small, kits=64)), full)), flush=True)


print("1. Controls")
e = Seeds(25, 12, 13)
x = min(y["kB"] for y in rows(e, True, dict(STOCK, scales=(320,), box=True), tops=("binary",), only=(3, 1)))
check("with the uniform nonce and public test of Nunatak on cores the model sends %.0f kB at 13 of 25, the 228 of that design within 3%%" % x, abs(x / 228.3 - 1) < 0.03)
coin = nonce(e, 17, 4, compared=43)["rows"]
check("a table of 16 cells takes %d gates, the 58 of Pingo's coin, and squares modulo 16, 8 and 4 take the 9 bits of a core" % coin, coin == 58 and squares(4, 3) == 9)
if TWICE > 1:
    print(len(bad), "of 2 checks fail")
    sys.exit(len(bad) != 2)
print("   a place of a nonce: %.1f bits; a kit: %d bits" % (nonce(e, 17)["show"], KIT["gates"] + KIT["lifts"]))


def played(x, runs=400000):
    """Mean rounds of the schedule with one attempt ahead, played on the rates of a row, and the rounds among them in which only a later top travels."""
    rng, (stage, good, after), total, lone = random.Random(1), x["rates"], 0, 0
    for _ in range(runs):
        total += 1
        while True:
            if rng.random() < 0.015:
                total, lone = total + 1, lone + 1
                continue
            ran = next((i + 1 for i in range(x["plan"][0]) if rng.random() >= stage), 0)
            total += ran or x["plan"][0] + after
            if not ran and rng.random() < good:
                break
    return total / runs, lone / runs


x = pick(rows(Slots(25, 8, 17, 9), False, nonces=36), 8.2)
got, lone = played(x)
check("at 17 of 25 the schedule, played, takes %.2f rounds and the model %.2f; control: %.2f if a top never travels alone" % (got, x["rounds"], got - lone), abs(got - x["rounds"]) < 0.025 < abs(got - lone - x["rounds"]))
x, miss = Seeds(7, 3, 4), lambda *y: sum(not set(U) & set(y) for U in combinations(range(7), 3))
check("among seven a party reads %.1f seeds under a dealer's value and %.1f under a value of one of four signers, as a list of the sets gives; control: %d if it never owns the value" % (x.known, x._own(), miss(0, 1)),
      (round(7 * x.known), round(4 * x._own())) == (sum(miss(0, d) for d in range(7)), sum(miss(0, d) for d in range(4))) and x.known != miss(0, 1))
print("\n2. f + 1 of 2f + 1 sign alone, all seeds, batches of 128 attempts, 32 nonces and 256 kits: within 7.3, 9.4, 12.4, 15.5 and 22 rounds")
for f in (2, 3, 4, 6, 8, 10, 12):
    e = Seeds(2 * f + 1, f, f + 1)
    table(f"{f + 1} of {2 * f + 1}", e, True)
    print("      Nunatak on cores in one, two and three stages:", ", ".join("%.0f/%.0f at %.1f, %.2g s" % (x[0], x[1], x[3], x[2]) for x in (min(NU["best"](e, top, s, size=128) for top in ("binary", "ring")) for s in (1, 2, 3))))
print("\n3. All 2f + 1 sign: within 6.2, 8.2, 10.5, 13.5 and 22 rounds")
for f in (2, 4, 8, 12):
    table(f"{2 * f + 1} sign, {f} corrupt", Seeds(2 * f + 1, f, 2 * f + 1), False, (6.2, 8.2, 10.5, 13.5, 22), 8.2)
print("\n4. Slots")
for name, e in (("17 of 25, 8 corrupt", Slots(25, 8, 17, 9)), ("9 of 13, 4 corrupt", Slots(13, 4, 9, 5))):
    table(name, e, False, (6.2, 8.2, 10.5, 13.5, 22), 8.2, nonces=36 if e.M == 25 else 35)
e = Slots(25, 8, 9, 9)
table("nine of 25 sign alone, 8 corrupt", e, True, tops=("binary",), nonces=36)
x = pick(rows(e, True, nonces=36, first="fill", only=pick(rows(e, True, tops=("binary",), nonces=36), 9.4)["profile"]), 99)
least, mean = (135 * 256 * 37 + 261 * (64 * 33 + 37 + 70 * 9) + 130 * 37 + 15 * 160 * nonce(e, 17)["show"]) / 1e3, (x["all"] * 1e3 - 9 * x["signer"]) / 16
check("in a fill a helper of the panel sends %.1f MB, over the %.1f MB of its deposits and its gates for nonces; control: the mean over all 16 helpers, %.1f MB, lies under them" % (x["helper"] / 1e3, least / 1e3, mean / 1e3), mean < least < x["helper"])
check("this fill makes %d nonces in %g batches and %d kits, which are 15 and 29 whole rows of nine slots" % x["made"], x["made"] == (15 * 9, 4, 29 * 9))
for outside in (True, False):
    table("nine in turns among 17, with one more round in each limit, and deposits from the " + ("other eight holders" if outside else "approvers"), e, True, (8.3, 10.4, 13.4, 16.5, 23), tops=("binary",), nonces=36, turn=9 / 17, outside=outside, full=None)
print("      Nunatak on cores, nine fixed:", ", ".join("%.0f/%.0f at %.1f, %.2g s" % (x[0], x[1], x[3], x[2]) for x in (NU["best"](e, "binary", s, size=128) for s in (1, 2, 3))))
print("      nine in turns among 17:", ", ".join("%.0f/%.0f at %.1f" % (x[0], x[1], x[3]) for x in (NU["best"](e, "binary", s, size=128, among=17) for s in (1, 2, 3))))
print("\n5. Levers outside the theorem. A key that leans (rung 3): s2 on six values, s1 of deviation 5.1, a ring of 18 bits; a free test near the cut at the margin 156")
lean = dict(eta=2.5, nu=STOCK["nu"] * 5.1 / sqrt(20 / 3), n=18, scales=(320, 384, 480))
for name, e, alone, at in (("17 of 25 on slots", Slots(25, 8, 17, 9), False, (6.2, 8.2, 10.5, 13.5, 22)), ("13 of 25 alone", Seeds(25, 12, 13), True, (7.3, 9.4, 12.4, 15.5, 22))):
    table(name + ", leaning key", e, alone, at, None, key=lean)
    table(name + ", test near the cut", e, alone, at, None, margin=156)
print("\n6. The term for AES, at most 2 to the: a batch of 128 attempts on new cores, of 36 nonces, of 256 kits, and one release; all bits at a seed read as one stream, two hidden seeds")
term = lambda bits: ceil(log2(2 * (bits / 128) ** 2) - 129)
for name, e, alone, at in (("13 of 25 alone", Seeds(25, 12, 13), True, 9.4), ("25 sign", Seeds(25, 12, 25), False, 8.2), ("17 of 25 on slots", Slots(25, 8, 17, 9), False, 8.2), ("nine of 25 alone on slots", Slots(25, 8, 9, 9), True, 9.4)):
    _, _, top, b, r, r2, pre, low, _ = pick(rows(e, alone, tops=("binary",) if alone and e.show < 1 else ("binary", "ring")), at)["profile"]
    m = min(e.matrices(), key=lambda m: e.total([(e.core(b, m, top), 1, 1536)])[0] * (1 + CO.cut(m["weight"], b) * 1536 / Q))
    core, att, n = e.core(b, m, top, pre), e.attempt(r, r2, top, low, next(d[2] for d in e.digits(r2) if d[:2] == (pre, low))), 128 * 1536
    e.batch(n * (core["rows"] + att["rows"]), n * core["leaves"], (top == "ring") * 4 * n)
    first = (n * (core["stream"] + att["stream"]) + e.last["stream"]) / e.keys + alone * 128 * 8 * e.tags_ahead(top)
    folds = 8 * 120 * (33 + 41 * 33)      # masks of levels, last masks and blinds, in bits and in the widest ring
    print("  ", name, term(first), term(36 * 1280 * (91 + 65 + 7 * 32) + folds), term(256 * (KIT["gates"] + 10 * 51 + 48 + 42 * 64 + alone * 560 * (e.T + 1)) + folds), "-" if alone else term(16 * (e.f + 1) * (33 + 37 + 33 + 130)))
    if name == "25 sign":
        check("control: the same count for local tests in the engine's script is 2^-89", term(first) == -89)

print("\n7. Work in core-seconds: the count; the count at the rate of streams in the engine's rows; the stored run, at its busiest party")
bench = lambda name: [json.loads(x) for x in (HERE / "../../.." / name).read_text().splitlines()]
RUNS = bench("benchmarks/rows/serac.jsonl")
gates = {r["setting"]["n"]: r["value"] / 1e3 for r in bench("benchmarks/rows/seed-engine.jsonl") if r["what"] == "cpu-party-batch" and (r["setting"]["batch"], r["setting"]["streams"]) == ("gates", "aes")}
FAST = 33 * 2 ** 16 * (comb(16, 8) - comb(12, 6)) / (gates[17] - gates[13])      # as in section 4 of cores_engine.py
run = lambda e, what: next(r["value"] / 1e3 for r in RUNS if r["what"] == what and (r["setting"]["t"], r["setting"]["n"], r["setting"]["batch"]) == (e.T, e.M, 128) and "guards" not in r["setting"])


def work(e, alone, at, n, rate):
    """Seconds for a later signature, a fill, a nonce with its share of a batch, and a kit with its share of a pool. The products in a kit keep their time."""
    keep, drawn = CO.AES, KIT["drawn"]
    CO.AES, KIT["drawn"] = rate, drawn + 7000 * (rate / keep - 1)
    x, no = pick(rows(e, alone, nonces=n), at), nonce(e, 17)
    out = (x["secs"], pick(rows(e, alone, nonces=n, first="fill", only=x["profile"]), 99)["secs"],
           e.total([(no, 1, 1280)])[2] + batch(e, 1280 * no["rows"] * n, 17, 1280 * (6 * n + 1))["stream"] / n / rate,
           ((KIT["gates"] + KIT["drawn"]) * e.keys + batch(e, KIT["gates"] * 256, 41, 41 * 256)["stream"] / 256) / rate)
    CO.AES, KIT["drawn"] = keep, drawn
    return out


share, PK["FAM"][10, 3, 4] = [], PK["family"](10, 3, 4)
for name, e, alone, at, n in (("3 of 5 alone", Seeds(5, 2, 3), True, 9.4, 32), ("5 of 9 alone", Seeds(9, 4, 5), True, 9.4, 32), ("all five sign", Seeds(5, 2, 5), False, 8.2, 32),
                              ("5 of 7 on slots", Slots(7, 2, 5, 3), False, 8.2, 36), ("7 of 10 on slots", Slots(10, 3, 7, 4), False, 8.2, 36),
                              ("9 of 13 on slots", Slots(13, 4, 9, 5), False, 8.2, 35), ("17 of 25 on slots", Slots(25, 8, 17, 9), False, 8.2, 36)):
    count, fast, ran = work(e, alone, at, n, CO.AES), work(e, alone, at, n, FAST), [run(e, "cpu-party" + x) for x in ("", "-fill", "-nonce", "-kit")]
    share.append((ran[0] / count[0], ran[3] / count[3]))
    print("  ", name, "|", " | ".join("%s %.3g; %.3g; %.3g" % x for x in zip(("signature", "fill", "nonce", "kit"), count, fast, ran)))
ring = lambda e: 1280 * (nonce(e, 17)["stream"] - e._masks(nonce(e, 17)["show"] / (1.01 if e.show < 1 else 1)) - (COMPARED + 5) * e.keys) / CO.AES
print("   of the count, ring values take %.1f s in a nonce at 17 of 25, and with the products in kits" % ring(e), ", ".join("%.0f" % (x["made"][0] * ring(e) + x["made"][2] * 7000 * e.keys / CO.AES) for e, x in (
    (e, pick(rows(e, alone, **k), at)) for e, alone, at, k in ((Seeds(25, 12, 13), True, 9.4, {}), (Seeds(25, 12, 25), False, 8.2, {}), (e, False, 8.2, dict(nonces=36)), (Slots(25, 8, 9, 9), True, 9.4, dict(nonces=36, tops=("binary",)))))),
      "s in a signature at 13 of 25, 25 of 25, 17 of 25 on slots and nine of 25 on slots")
check("for a signature the runs took about a sixth of the count with no slots, a quarter at 5 of 7 and 7 of 10 and half at 9 of 13 and 17 of 25, and a kit on slots took %.2f to %.1f times its count" % (min(y for _, y in share[3:]), max(y for _, y in share[3:])),
      all(a < x < b for (x, _), (a, b) in zip(share, [(0.15, 0.19)] * 3 + [(0.22, 0.3)] * 2 + [(0.43, 0.58)] * 2)))
sys.exit(1 if bad else 0)
