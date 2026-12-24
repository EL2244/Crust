#!/usr/bin/env python3
"""The first signature of a new set on a short session (proofs/glaze-samples-short.md), on the rows for 2^44 attempts of each party.
Run: python3 corner_short_session_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath)

kB sent; received by one party (mean rounds after the message, which names the set). Rows 91 to 95 are defined here only to be priced, and no theorem covers them.
Controls: the search of sized_samples_prices.py returns the printed 75; 136 and 84; 145, the count here with no new lever returns 75; 136, and coins in the clear are true and false openings leave their error.
"""
import random

import _corner_short as short
import glaze_finished_prices as finished
import lasting_samples_levers as levers
import sized_samples_rows as rows_
from scipy import stats
from sized_samples_prices import *

PRICED = [Sized(91, F87, 17, 25, 18, 97500, 24000, 50000, 4991, 51, 862000000, 64, 160, 1550, 10, 4, 1014, 4096, LESS, 4, 44, 1),
          Sized(92, F87, 17, 25, 19, 95000, 23500, 50000, 4388, 46, 792000000, 64, 130, 1389, 10, 4, 1016, 4096, LESS, 4, 44, 1),
          Sized(93, F87, 17, 25, 21, 95000, 23500, 50000, 3634, 48, 710000000, 64, 100, 1197, 9, 3, 1016, 5461, LESS, 4, 44, 1),
          Sized(94, F87, 17, 25, 25, 100000, 23500, 50000, 2793, 23, 630000000, 64, 0, 993, 9, 2, 1016, 8192, LESS, 4, 44, 1),
          Sized(95, F65, 17, 25, 19, 117500, 28500, 50000, 10741, 151, 1622000000, 64, 0, 3388, 15, 25, 968, 2621, TILT, 0, 44, 1)]
by.update({r.no: r for r in PRICED})
MULTIPLY = {"tossed": 5, "dash": 4, "one": 3}


@functools.cache
def bytes_(r, blocks, groups, test, early, wires=True, tree=True, six=None):
    """Bytes of a session that do not wait for a word, of the program of one block, of a block and of a call; slots; rounds of the program; values on samples.
    six serves the estimate for six rounds: the new masks of a coin and the forms of each of its five lanes, with the masks of a Check on six lanes in each group."""
    s, k, c = r.signers, r.k, blocks * r.k
    spare = lambda n: six[0] + 5 * (six[1] + 1) if six else 6 * (n + 1)
    if wires:
        a, first, later, _, rounds = short.shape(r.chain, r.comb)
        q = first + later
        n, prods, last, slots = short.layout(r.chain, r.comb, c, 4 * (c if early else blocks), c * spare(a + q) if early else 5 * groups * (a + q + 1))
    else:
        (slots, n, prods, _, _), (a, q, _, rounds), last = levers.layout(r, blocks, groups, tree, True, 5), levers.coin(r.chain, r.comb, tree, True), up(blocks * (k + 4), 256)
    row = next((y for y in levers.CLASSES if 256 * n <= y["slots"] and y["hashed"] == (test != "tossed")), None)
    if row is None or groups > 64 or prods > 3 * n:
        return None
    bits, m, lg, o = 132 - row["t"], row["m"], ceil(log2(s)), s - 1
    tests, check = levers.tests(s, groups, 5, m, 1)
    tests, values = costs.add(tests, (m * row["zbits"] / 8, m * (row["zbits"] + lg) / 8)), m + 8 + 10 * groups
    if test == "one":
        m, handed = 3 * up(m, 3), 2 + (12 if six else 10) * groups
        pair = smp.sample("Q", handed) + smp.counters("Q", 2 * m + handed) + 2 * 16.5 + smp.HASH + 2 * smp.TAG
        tests, values = (smp.sample("Q", 2 * m) + 16.5 * m + o * pair, o * (smp.sample("Q", 2 * m) + 16.5 * m + pair)), 2 * m + handed
    fixed = costs.add((64, 64 * s), (32 * n * bits, 32 * (n * bits + last * lg + (n - last) * lg / s)), tests, (192 + 32 * o, 192 * s + 32 * o), costs.listed(s, 48 * blocks + 96),
                      (32 * prods * (engine.bt(s) - 43), 32 * prods * lg / s), (5.5 * 5 * groups * (not early),) * 2)
    program = 5.5 * k * (a + q + 1 + early * (spare(a + q) + 4))
    listed, handed = smp.proof(sum(counts(r)[:3]), 4)
    (each, call), more = parts(r, k, False, listed + ZED + SALT + handed), 5.5 * 5 * (a + q) * (not early) + check
    return fixed, program, each, (call[0] + (r.t - 2) * handed + more, call[1] + more), slots, rounds, values


@functools.cache
def stage_(r, j, left, once):
    """One stage of j blocks, left groups and once calls at a time: mean calls, mean turns of calls, and the chance to end unsigned by groups left."""
    p, q, f = classes(r, r.k, RULE)
    calls = turns = 0.0
    out = {}
    for n in itertools.product(range(j + 1), repeat=4):
        if sum(n) > j:
            continue
        w = math.factorial(j) / math.prod(math.factorial(x) for x in (*n, j - sum(n))) * math.prod((p * a) ** x for a, x in zip(q, n)) * (1 - p) ** (j - sum(n))
        order = [y for y, x in zip(f, n) for _ in range(x)][:left]
        for i in range(0, len(order), once):
            calls, turns = calls + w * len(order[i:i + once]), turns + w
            w *= math.prod(1 - y for y in order[i:i + once])
        out[left - len(order)] = out.get(left - len(order), 0) + w
    return calls, turns, out


@functools.cache
def walk_(r, j, stages, groups, once):
    """A pool: mean stages reached, stages reached before the last, calls, turns of calls, and the chance that it does not sign."""
    state, reach, calls, turns, dead = {groups: 1.0}, [], 0.0, 0.0, 0.0
    for _ in range(stages):
        new = {}
        reach.append(sum(state.values()))
        for g, w in state.items():
            c, t, out = stage_(r, j, min(g, j), once)
            calls, turns = calls + w * c, turns + w * t
            for x, u in out.items():
                rest = g - min(g, j) + x
                if rest:
                    new[rest] = new.get(rest, 0) + w * u
                else:
                    dead += w * u
        state = new
    return sum(reach), sum(reach[:-1]), calls, turns, dead + sum(state.values())


def one(r, j, stages, groups, test, early, once, bound, stock=True, wires=True, tree=True):
    """Pools repeat until one signs. With bound, the next stage is committed and its coins are made one stage ahead, so it takes two rounds."""
    x = bytes_(r, j * stages, groups, test, early, wires, tree)
    if x is None:
        return None
    fixed, program, each, call, slots, rounds, values = x
    used, before, calls, turns, miss = walk_(r, j, stages, groups, once)
    ahead = 1 + before
    opened = ahead if bound or rounds > 1 and (wires or j == 1 and rounds <= 4) else used if wires else stages
    cells = r.k * 352 * r.fmt.k + 48
    ready = max(MULTIPLY[test] + rounds + 1, 5) + (not stock)
    cost = [(w + opened * j * program + used * j * e + calls * c + (ahead - used) * j * cells * bound * (1 - side)) / (1 - miss) for side, (w, e, c) in enumerate(zip(fixed, each, call))]
    return dict(cost=cost, rounds=(ready + (3 - bound) * (used - 1) + (3 - early) * turns) / (1 - miss), path=ready + 3 - early, ready=ready, j=j, stages=stages, groups=groups, test=test, early=early, once=once,
                bound=bound, slots=slots, pools=1 / (1 - miss), miss=miss, attempts=(ahead if bound else used) * j * r.k / (1 - miss), listed=j * stages * r.k / (1 - miss), calls=calls / (1 - miss), k=r.k, values=values,
                waits=[w + j * program * (1 + (stages > 1 and bool(bound or rounds > 1))) + j * cells * (1 - side) for side, w in enumerate(fixed)])


@functools.cache
def search(r, tests=("tossed", "dash", "one"), earlies=(0, 1), most=16, **o):
    found = []
    for j, g, test, early, once, bound in itertools.product(range(1, most + 1), range(1, 5), tests, earlies, (1, 2), (0, 1)):
        for stages in range(1 + bound, 7):
            x = one(r, j, stages, g, test, early, once, bound, **o)
            if x is None:
                break
            found.append(x)
    return found


def by_lot(r, x, runs=40000):
    rng, (p, q, f), total = np.random.default_rng(5), classes(r, r.k, RULE), 0
    for _ in range(runs):
        done = False
        while not done:
            left = x["groups"]
            for st in range(x["stages"]):
                total += x["ready"] if st == 0 else 3 - x["bound"]
                order = np.sort(rng.choice(4, rng.binomial(x["j"], p), p=q))[:left]
                for i in range(0, len(order), x["once"]):
                    total, left = total + 3 - x["early"], left - len(order[i:i + x["once"]])
                    done = any([rng.random() < f[c] for c in order[i:i + x["once"]]])
                    if done:
                        break
                if done or not left:
                    break
    return total / runs


def coins(r, voted, j, once=1, samples=True, eager=False):
    """A set that signs once on finished coins, counted as in sized_lasting_prices.py. On samples the key block falls, the leaf has three more values and the first vote runs beside List."""
    s, q, (listed, handed) = r.signers, finished.quartets(r), smp.proof(sum(counts(r)[:3]) + 3, 4)
    each, call = parts(r, r.k, False, listed + ZED + SALT + handed if samples else block()[0])
    used, _, calls, turns, _ = walk_(r, j, 40, 999, once)
    b = j * next(b for b in range(1, 10 ** 5) if stats.binom.sf(0, b, 1 / used) >= 0.99)
    head = costs.add(costs.listed(s, 48 * b + 112 - 48 * samples), costs.listed(s, 32), (0, 0) if samples else (KEY_PROOF + 22, (r.t - 1) * KEY_PROOF + 22 * s))
    part = finished.times(finished.pool_of(r, 4096)[0], q / 4096)
    more = costs.add(each, (110 * q + 96, 22 * q + 64 * s), (32 * s * voted, 32 * (finished.quorum(r.n, r.t) - 1) * voted), part)
    cost = [a + used * j * e + calls * c for a, e, c in zip(head, more, (call[0] + samples * (r.t - 2) * handed, call[1] + s * (88 * q + 32)))]
    cost[0] += eager * (used * j * r.k - calls) * (listed + ZED + SALT + (r.t - 1) * handed)
    return dict(cost=cost, rounds=2 + (3 + voted) * used - voted * samples + (2 - eager) * turns, pool=used * j * part[0], listed=b * r.k)


def six_rounds(r, j, masks, forms):
    """One stage of j blocks with a group, a Check and a proof for each coin. A party receives the handed samples of each group, and checks and proofs for a call only."""
    fixed, program, each, call, slots, _, _ = bytes_(r, j, j * r.k, "one", 1, six=(masks, forms))
    _, _, calls, _, miss = walk_(r, j, 1, j, 1)
    (listed, handed), five, check = smp.proof(sum(counts(r)[:3]), 4), smp.check(r.signers, 5)[0], smp.check(r.signers, 6)[0]
    proof = listed + ZED + SALT + (r.t - 1) * handed
    sent = fixed[0] + j * (program + each[0] + r.k * (proof + check)) + calls * (call[0] - proof - five)
    return sent / (1 - miss) / 1e3, (fixed[1] + j * (program + each[1]) + calls * (call[1] - five + check)) / (1 - miss) / 1e3, slots, miss


def triangular(n, c, rng):
    """In the order by rounds, with the third wire of a fold after the two others, does each opening read only sources, masks of earlier ones and its own mask with the factor -1?"""
    known, forms = {}, {}
    while ("u",) not in known:
        forms = short.coin(n, c, [rng.randrange(1, late.P) ** 2 % late.P for _ in short.plan(n, c)[2]], known)
        known.update({m: rng.randrange(late.P) for m in forms})
    reads = {m: {y for x in f if x is not None for y in (x[1:] if x[0] == "x" else [x]) if y[0] != "s" and (y != m or x[0] == "x")} for m, f in forms.items()}
    at = {m: (r, 0) for r, v in short.plan(n, c)[3].items() for m in v} | {("u",): (9, 0)}
    at.update({m: (max(at[y][0] for y in at if y[:2] == m[:2]), 1) for m in forms if m[-1] in ("W", "X")})
    return all(at[y] < at[m] for m in forms for y in reads[m]) and all(f[m] == late.P - 1 for m, f in forms.items())


def on_samples(r, more=3):
    """Table 2 of proofs/glaze-sized-samples.md for a leaf with more values."""
    test = rows_.rel.test(rows_.ROWS_G, rows_.S_G, rows_.G_G, rows_.BIG, rows_.DMAX, rows_.REACH, rows_.RX, 0.7 * math.sqrt(late.P), 391)
    fail = log2(2.0 ** (rows_.base.honest_failure(r)[1] + 200) + 2.0 ** (rows_.coins + 200)) - 200 + log2(r.units)
    score = (r.derived[0] * rows_.HI[-1] * (rows_.NA + 2 ** 15) + r.m1 * rows_.HI[-1] ** 2 + r.slack) / late.P
    calls, values = r.units / r.k, sum(counts(r)[:3]) + more
    iota = calls * (rows_.draws(r.t - 1, values) + rows_.draws(1, 20 * (r.t - 1)))
    trials = max(2 ** 11, calls) * 2 * rows_.BIG / test["kept"] * (2.0 ** test["clip"] / (rows_.BIG - test["kept"]) + 2.0 ** -87.3)
    slack, mark = rows_.ranges(r)["slack"], -64.7 + log2(20 * (values + 20) * r.signers * (r.t - 1))
    return rows_.fits(r) and all(rows_.hit(v, slack) for v in (slack[1], -slack[1], 0, 7)) and mark < -42.5 and fail <= -89.9 and score < 0.13 and iota < 2.0 ** -35 and trials < 2.0 ** -38, values, fail, log2(iota), log2(trials)


about = lambda x: "none" if x is None else "%d x %d x %d, %d groups, %s%s%s%s" % (x["stages"], x["j"], x["k"], x["groups"], x["test"], ", early" * x["early"], ", two calls" * (x["once"] > 1), ", bound" * x["bound"])

if __name__ == "__main__":
    printed = [show(best(firsts(by[68], again, js=range(1, 17), aheads=(1, 2), lever=(1, True)), 16)) for again in (True, False)]
    ours = show(best([x for j in range(1, 9) for st in range(1, 9) for g in (1, 2) for t in (False, True) if (x := one(by[68], j, st, g, "tossed", 0, 1, 0, False, False, t))], 16))
    ok = printed == ["75; 136 (15.7)", "84; 145 (15.1)"] and ours == printed[0]
    print("controls: the stored search gives %s and %s (printed 75; 136 and 84; 145), and this count with no new lever %s: %s" % (*printed, ours, "hold" if ok else "MISSED"))
    print("1. chain, comb | sources, masks at Multiply, later masks, rounds | the same with crosses and the tree: masks, rounds | in the clear: true coins, with no gap and on listed crosses; false openings that leave their error")
    rng = random.Random(1)
    seen, most = [0, 0], 0
    for n, c in itertools.product(range(4, 24), (64, 128)):
        runs = [short.played(n, c, (k, j), rng) for k in range(n + 1) for j in range(k % 16, c, 16)] + [short.played(n, c, (2, j), rng) for j in range(c)]
        _, _, src, masks = short.plan(n, c)
        lies = [short.played(n, c, (3, 5), rng, x) for x in src + [m for v in masks.values() for m in v] + [("u",)]]
        a, b, d, _, rounds = short.shape(n, c)
        good = all(x[0] and x[1:4] == (rounds, a + b + d, 0) and x[5] for x in runs) and all(x[3] == x[4] != 0 for x in lies)
        big, two, _, _ = short.plan(n, c)
        good = good and triangular(n, c, rng)
        ok, seen, most = ok and good, [seen[0] + len(runs), seen[1] + len(lies)], max(most, sum(y[0] != "s" for u in [[u[x] for x in sorted(u)] for u in big] + [list(p) for p in two] for _, y in short.pivots(u)))
        print("%d, %d | %d, %d, %d, %d | %d, %d | %d; %d: %s" % (n, c, a, b, d, rounds, *levers.coin(n, c, True, True)[1::2], len(runs), len(lies), good), flush=True)
    print("in all %d true coins and %d false openings, in the stated order each opening reads masks of earlier ones only; at most %d pivots of two masks in a lane, so a zero pivot on six lanes at 2^%.1f" % (*seen, most, log2(6 * most / late.P)))
    more = 2 * 65536 * (46 * 2 ** -104.04 + 45 * 2 ** -104.62)
    worst = max(2.0 ** float(y[1]) for x in levers.CLASSES for y in levers.fitter.rows.figures("", x) if "iota" in y[0])
    slip = max(3 * x["slots"] * max(levers.fitter.slip(x, s) for s in range(5, 33)) for x in levers.CLASSES)
    wider = [levers.fitter.failed(dict(x, m=3 * up(x["m"], 3)), *levers.bounds(x)) for x in levers.CLASSES if x["hashed"]]
    over = [bool(levers.fitter.failed(dict(x, m=3 * up(x["m"], 3) + 3), *levers.bounds(x))) for x in levers.CLASSES if x["hashed"]]
    ok = ok and worst + more < 2.0 ** -78 and not any(wider) and over[0] and over[1]
    print("2. at three products for a sample: log2 iota %.2f; a false carry in a session, at most %.4f; classes with a dash on 72, 87 and 99 rows fail: %s (control, three rows more: %s); six lanes with one free error: 2^%.1f; values on samples at 64 groups: %d, a false mark among 25 and 32: 2^%.1f, 2^%.1f"
          % (log2(worst + more), slip, wider, over, log2(late.P) + 6 * log2(2 / (late.P - 1)), 2 * 99 + 642, *[-64.7 + log2(20 * 840 * s * (s - 1)) for s in (25, 32)]))
    r = by[68]
    print("3. Row 68, one lever after another: path if the first call signs | least bytes | within 12; 11; 10; 9; 8 rounds")
    for name, o in (("six levers", dict(tests=("tossed",), earlies=(0,), stock=False, wires=False)), ("hashed projections", dict(tests=("dash",), earlies=(0,), stock=False, wires=False)),
                    ("nonces in stock", dict(tests=("dash",), earlies=(0,), wires=False)), ("wires", dict(tests=("dash",), earlies=(0,))), ("the test in one round", dict(tests=("one",), earlies=(0,))),
                    ("early differences, two rounds of test", dict(tests=("dash",), earlies=(1,))), ("both", dict(tests=("one",), earlies=(1,)))):
        z = search(r, most=8, **o)
        print("%s: %d | %s | %s" % (name, z[0]["path"], show(best(z)), "; ".join(show(best(z, m)) for m in (12, 11, 10, 9, 8))), flush=True)
    print("all controls hold" if ok else "A CONTROL FAILS")
    sys.exit(0 if ok else 1)
