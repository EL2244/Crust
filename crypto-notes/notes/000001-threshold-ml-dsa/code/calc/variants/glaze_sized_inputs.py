"""Glaze for 2^44 attempts, as messages between hosts, processes and a coordinator (proofs/glaze-sized.md, Table 1).

Run: python3 glaze_sized_inputs.py   (about four minutes on two cores)
Part 1 plays one move for each row beside two cheaters at 3 of 5: it must fail under all rules and work with the rules of its row dropped. Part 2 lets a lying coordinator walk at random.
Part 3 signs for stock verifiers on rows of section 3, with centred steering. Key generation, the coins of the engine, its tags and the proofs of scores are ideal.
In parts 1 and 2 the key is one coefficient on a polynomial of degree T - 1, nonces and responses are linear forms, scores, images and picks are hashes, and no signature is formed.
The callers approve each request that the coordinator makes, but in the play on this approval.
"""
import sys
from math import exp
from multiprocessing import Pool

from _glaze_sized import ROWS as SIZED
from _sized_plays import *
from _sized_real import UNIT, Real

REAL = [dict(number=r.no, fmt=int(r.fmt.name), rho=[w / 1000 for w in r.rho], T=r.t, N=r.n, form=form, dev=(r.dev1, r.dev2, r.dev0), B=r.big_b, m1=r.m1, D0=r.d0 / 1e4, level=r.level / 1000,
             K=r.k, side=r.side, goal=goal) for number, form, goal in ((44, "plain", 6), (41, "plain", 14), (41, "tossed", 10), (43, "tossed", 8), (42, "plain", 6), (54, "plain", 8), (64, "tossed", 12))
        for r in SIZED if r.no == number]


def honest(rows, r, S, N=5, paid=True):
    """Six messages on two processes of each party in turn, with restarts, two blocks at a time, and a new word after each start that (A0) refuses."""
    def run(n):
        c = Lead(n, 0, N)
        g, done, ended = c.birth(describe(rows, [paid] * len(rows))), 0, 0
        two = [c.ps, [Process(h) for h in c.hosts]]
        [h.load(p, (g, i)) for i, (h, p) in enumerate(zip(c.hosts, two[1]))]
        for t in range(60):
            c.ps, msg = two[done % 2], bytes([done])
            if t % 7 == 6:
                [c.restart(g, i) for i in S]
            c.words(g, S, msg)
            x = c.pool(g, S, r, 2)
            ended += not x
            done += bool(x and c.sign(x, [0, 1], msg))
            if done == 6:
                return not n.seen.broken() and {x[2] for x in n.refused} == ({"the test at the start"} if paid else set())
    return run


def walk(seed, drop=(), steps=70):
    """Random moves on two keys: starts, words, copies, drops, pools that stop anywhere, false secrets, a false B at Toss, replays, and calls."""
    n = World(seed, drop)
    four = seed % 3 == 0
    c = Lead(n, 3 if four else 2, 6 if four else 5)
    lists = ([11, 13], [12]) if four else ([1, 7, 4], [2, 9, 8])
    keys, pick, ready, said, held = [(c.birth(describe(x)), x) for x in lists], lambda xs: xs[n.rng.integers(len(xs))], [], [], []
    procs = [[p] for p in c.ps]
    for _ in range(steps):
        c.ps = [pick(x[-2:]) for x in procs]
        (g, rows), i, move = pick(keys), pick(sorted(n.seen.honest)), n.rng.integers(12)
        r = pick(rows)
        S = sorted(n.rng.permutation(len(c.ps))[:ROWS[r]["size"]].tolist())
        if move == 0:
            c.ps[i] = Process(c.hosts[i])
            [c.hosts[i].load(c.ps[i], (k, i)) for k, _ in keys]
            procs[i].append(c.ps[i])
        elif move == 1:
            said += [(c.ps[j], w) for j, w in zip(S, c.words(g, S, M))]
        elif move == 2 and said:
            p, w = pick(said)
            p.approve(**w), [p.approve(**dict(w, via="net", serial=p.last.get(w["name"], 0) + 1)) for _ in range(3)], p.load(via="net", name=w["name"], entry=HOME)
        elif move == 3 and (g, i) in c.ps[i].keys:
            c.ps[i] = pick([c.ps[i].fork, lambda: c.hosts[i].copy(c.ps[i], (g, i)), lambda: (c.ps[i].drop((g, i)), c.hosts[i].load(c.ps[i], (g, i)), c.ps[i])[2]])()
            [c.hosts[i].load(c.ps[i], (k, i)) for k, _ in keys if (k, i) not in c.ps[i].keys]
            procs[i] += [] if c.ps[i] in procs[i] else [c.ps[i]]
        elif move < 7:
            x = c.pool(g, S, r, int(n.rng.integers(1, 4)), pick(["before early", "before toss", "early", "toss", "link", "check", "check", "check"]), pick([None, None, None, spoil, put("toss", B=0)()]))
            (ready if x and x["next"] == 5 else held).extend([x] if x else [])
        elif move == 10 and (g, i) in c.ps[i].keys:
            c.ps[i].drop((g, i), pick(sorted(c.ps[i].keys[g, i]["entries"])))
        elif move == 11:
            ready += [x for x in [c.on(x) for x in held] if x and x["next"] == 5]
            held.clear()
        elif ready:
            x = pick(ready)
            c.words(x["g"], x["S"], M) if move == 7 else None
            ys = [y for y in [c.bind(x, b, M) for b in range(3)] if y]
            [c.call(x, y, k) for y in ys for _, k in y["in"] + [(0, 0)]]
    return n.seen.broken(), len(n.seen.whole), sum(n.seen.freed.values())


def light(_):
    out = []
    check = lambda text, ok: out.append(("ok   " if ok else "FAIL ") + text)
    runs = [honest([1, 7], 1, S), honest([1, 7], 7, [0, 1, 3, 4]), honest([2, 9], 2, TWO), honest([2, 9], 9, [1, 2, 3, 4]), honest([1, 4], 4, S), honest([1], 1, S, paid=False), honest([12], 12, [0, 2, 4, 5], 6)]
    controls(check, TABLE, IDLE, runs, World)
    out.append("plays: %d in %d rows, for %d single rules, %d pairs and %d set of four" % (sum(len(x[2]) for x in TABLE), len(TABLE), len({x[0] for x in TABLE if "," not in x[0]}),
                                                                                     sum(x[0].count(",") == 1 for x in TABLE), sum(x[0].count(",") == 3 for x in TABLE)))
    kept = [bool(p(World(i, set(rules.split(", ")) - {k}))) for rules, _, plays in TABLE if ", " in rules for k in rules.split(", ") for i, p in enumerate(plays)]
    check("the plays of rows with several rules, while one of them is kept: %d of %d" % (sum(kept), len(kept)), not any(kept))
    three = ["one proof", "one answer", "the wipe of the seed"]
    ns = [World(0, set(three) - {k}) for k in [None] + three] + [World(0)]
    seen = [relabel(n) for n in ns]
    check("with the other nonces wiped, and no other rule of the set of four, one attempt is answered under two views: %s; no further form in the key or the nonces shows: %s; with one more rule kept, or all: %s"
          % (seen[0], not shows(ns[0], "key"), seen[1:]), seen[0] and not shows(ns[0], "key") and not any(seen[1:]))
    ns = [World(i, ["the own task"]) for i in range(len(APART))]
    check("without the own task the pools on two rows, two sets and two B are whole: %s; none gets ready" % [p(n) for p, n in zip(APART, ns)], not any(n.seen.ready for n in ns))
    ns = [World(r, ["one answer"]) for r in (1, 2)]
    [signs([r], ALL, twice="answer")(n) for r, n in zip((1, 2), ns)]
    check("without one answer a second Answer gives the same replies, on %d blocks in the plain form and %d in the tossed one" % tuple(len(n.again) for n in ns), all(n.again and all(n.again) for n in ns))
    check("control: the play on the erasure at a drop works once 'nothing returns' is dropped too, and fails if only that rule is dropped",
          burn([1], each=erase)(World(0, ["a drop erases", "nothing returns"])) and not burn([1], each=erase)(World(0, ["nothing returns"])))
    ns = [World(i) for i in range(len(SMALLER))]
    [p(n) for p, n in zip(SMALLER, ns)]
    freed, whole = sum(sum(n.seen.freed.values()) for n in ns), sum(len(n.seen.whole) for n in ns)
    check("control: under all rules the plays on K_b give %d releases on %d blocks" % (freed, whole), 0 < freed <= whole)
    ns = [World(r, ["the own score"]) for r in (1, 2)]
    for r, n in zip((1, 2), ns):
        n.listed = True
        signs([r], "window", lie=2)(n)
    check("without the own score a build that proves the listed score refuses at step 1 of the proof: %d releases" % sum(sum(n.seen.freed.values()) for n in ns),
          all({x[2] for x in n.refused} == {"a miss"} and not n.seen.broken() for n in ns))
    n = World(1)
    burn([1])(n)
    check("control: under all rules the pools that open spend the whole allowance, %d of 4" % max(n.seen.spent.values()), max(n.seen.spent.values()) == 4)
    check("control: the row of the base beside one of this file is refused if only the rule on one variant is dropped", not burn([1, 3])(World(0, ["one variant"])))
    for once, drop in ((True, ()), (False, ()), (False, ["the charge"])):
        n = World(2, drop)
        n.seen.by_word = once
        c, g = start(n, [1])
        c.two = [c.ps[2], Process(c.hosts[2])]
        c.hosts[2].load(c.two[1], (g, 2))
        for t in range(12):
            turn(c, g, t)
            if t % 2 == 0:
                c.two[1].approve(**c.hosts[2].word(c.two[0], (g, 2), S, M))
            [c.pool(g, S, 1, 1, "toss") for _ in range(3)]
        check("one word that two processes take, %d attempts: " % n.seen.spent[g, 2] + ("under all rules the bound fails if it counts once" if once else "control, with no charge the bound fails if each taking counts" if drop else "under all rules the bound holds if each taking counts"),
              shows(n, "allowance") == (once or bool(drop)))
    seen = [walk(s) for s in range(150)]
    check("150 walks under all rules: %d whole pools, %d releases, no claim fails" % (sum(x[1] for x in seen), sum(x[2] for x in seen)), not any(x[0] for x in seen))
    for rule in ("the test of the allowance", "the charge", "B from the task", "nothing returns", "the charge at the early secret", "no rise at Reveal", "the number of a word", "a local word",
                 "later loads leave it", "one integer for all entries", "the last entry erases", "nothing from a parent", "an integer for each key", "a word raises one integer", "the window", "one proof, the wipe of the seed"):
        found = sum(bool(walk(s, rule.split(", "))[0]) for s in range(100))
        check("walks without '%s' find a failure in %d of 100" % (rule, found), found > 0)
    found = sum(bool(walk(s, ["one proof"])[0]) for s in range(100))
    check("walks without 'one proof' alone find a failure in %d of 100" % found, found == 0)
    return out


def stock(at):
    """One key, pools on one listed set and then on another after a restart of all parties, and batches of blocks side by side."""
    r = REAL[at]
    number, K, sets = 1000 + at, r["K"], [tuple(range(r["T"])), tuple(range(r["N"] - r["T"], r["N"]))][:1 + (r["N"] > r["T"])]
    mean = exp(r["level"]) / (1 - exp(-3.5))
    blocks = r["side"] * (2 + int(3 * mean / K / r["side"]))
    ROWS[number] = dict(row(r["T"], r["N"], r["T"], r["form"], a=(blocks * K, int(mean) + 1, 2 * blocks * K)), **{**r, "level": round(r["level"] * UNIT), "width": round(3.5 * UNIT)})
    n = World(at)
    n.ar = Real(n, ROWS[number], sets)
    c = Lead(n, 0, r["N"])
    g, count, x, done = c.birth(describe([number])), dict(calls=0, attempts=0, rounds=0, pools=0, ended=0), None, 0
    while done < r["goal"]:
        S, msg = list(sets[-1] if 2 * done >= r["goal"] else sets[0]), b"message %d" % done
        if x and x["S"] != S:
            x = [c.restart(g, i) for i in range(r["N"])] and None
        c.words(g, S, msg)
        while True:
            if not x or x["used"] == blocks:
                x = c.pool(g, S, number, blocks)
                if not x:
                    count["ended"] += 1
                    c.words(g, S, msg)
                    continue
                x["used"], count["pools"] = 0, count["pools"] + 1
            batch, x["used"] = range(x["used"], x["used"] + r["side"]), x["used"] + r["side"]
            count["attempts"], count["rounds"] = count["attempts"] + K * r["side"], count["rounds"] + 2
            if c.sign(x, batch, msg, count):
                break
        done += 1
    passed = sum(r["level"] * UNIT <= v < (r["level"] + 3.5) * UNIT for v in n.totals)
    mu, cells = flow(64, "mu", at), np.random.default_rng(at).integers(0, 2048, n.ar.size)
    same = n.ar.rule.steer(mu, cells)[:2] == n.ar.rule.reference(mu, cells)[:2]
    ok = all(n.ar.taken) and len(n.ar.taken) == done and not n.seen.broken() and same and abs(passed - len(n.totals) / mean) < 3.5 * (len(n.totals) / mean) ** 0.5 + 1
    return [("ok   " if ok else "FAIL ") + "row %d, ML-DSA-%d, %d of %d, %s, %d sets: the stock verifier took %d of %d; deals %d, pools %d, refused at (A0) %d; attempts %d, in the window %d (model %.1f), calls %d; the pick is that of the reference program: %s"
            % (r["number"], r["fmt"], r["T"], r["N"], r["form"], len(sets), sum(n.ar.taken), done, n.ar.deals, count["pools"], count["ended"], count["attempts"], passed, len(n.totals) / mean, count["calls"], same)]


if __name__ == "__main__":
    with Pool(2) as workers:
        jobs = [workers.apply_async(stock, (0,)), workers.apply_async(light, (0,))] + [workers.apply_async(stock, (at,)) for at in range(1, len(REAL))]
        lines = jobs[1].get() + jobs[0].get() + sum((x.get() for x in jobs[2:]), [])
    print("\n".join(lines))
    bad = any(x.startswith("FAIL") for x in lines)
    print("A CHECK FAILS" if bad else "all checks pass")
    sys.exit(int(bad))
