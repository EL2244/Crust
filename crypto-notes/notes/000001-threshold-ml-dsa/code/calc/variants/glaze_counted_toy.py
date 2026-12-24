"""Glaze, joined and counted, as messages between a dealer, hosts and a coordinator (proofs/glaze-counted.md, Tables A to C).

Run: python3 glaze_counted_toy.py   (about three minutes)
Part 1 signs for a stock ML-DSA-65 verifier at 4 of 7. Part 2 plays the moves of Table 4, at 3 of 6 and 4 of 7 with T - 1 cheaters: a move must fail under all rules, work with the
rules of its line dropped, and fail if any one of them is kept. A rule is dropped at all steps that test it. Part 3 lets a lying coordinator walk at random.
Real: challenges, their test and the charge, and in part 1 and the lines at full size also keys, nonces, plain steering, responses modulo p' and the verifier.
Ideal: links, the seal, signatures, the coins of the engine, proofs of scores and of key blocks. Elsewhere in parts 2 and 3 a response is a linear form in one coefficient, the key check
is a coin that fails once in 32, and the key shows if the view holds more than whole releases (glaze_counted_fractions.py reads the key from such values at full size).
A head has one byte. Nothing is wiped, so a dropped state also stands for the wipes of section 7 of specs/glaze-joined.md. The dealer waits for all hosts and keeps its bodies.
Steps run one at a time, and a sum that was read at Prove stands for a race on the ledger. Rows are those of _counted_world.py, and keys are dealt.
"""
from _counted_calls import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def stock(row):
    """Two pools of one set, two messages at a time on two lanes, a third pool that is refused, a restart and another set."""
    net = World(row)
    g, S, out = Group(net, [row], real=True, cheaters=False), [0, 2, 3, 6], []
    for _ in range(2):
        L = Lead(g, S, 8)
        L.pool()
        for b in range(0, 8, 2):
            for x in [x for x in (b, b + 1) if L.proved(x, b"m%d" % x)]:
                z = L.answer(x) and L.blocks[x]
                out.append(bool(z) and net.ar.combine(g.pub, z["picks"][z["k"]], z["z"].values(), z["msg"]))
    third = Lead(g, S, 8).pool()
    g.restart(0)
    more = spend(g, [0, 1, 4, 5], B=4)
    check("%s form: %d calls in two pools, %d signatures accepted; a third pool is refused; after a restart another set signs %d; the largest sum is %.2f of the bound"
          % (g.r["form"], len(out), sum(out), more, max(v.max() for v in g.seen.sums.values()) / g.r["U"]), sum(out) >= 8 and not third and more and not g.seen.broken())


def plain(net, row, t, sets):
    g = Group(net, [row], [11, 21, 41, 49] if sets else [])
    S = [0, 4, 5] if sets else g.set(t)
    return spend(g, S) and g.restart(0) and spend(g, S) and not spend(g, S) and not g.seen.broken()


def walk(net, steps=500):
    """Requests in any order, to any part of a set, with missing values filled in, drops, failed writes and restarts."""
    r = net.rng
    T, pick = 3 + int(r.integers(2)), lambda xs: xs[int(r.integers(len(xs)))]
    g, leads = Group(net, [pick([EARLY[T], LATE[T], WIDE[T]])]), []
    for _ in range(steps):
        u, net.fail = r.random(), r.random() < .05
        if u < .015 or not leads:
            L = Lead(g, g.set(1 + int(r.integers(3)), int(r.integers(2))))
            if L.start() and L.list():
                L.secrets, L.up, L.lists = {}, False, lambda x, L=L: [*L.entries.values()]
                leads.append(L)
        elif u < .02:
            g.restart(pick(g.good[:2]))
        elif not (L := pick(leads[-2:])).up:
            left = [j for j in range(T) if j not in L.secrets]
            if left:
                L.secrets = dict(sorted((L.secrets | (L.each("toss", [pick(left)], run=L.runs.get, entries=[*L.entries.values()]) or {pick(left): ZERO})).items()))
            else:
                L.up = bool(L.link() and L.take()) or leads.remove(L)
        elif not (live := [b for b in range(L.B) if "dead" not in L.blocks.get(b, {})][:2 + (u < .3)]):
            leads.remove(L)
        elif (b := pick(live)) not in L.blocks:
            L.commit(b) or leads.remove(L)
        else:
            x, j, was = L.blocks[b], pick(range(T)), len(net.refused)
            word = x.setdefault("word", pick([b"m"] * 9 + [b"none"]))
            if u < .025:
                L.each("drop", [j], head=L.head, b=b)
            elif j not in x["seeds"]:
                L.reveal(b, word if u < .99 else b"n", [j], approve=word != b"none")
            elif j not in x["o"] and (len(x["seeds"]) == T or u < .04):
                L.steer(b), L.score(b, [j])
            elif j in x["o"] and j not in x["said"] and (len(x["o"]) == T or u < .04):
                k = L.find(b) if len(x["o"]) == T else None
                L.prove(b, k or 0, [j], [x["o"].get(y, [0] * 2)[k or 0] for y in range(T)], pads=x["pads"])
            elif j in x["said"] and j not in x["z"] and (len(x["said"]) == T or u < .04):
                L.answer(b, [j])
            if len(x["z"]) == T or len(net.refused) > was and r.random() < .5:
                x["dead"] = True
    return g.seen.broken(), g.seen.signed, len(g.seen.ready), g.seen.most


print("1. Honest runs at 4 of 7, for the stock verifier")
stock(7), stock(8)

print("2. One play for each rule")
both = lambda f, *a: [lambda n, T=T: f(n, T, *a) for T in (3, 4)]
honest = [lambda n, a=a: plain(n, *a) for a in ((9, 1, 0), (9, 2, 0), (9, 3, 0), (10, 1, 0), (10, 2, 0), (10, 3, 0), (9, 1, 1), (10, 1, 1))]
table, idle, whole = table_a(both) + table_b(both) + table_c(both), idle_a(both) + idle_b(both) + idle_c(both), []


def watched(play):
    """Notes, for each run under all rules, the claims of the observer that failed and whether a host that had given the key up took a false entry."""
    def run(n):
        out = play(n)
        if not n.drop:
            whole.append((n.seen.broken(), getattr(n, "born", False)))
        return out
    return run


controls(check, *([(x, y, [watched(p) for p in z]) for x, y, z in rows] for rows in (table, idle)), honest, World)
check("under all rules no claim of the observer fails in any of these %d plays" % len(whole), not any(x for x, _ in whole))
for rules, _, plays in (x for x in table if ", " in x[0]):
    kept = [sum(bool(p(World(i, set(rules.split(", ")) - {r}))) for i, p in enumerate(plays)) for r in rules.split(", ")]
    check("with one rule of the line kept (%s): %s of %d" % (rules, ", ".join(map(str, kept)), len(plays)), not any(kept))
every = lambda *a: all(p(World(i)) for i, p in enumerate(both(*a)))
check("outside the model, marks that are restored from a copy give a second pool under all rules, in both plays", every(reborn, "restore"))
check("under all rules a false entry is born at a host that lost its disk, or dropped the key and passed the second time: %d plays" % sum(x for _, x in whole), any(x for _, x in whole))
check("under all rules a set is used up with no signature by an early session that ends after step 3, by a restart, and by a cheater block by block, in both plays",
      all(every(spent, x) for x in ("session", "restart", "blocks")))

print("3. Random walks")
runs = [walk(World(1000 + i, ["one pool a set"][:i % 2] + ["charge last"][:i % 3 == 0])) for i in range(150)]  # builds that keep earlier pools of a set, or charge first
check("150 walks of 500 requests, with %d ready pools and %d releases: no claim fails, and at most %d block of a lane waits" % (sum(x[2] for x in runs), sum(x[1] for x in runs), max(x[3] for x in runs)),
      not any(x[0] for x in runs) and sum(x[1] for x in runs) > 300)
found = {d: [c for i in range(30) for c in walk(World(1000 + i, d.split(", ")))[0]] for d in ("lane drop", "all states", "count, spent pool", "durable", "early mark", "ledger", "approval")}
check("30 walks find a failure without " + "; ".join("%s (%s)" % (d, ", ".join(sorted(set(v)))) for d, v in found.items()), all(found.values()))
print("all checks and controls hold" if not bad else "FAILED")
