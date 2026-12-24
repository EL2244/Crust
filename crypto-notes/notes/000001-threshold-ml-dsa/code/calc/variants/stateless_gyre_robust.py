"""The honest coordinator of the stateless signer on the Gyre circuit, beside cheaters (proofs/stateless.md, Table C and section 7).

Run:  python3 stateless_gyre_robust.py   (about four minutes)

The code of stateless_gyre_inputs.py at its small size: the parties and the coordinator run Tables A to C on messages, on two coefficients and with K of degree 2. Keys are dealt, identity signatures are ideal,
SHAKE256 stands for all hashes, PRFs and MACs, and the verifier runs the steps of Verify on two coefficients. Time passes in ticks. Slow runs deliver each request with chance 1/2 in a tick, and restart its receiver with chance 1/10.
"""
import random
import sys

from _stateless_gyre_ends import *

SETS = dict(four=dict(C=(1,)), six=dict(N=6, d=2, blocks=PAIRS, C=(1,)), seven=dict(N=7, f=2, C=(1, 5)))
count = [0, 0]


def beside(n, size, steps, checks, slow=False):
    """Kinds of cheaters, at one step (silent ones from this step on) or (None) at all. The signature stays, and no honest party is named."""
    sig = sign(n.born(**SETS[size]), me=2)[0]
    evils = [cheat(how, k) for how in ("silent", "false") for k in steps] + [cheat(how, k) for how in ("sum", "proof", "second", "tags", "junk", "bad", "bare", "long", "split", "lacks", "complain") for k in checks]
    evils += [mute(k - 1, k, wait) for k in (1, *checks) if k for wait in (None, 0, 3)] + [swap(k) for k in checks if k] + [swing]
    evils += [lambda s, j, req, ask, k=k: step_of(req) <= k and cheat("split", k)(s, j, req, ask) for k in checks if k]
    evils += [(k, first) for k in checks if k and size == "four" for first in (True, False)]
    for evil in evils:
        [x.restart() for x in n.P.values()]
        n.evil, n.hold, lead = evil, None, Lead(n, me=2, forget=0.1 * slow)
        if isinstance(evil, tuple):
            order(n, *evil)
        n.late = {j: lambda *a: n.rng.random() < 0.5 for j in n.all if j != 2} if slow else {}
        if lead.run(M, ticks=3000).get(M, [None])[0] != sig or lead.named & set(n.good):
            return False
        count[:] = count[0] + 1, count[1] + bool(lead.moved)
    return n.signed(M, sig)


def mixed(rnd, bold):
    """Cheaters that pick a move for each request once. bold is the weight of moves that can name them."""
    picks, delta = {}, {}
    def evil(s, j, req, ask):
        n, kind, k = s.n, req["do"][0], step_of(req)
        q = next(q for q in s.open if q["j"] == j and q["A"]["a"] == req["a"] and q["do"]()[0] == kind and len(q["T"]) == k and (kind not in ("prove", "ends") or q["do"]()[1] is req["do"][1]) and (kind != "points" or len(q["do"]()[1]) == len(req["do"][1])) and (kind != "prove" or q["do"]()[2] == req["do"][2]))
        sign_ = kind == "prove" and bool(req["do"][2])
        key = (id(q), sign_)
        if key not in picks:
            opts = dict(points=["true"] * 4 + ["false"] * 3 + ["silent"], prove=["true", "split", "split", "split", "none", "silent"] + ["bad"] * bold if not sign_ else ["true", "silent", "silent", "junk"] + ["other"] * bold,
                        ends=["true", "none", "none", "split", "silent", "complain"] + ["false"] * bold, open=["true", "none", "split", "silent"] + ["false"] * bold, end=["true", "silent"] + ["false"] * bold)[kind]
            picks[key] = (q, rnd.choice(opts), s.t + rnd.choice([0, 0, 0, 1, 2, 4, 6, 10]), {i for i in n.all if rnd.random() < 0.6})
        _, how, when, some = picks[key]
        if how == "silent" or s.t < when:
            return False
        o = ask()
        if not o or "lacks" in o or "complain" in o or "rejected" in o:
            return o
        cut = lambda tags: tags if how not in ("split", "none") else {i: t for i, t in tags.items() if i in n.C or how == "split" and i in some}
        if kind == "points":
            dl = delta.setdefault((j, req["a"], q["views"][k]), {})
            for i in req["do"][1].tolist():
                dl.setdefault(i, int(how == "false"))
            return retag(s, j, req, dict(o, points=(o["points"] + np.array([dl[i] for i in req["do"][1].tolist()], np.int64)) % Q))
        if kind == "prove":
            (x, c, st), W = inner(s, j, req), req["do"][1]
            g = x.lists(c, st, W)
            w, dl = zeros(len(g)), np.concatenate([[delta.get((j, req["a"], q["views"][r]), {}).get(i, 0) for i in range(len(p["o"]))] for r, p in zip(range(k - len(st["phase"]), k), st["phase"])]).astype(np.int64)
            for win, i in W:
                w[i] = lag(win, 0)[win.index(j)] * dl[i] % Q if j in win else 0
            pf = x.prove(c, st, W, g, dict(nu=(g * w[:, None] % Q).sum(0) % Q)) if w.any() else o["proof"]
            if w.any() and not bold and rnd.random() < 0.8:
                picks[key] = (q, "silent", 0, some)
                return False
            if how in ("bad", "other"):
                pf = (pf[0], (pf[1] + 1) % Q)
            return retag(s, j, req, dict(o, proof=pf, tags=cut(x.tags(c, "proof", st["V"], W, pf)), sig=b"x" * 32 if how == "junk" else n.sign(x.sk, x.item(c, j, st["V"], W, pf)) if sign_ else None))
        if how == "complain":
            hs = [h for h, *_ in req["do"][2] if h not in req["do"][4] and h in some]
            return retag(s, j, req, dict(cookie=o["cookie"], complain=hs)) if hs else False
        f = dict(ends="ends", open="vec", end="m")[kind]
        return retag(s, j, req, dict(o, **{f: (o[f] + (how == "false")) % Q}, **({"tags": cut(o["tags"])} if "tags" in o else {})))
    return evil


def at_random(size, world, seed):
    """Random moves under random delays. In each third run the coordinator restarts up to twice, unless it has signed first. In each second run a request restarts its receiver with chance 1/20. Gives the outcome and the number of restarts."""
    n, rnd, until, named = World(world).born(**SETS[size]), random.Random(seed), {}, set()
    sig = sign(n, me=2)[0]
    [x.restart() for x in n.P.values()]
    n.evil, n.hold = mixed(rnd, int(seed % 2)), lambda s, q, req: q["j"] != 2 and s.t < until.setdefault(id(q), (q, q["t"] + rnd.choice([0, 0, 0, 0, 1, 1, 2, 3, 5, 8, 12])))[1]
    for again, ticks in enumerate([rnd.randrange(5, 90), rnd.randrange(5, 90)] * (seed % 3 == 0) + [3000]):
        lead = Lead(n, me=2, forget=0.05 * (seed % 2))
        out, named = lead.run(M, ticks=ticks).get(M, [None])[0], named | lead.named
        if out:
            break
        n.P[2].restart()
    return out == sig and n.signed(M, sig) and not named & set(n.good), again


def rounds(size, world, walk, lie=True, prove=False):
    """The product rounds of attempt 0 and the names that the coordinator gave. It starts out of calm, so its own party 2 sends points once for each round on each view, and these answers are counted.
    lie: the cheaters send false points of products from round 2 on, and no proof unless prove is set. Table C leaves the windows of a round open. This coordinator takes the first 2f + 1 parties in order whose points are in, and party 1 cheats.
    walk: the cheaters prove in checks A and B and lie from round 8 on. The network lets the first 2f + 1 parties answer first in rounds 8 to 12, and picks another set in round 13, so that each draw goes back.
    Each set of 2f + 1 parties with the coordinator, other than the first one, then costs 5 + 4 + 3 + 2 + 1 rounds. The moves are examples and not the worst ones."""
    n, pick = World(world).born(**SETS[size]), {}
    todo = [X for X in combinations(n.all, 2 * n.f + 1) if 2 in X and set(X) & set(n.C)][1:] + [tuple(n.good)]
    todo = [X for X in todo for _ in range(5)]
    first = lambda V: pick.get(V) or pick.setdefault(V, todo.pop(0) if todo else n.all)
    evil = lambda s, j, req, ask: req["do"][0] != "prove" and (cheat("points")(s, j, req, ask) if step_of(req) > (4 if walk else 0) else ask()) or req["do"][0] == "prove" and (prove or walk and step_of(req) < 11) and ask()
    n.evil = evil if lie else None
    late = lambda s, q, k: q["j"] not in first(q["views"][10]) and q["A"]["views"][:11] == q["views"][:11] if k == 10 else k > 4 and q["j"] > 2 * n.f + 1 and s.t < q["t"] + 2
    n.hold = lambda s, q, req: walk and req["do"][0] == "points" and req["a"] == 0 and late(s, q, step_of(req))
    lead = Lead(n, me=2)
    lead.calm = False
    sig = lead.run(M, ticks=5000).get(M, [None])[0]
    return n.signed(M, sig) * sum(j == 2 and "points" in o and r["a"] == 0 for j, r, o in lead.old), lead.named


def left(drop):
    """False points in round 8 and no proof in check C. Gives True if the signature comes."""
    n = World(0, drop).born(**SETS["four"])
    n.evil = mute(5, 11)
    return n.signed(M, Lead(n, me=2).run(M, ticks=3000).get(M, [None])[0])


ALL, CHECKS, bad = (None, *range(15)), (None, 2, 4, 11), 0
for k, x in enumerate([("four", ALL, CHECKS), ("four", ALL, CHECKS, True), ("six", (None, 5), (11,)), ("seven", (None, 5, 12), (4,)), ("seven", (None,), (11,), True)]):
    was, ok = count[0], beside(World(k), *x)
    print("%s %s parties%s: the same signature and no honest name in %d runs" % ("ok  " if ok else "FAIL", x[0], ", slow" if len(x) > 3 else "", count[0] - was), flush=True)
    bad += not ok
for size, k in (("four", 90), ("seven", 9)):
    won, twice = map(sum, zip(*[(ok, again == 2) for i in range(k) for ok, again in [at_random(size, i % 2, i)]]))
    print("%s %s parties, random moves and delays: the same signature and no honest name in %d of %d runs, %d of them with two restarts of the coordinator" % ("ok  " if won == k else "FAIL", size, won, k, twice), flush=True)
    bad += won != k
cases = (("four", 0, False), ("four", 0, True), ("seven", 0, True))
work, base, told = ([rounds(*x, **kw) for x in cases] for kw in ({}, dict(lie=False), dict(prove=True)))
ok = all(k > len(LEVELS) and not named for k, named in work)
print("%s product rounds in one attempt, with nobody named: %d at four parties, and %d and %d at four and seven if the network orders the answers" % ("ok  " if ok else "FAIL", *[k for k, _ in work]))
bad += not ok
ok = all(k == len(LEVELS) and not named for k, named in base)
print("%s control: with true points these runs take %d, %d and %d product rounds" % ("ok  " if ok else "FAIL", *[k for k, _ in base]))
bad += not ok
ok = all(k and named and named <= set(SETS[x[0]]["C"]) for x, (k, named) in zip(cases, told))
print("%s control: cheaters that send all their proofs are named, and the runs take %d, %d and %d product rounds" % ("ok  " if ok else "FAIL", *[k for k, _ in told]))
bad += not ok
ok = left([]) and not left(["stay open"])
print("%s control: beside false points and no proof the signature comes, and none comes if requests on a left view are closed" % ("ok  " if ok else "FAIL"))
bad += not ok
print("runs of the first five lines: %d, with a move of a cheater in %d" % tuple(count))
sys.exit(bool(bad))
