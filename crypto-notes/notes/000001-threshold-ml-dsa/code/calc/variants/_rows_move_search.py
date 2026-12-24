"""Searches over orders of events for rows_move_toy.py: two exhaustive ones on small models among four, and random walks on the code of the toy."""
import _rows_move_plays as PL
from _rows_move_lead import *


def explore(start, steps, broken):
    seen, todo = {start}, [start]
    while todo:
        x = todo.pop()
        if broken(x):
            return True, len(seen)
        for y in steps(x):
            if y not in seen:
                seen.add(y); todo.append(y)
    return False, len(seen)


def gate(drop="", copies=0, views=(1, 2)):
    """One set-up among honest a, b, c and one cheater, with two lists under split views. A process is (place, step, list, opened): 0 joined, 1 task, 2 sent, 3 entries, 4 accepted, 5 admitted, and 10 more once it has ended.
    The hidden seed has the makers a and b, and a gives it to c. A half that a place made shows when one of its processes opens."""
    start = tuple((j, 0, 0, False) for j in "abc")

    def steps(x):
        for i, (j, s, v, o) in enumerate(x):
            put = lambda *y: x[:i] + ((j, *y),) + x[i + 1:]
            at = lambda k, t: any(p[0] == k and p[2] == v and t <= p[1] < 9 or (p[0] == k and p[2] == v and p[1] >= 10 + t) for p in x)
            if s == 0:
                yield from (put(1, w, o) for w in views)
            if s == 1:
                yield put(2, v, o)
            if s == 2 and (j != "c" or at("a", 2)):
                yield put(3, v, o)
            if s == 3:      # a place tests its own entries only
                yield put(5 if drop == "admit first" else 4, v, o)
            if s == 4 and sum(at(k, 4) for k in "abc") >= (1 if drop == "form su" else 3):
                yield put(5, v, o)
            if 1 <= s <= (5 if drop == "lock and erase run" else 3) and not o:
                yield put(s if drop == "stop and erase at disclosure" or s > 3 else 10 + s, v, True)
            if s < 9:
                yield put(10 + s, v, o)      # a restart, a complaint or a drop; what it has sent stays sent
            if s <= 3 and len(x) < 3 + copies and sum(p[0] == j for p in x) == 1:
                yield x + ((j, s, v, o),)

    def broken(x):
        open_ = {p[0] for p in x if p[3]}
        users = [p for p in x if p[1] % 10 == 5]
        return any({"a", "b"} <= open_ or {"a", "c"} <= open_ or any(not any(q[0] == k and q[2] == p[2] and q[1] % 10 >= 3 for q in x) for k in "abc") for p in users)
    return explore(start, steps, broken)


def custody(drop=""):
    """Three committees of four, where one place of each cheats and claims all. The first stores the generated key, the second can get two sharings and the third one. A state holds the last committee that has voted,
    the runs with the honest new places that listed hashes, and for each honest place its sharings, all that it ever held (which others may have heard it claim) and whether it has erased."""
    names = [(0, 0), (1, 0), (1, 1), (2, 0)]
    start = (0, (), tuple((frozenset({(0, 0)} if k == 0 else ()), frozenset(), False) for k in range(3) for j in range(3)))

    def steps(x):
        top, runs, ps = x
        have = lambda R, t=0: [l for l in range(3) if R in ps[3 * R[0] + l][t]]
        if top < 2:
            yield top + 1, runs, ps
        for R in names[1:]:      # a run needs two honest old holders beside the cheater, on a committee that has voted, and two honest new places
            if R not in dict(runs) and any(len(have(Q)) >= 2 and Q[0] < R[0] and Q[0] <= top for Q in names):
                yield from ((top, tuple(sorted(runs + ((R, new),))), ps) for new in ((0, 1), (0, 1, 2)))
        for i, (held, ever, gone) in enumerate(ps):
            k, j = divmod(i, 3)
            put = lambda p: (top, runs, ps[:i] + (p,) + ps[i + 1:])
            for R, new in runs if not gone else ():
                if R[0] == k and R not in held and (j in new or set(have(R)) & set(new)):      # by confirmations, or by cells of an honest holder and of the cheater
                    yield put((held | {R}, ever | {R}, gone))
            if not gone and (any(R[0] > k and (R[0] <= top or drop == "voted") and len(have(R, 1)) + 1 >= (2 if drop == "claims" else 3) for R, _ in runs) or (drop == "turn" and top > k)):
                yield put((frozenset(), ever, True))

    def broken(x):
        top, _, ps = x
        return not any(R[0] <= top and sum(R in p[0] for p in ps) >= 2 and not any(p[2] for p in ps[3 * R[0]:3 * R[0] + 3]) for R in names)
    return explore(start, steps, broken)


def walk(seed, N, f, moves, drop=()):
    """A lying coordinator takes random steps on the code of the toy, among three committees, and in a resharing it leaves out its tests of coins, rows and shares. All claims but hidden are tested after each step, and each new sharing when it is first stored.
    Gives the claims that failed, the counts of what happened and the number of keys that no test reached."""
    net = PL.world(seed, drop, size=3600, vals=2)
    rng, pick = net.rng, lambda xs: xs[int(net.rng.integers(len(xs)))]
    some = lambda xs, k: sorted(int(x) for x in rng.choice(list(xs), int(rng.integers(k, len(xs) + 1)), replace=False))
    Ks = [PL.born(net, N, f, {int(x) for x in rng.choice(range(1, N + 1), f, replace=False)})]
    Ks += [Com(net, e, N, f, {int(x) for x in rng.choice(range(1, N + 1), f, replace=False)}) for e in (1, 2)]
    runs, did, kids, records = [], dict.fromkeys(("records", "sharings", "keys", "opened by honest places", "erased"), 0), [], set()
    fails, tested = set(), set()

    def test():
        rows = [(K, R, sum(R in K.p[j].rows for j in K.good)) for K in Ks for R in {R for j in K.good for R in K.p[j].rows}]
        held = {(K, kid) for K, kid in kids if sum(kid in K.p[j].work for j in K.good) > f}
        tested.update(kid for _, kid in held)
        now = dict(shut=all(PL.shut(K) for K in Ks), rows=all(PL.true(K, R, net.key) for K, R, n in rows if n > f), keys=all(PL.right(K, kid) for K, kid in held),
                   kept=any(n > f and not any(K.p[j].gone for j in K.good) for K, R, n in rows))
        fails.update(k for k, v in now.items() if not v)
    for _ in range(moves):
        K, what = pick(Ks), pick(("setup", "setup", "end", "end", "open", "rows", "rows", "load", "load", "repair", "repair", "turn", "turn", "restart", "drop", "lie"))
        live = [j for j in K.all if not K.p[j].gone]
        names, sus = sorted({R for j in K.good for R in K.p[j].rows}), sorted({su for j in K.good for su in K.p[j].admitted})
        if what == "setup" and len(live) == N:
            r = PL.upto(K, pick(("whole", "own")), some(K.all, N - f))
            runs += [r] * bool(r)
        elif what == "end" and runs:
            r = pick(runs)
            r.got = {**getattr(r, "got", {}), **PL.accept(r, some(r.sets[0], len(r.sets[0]) - 1))}
            if any([r.admit(j, r.got) for j in some(r.sets[0], 1) if j not in r.B.C]):
                records.add(r.su)
        elif what == "open" and runs:
            r = pick(runs)
            did["opened by honest places"] += sum(bool(r.who[j].disclose(r.key(j))) and not r.who[j].corrupt for j in some(r.sets[0], 1))
        elif what == "rows" and names and K.epoch < 2 and net.S.ring["s"].next < 1800:
            B, R = pick(Ks[K.epoch + 1:]), pick(names)
            old = [j for j in live if R in K.p[j].rows]
            if len(old) >= K.T:
                r = Rows("rows", B, some(B.all, B.T), K, some(old, K.T), R, int(rng.integers(4)))
                r.skips, c = True, K.p[pick(sorted(K.C))]
                usual = c.lie
                if rng.random() < 0.3:      # a lie of an old cheater, for this run only
                    c.lie = PL.lie(rng, pick(("deal*", "offset", "coin")), [128 + j for j in B.all])
                if r.ahead() and rng.random() < 0.8:
                    new = r.after(some(r.sets[1], 1))
                    did["sharings"] += bool(new)
                    fails.update(["first store"] * bool(new and not PL.made(r, new, net.key)))
                did["opened by honest places"] += sum(bool(p.disclose(r.key(n))) and not p.corrupt for n, p in r.who.items())
                c.lie = usual
        elif what == "load" and names and sus:
            R, su = pick(names), pick(sus)
            L = next(K.p[j].sets[su]["L"] for j in K.good if su in K.p[j].admitted)
            able = [j for j in L if R in K.p[j].rows and su in K.p[j].admitted]
            kid = load(K, R, su, able) if rng.random() < 0.5 else len(able) > 2 * f and load_padded(K, R, su, able, change=rng.random() < 0.3, force=True)
            kids += [(K, kid)] * bool(kid)
        elif what == "repair":
            repair(K.p[pick(K.all)], some(K.all, 1))
        elif what == "turn" and K.epoch < 2:
            p, B = K.p[pick(K.good)], pick(Ks[K.epoch + 1:])
            p.see(*Ks[:B.epoch + 1])
            [ask(p, B.p[j], []) for j in some(B.all, B.T)], settle(p)
        elif what == "restart":
            K.p[pick(K.good)].restart()
        elif what == "drop" and sus:
            K.p[pick(K.good)].drop(pick(sus))
        elif what == "lie":
            c = pick(sorted(K.C))
            kind = pick(("part*", "entry*", "deal*", "comb", "offset", "confirm", "bare", "term", "cell", "sheet", "hash*", "coin", "dispute*", "none", "none", "none"))
            K.p[c].lie = PL.lie(rng, kind, [j for j in K.all if j != c] + [128 + j for j in K.all] * (kind in ("deal*", "dispute*")))
            K.p[c].lie["claims"] = names[:1] + [b"nothing"]
        test()
    did["records"], did["keys"] = len(records), len({k for _, k in kids})
    did["erased"] = sum(K.p[j].gone for K in Ks for j in K.good)
    return sorted(fails) + ["hidden"] * PL.falls(*Ks), did, did["keys"] - len(tested)


def unseen():
    """Without the row test a dealer bends the row of a place that does not store. Gives the test of stored points and the test at the first store."""
    net = PL.world(1, ("row test",), size=2500)
    A, B = PL.born(net, 4, 1, {2}), Com(net, 1, 4, 1, {2})
    A.p[2].lie = {"deal": {129}}
    r = Rows("rows", B, B.all, A, A.all, A.kid, 0)
    r.skips = True
    R = r.ahead() and r.after((131, 132))
    return PL.true(B, R, net.key), PL.made(r, R, net.key)


def run(check):
    print("\n3. Orders of events")
    broke, n = gate()
    check("set-up among four, all orders on two views: %d states, no honest place admits a run with an exposed or unequal seed" % n, not broke)
    broke, n = gate(copies=1)
    check("with one copied process: %d states, the same" % n, not broke)
    check("it breaks with two copied places, and without each of: " + ", ".join(r := ("lock and erase run", "stop and erase at disclosure", "admit first", "form su")), gate(copies=2, views=(1,))[0] and all(gate(x)[0] for x in r))
    broke, n = custody()
    check("rows, claims and erasure over three committees of four, all orders: %d states, f + 1 sound places keep one sharing, on a committee that has voted and not erased" % n, not broke)
    check("it breaks with erasure on f + 1 claims, at the turn, or before the vote", all(custody(x)[0] for x in ("claims", "turn", "voted")))
    for N, f, count, moves in ((4, 1, 30, 110), (7, 2, 6, 70)):
        out = [walk(1000 + i, N, f, moves) for i in range(count)]
        tot = {k: sum(d[k] for _, d, _ in out) for k in out[0][1]}
        check("%d random walks among %d: %s; no claim fails after any step, and the tests reach all keys" % (count, N, ", ".join("%d %s" % (v, k) for k, v in tot.items())), not any(x or n for x, _, n in out))
    check("the test of a new sharing finds a false row at a place that has not stored, which the test of stored points misses", unseen() == (True, False))
    seen = {d: sorted({k for i in range(30 if d == "row test" else 8) for k in walk(1000 + i, 4, 1, 110, d.split(" and "))[0]}) for d in ("lock and erase run", "lock rows and erase halves", "row test", "fit offset", "padded signers", "drop keeps points")}
    check("the walks find a failure without " + "; ".join("%s (%s)" % (d, ", ".join(k)) for d, k in seen.items()), all(seen.values()) and all("first store" in seen[d] for d in ("row test", "fit offset")))
