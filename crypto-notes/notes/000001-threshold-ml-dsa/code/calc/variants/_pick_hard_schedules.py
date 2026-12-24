"""Random schedules over two pools, with copies, old bytes, false requests and reports, withdrawals and falls, for pick_hard_toy.py."""
import collections

from _pick_hard_nonce_plays import *

COUNTS = (4, 4, 3)


def other_row(w):
    """A second row of the same key, with the other place of the verdict, on the same own and pair keys."""
    v = copy.copy(w); lever = not w.rec["lever"]; g = H("group", w.core.pk, w.rec["form"], lever, w.rec["wide"], w.rec["keep"])
    v.rec = dict(w.rec, g=g, task=H("task", g, w.S, COUNTS), lever=lever)
    return v


def other_set(w):
    """A second set of four among five parties. The three common members keep shares, own keys and pair keys. Party 4 holds the share of party 3, and neither falls."""
    v = copy.copy(w); v.S = (0, 1, 2, 4); v.rec = dict(w.rec, task=H("task", w.rec["g"], v.S, COUNTS)); new = {j: w.net.rng.bytes(32) for j in (0, 1, 2)}
    v.store = {i: dict(x=w.store[i]["x"], own=w.store[i]["own"], pair=both({j: w.store[i]["pair"][j] for j in (0, 1, 2) if j != i}, {4: new[i]})) for i in (0, 1, 2)}
    v.store[4] = dict(x=w.store[3]["x"], own=w.net.rng.bytes(32), pair=new)
    return v


def fall(w, i):
    """The judge looks before each fall, since a fall takes the messages of the fallen party out of its count."""
    if i not in w.judge.held:
        w.judge.early.update(w.judge.look()); w.fall(i)


def change(w, name, common, private, sid, notes):
    """A false request of the right shape."""
    rng = w.net.rng; j = int(rng.choice(w.S))
    if name == "nonces":
        return both(common, {j: rng.bytes(32)}), private
    if name == "slot":
        return common, both(private, {j: int(rng.integers(100, 999))})
    if name in ("echo", "pledge"):
        return [(common[0] + 1) % P] + common[1:], private
    if name == "toss":
        notes["input"] = j, rng.bytes(64 if w.rec["wide"] else 32)
        return both(common, {j: (common[j][0], H("toss-commit", sid, *notes["input"]))}), private
    if name == "input":
        return both(common, {j: rng.bytes(len(common[j]))}), private
    if name == "prove":
        return ((both(common[0], {j: OTHER}), common[1]) if rng.random() < .5 else (common[0], [(common[1][0] + 5) % P] + common[1][1:])), private
    if name == "open":
        notes["finish"] = j, (SALT, [1, 2, 3])
        return both(common, {j: H("pledge", sid, *notes["finish"])}), private
    if name == "finish":
        return both(common, {j: (common[j][0], [(common[j][1][0] + 1) % P] + common[j][1][1:])}), private
    return common, both(private, {j: {h: OTHER for h in private[j]}})


def trunk(w, lead, loose, falls, old, count):
    """Steps 1 to 5. lead is the signer whose chain is followed, and loose holds the signers that may be copied or started on old bytes."""
    rng = w.net.rng; some = lambda br, p: w.fork({i: q for i, q in br.items() if i in loose}, {i for i in loose if rng.random() < p})
    br = {i: w.new(i, old.get(i) if i in loose and rng.random() < .6 else None) for i in w.S}
    count["old bytes"] += sum(p.bytes == old.get(i) for i, p in br.items()); old.update({i: br[i].bytes for i in loose}); strings = {i: p.u for i, p in br.items()}
    late = [(p, (p.strings(strings=both(strings, {0: rng.bytes(64)}) if rng.random() < .5 else strings) or {}).get("node")) for p in some(br, .5).values()]
    r, notes = w.begin(br)[1], {}
    [w.passes({p.i: p}, {p.i: node}) for p, node in late]
    for name in STEPS[1:]:
        if len(r) < 4:
            return None
        if rng.random() < .02:
            fall(w, int(rng.choice(falls)))
        common, private = w.request(name, r); private = private or {i: None for i in w.S}; sid, true = br[lead].p.get("sid"), (common, private)
        common = both(common, dict([notes[name]])) if name in notes else common
        if rng.random() < .04:
            common, private = change(w, name, common, private, sid, notes)
        count["false requests"] += (common, private) != true
        keep, sides = some(br, 1), [(some(br, .6), *change(w, name, common, private, sid, {}))] if rng.random() < .5 else []
        for side, c, p in sides if rng.random() < .5 else ():
            w.deliver(side, c, p)
        first = rng.random() < (.12 if name in ("slot", "prove") else .01)      # the signer of the chain gets another request first, and copies of all others take it
        if first:
            later = {}; whole, other = some(br, 1), change(w, name, common, private, sid, later); w.deliver({lead: br[lead]}, *other, go=False); count["requests ahead of the one due"] += 1
        r = w.deliver(br, common, private)
        for side, c, p in sides:
            w.deliver(side, c, p)
        if first:
            q = w.deliver(whole, *other)
            if lead not in r:      # the chain goes on with the request that this signer took
                br.update(whole); notes.update(later); r, (common, private) = q, other
        miss = [i for i in w.S if i not in r]
        if miss and lead not in miss or miss and br[lead].pending:
            for i in miss:
                if i in falls and i not in w.judge.held and rng.random() < .8:
                    fall(w, i); count["falls that close a node"] += 1
                if i != lead and i in w.judge.held:
                    br[i] = keep[i]; r.update(w.deliver({i: br[i]}, common, private))
            for i in w.S:
                r.update(w.passes({i: br[i]}, {i: br[i].pending[0]}) if i not in r and br[i].pending else {})
        elif rng.random() < .3:      # the chain goes on with a copy that took the same request
            j = int(rng.choice(sorted(loose))); q = w.deliver({j: keep[j]}, common, private)
            if j in q:
                br[j], r[j] = keep[j], q[j]
    return br if len(r) == 4 else None


def nonces(w, br, lead, loose, falls, count, moves):
    rng, k, runs, sent, procs = w.net.rng, br[lead], [], {}, {i: [p] for i, p in br.items()}
    pick = lambda xs: xs[int(rng.integers(len(xs)))]

    def twin(p):
        q = p.twin(); w.all.append(q); procs[p.i].append(q)
        return q
    apart = lambda b: {i: twin(p) for i, p in b.items() if i in loose and (p.corrupt or rng.random() < .7)}
    for _ in range(moves):
        if rng.random() < .015:
            fall(w, int(rng.choice(falls)))
        move = rng.random()
        if move < .08:
            twin(pick(procs[pick(sorted(loose))]))
        elif move < .12:
            p, m = pick(procs[pick(w.S)]), pick([b"m", b"n"])
            if rng.random() < .5 and (p.i, m) != (2, b"n"):
                w.tell(p, m)
            else:
                p.withdraw(msg=m); count["withdrawals"] += 1
        elif move < .14:
            pick(procs[pick(w.S)]).drop(n=int(rng.integers(4)))
        elif move < .3 or not [x for x in runs if x[2].get(lead)]:
            todo = [n for n in range(4) if at(k, n)["at"] in ("fresh", "committed")]; n = todo[0] if todo and rng.random() < .8 else int(rng.integers(4))
            b = {i: pick(c) if rng.random() < .5 else c[0] for i in w.S for c in [[p for p in procs[i] if at(p, n)["at"] in ("fresh", "committed")]] if c}
            sent.setdefault(n, {}).update({i: x for i, p in b.items() if at(p, n)["at"] == "fresh" for x in [p.commit(n=n)] if x})
            if len(sent[n]) < 4:
                continue
            cms, cells, sides = {i: x["cm"] for i, x in sent[n].items()}, sum(x["cells"] for x in sent[n].values()) % CELLS, [b]
            if rng.random() < .5:
                sides.insert(int(rng.integers(2)), apart(b))
            for side in sides:
                side = {i: twin(p) if p.corrupt else p for i, p in side.items()}; free = [next((m for m, x in enumerate(k.p[kind]) if x == "free"), None) for kind in ("search", "spare")]
                spent = [m for m, x in enumerate(k.p["search"]) if x == "spent"]
                num, drop = free if None not in free and rng.random() < .7 else [pick(spent or [0, 1, 2, 3]), free[1] or 0], int(rng.integers(4)) if rng.random() < .15 else n
                j = pick((0, 1)) if rng.random() < .15 else None; listed = cms if j is None else both(cms, {j: H("pad-commit", k.p["sid"], j, n, OTHER)}); v = {}
                for part in [side] if rng.random() < .85 else [{i: p} for i, p in side.items()]:
                    v.update(w.reveal(part, n, [b"m", b"n"][rng.random() < .2], listed, (cells + (rng.random() < .1)) % CELLS, *num, drop=None if drop == n else drop))
                seeds = sent.get(("seeds", n)) or w.seeds(v)
                if all(H("pad-commit", k.p["sid"], h, n, seeds[h]) == cms[h] for h in w.S):
                    sent["seeds", n] = seeds
                seeds = seeds if j is None else both(seeds, {j: OTHER})
                runs.append([{i: side[i] for i in v}, n, {i: side[i].scores(n=n, round=2, seeds=seeds) for i in v}, []])
        else:
            live = [x for x in runs if any(x[2].values())]; main = [x for x in live if x[2].get(lead)]
            run = main[-1] if main and rng.random() < .6 else pick(live); b, n, r, log = run; x = rng.random()
            alive = lambda b: {i: y for i, y in r.items() if i in b and at(b[i], n)["at"] != "ended"}
            if x < (.5 if len(b) == 4 and at(b[lead], n)["at"] in ("bit", "answer") else .25):      # copies go on apart, or this signer goes on with them
                side = apart(b); runs.append([side, n, {i: r[i] for i in side}, log])
                for i in side if rng.random() < .5 else ():
                    b[i], side[i] = side[i], b[i]
                continue
            if x < .32 and lead in b:      # one member is left out, and may fall later
                j = pick([i for i in w.S if i != lead])
                if j not in b or b[j].corrupt:
                    continue
                first = [[sum(v) % P for v in zip(*(y["values"] for y in r.values()))]] if len(r) == 4 and all(y and y["values"] for y in r.values()) else []
                b = run[0] = {i: p for i, p in b.items() if i != j}; count["members left out"] += 1
                out = w.rounds(b, n, alive(b), lambda st, sums: first.pop() if first else [1] if st["at"] == "answer" and len(sums) == 1 else sums, most=int(rng.integers(1, 40)))
                if j in falls and rng.random() < .5:
                    fall(w, j)
            else:
                false, shadow = rng.random() < (.12 if lead in b else .6), apart(b) if len(b) == 4 and rng.random() < .25 else {}

                def report(st, sums):
                    sums = dict(log).get((st["round"], len(sums)), sums) if len(b) < 4 else sums
                    if false and rng.random() < .4:
                        m = int(rng.integers(len(sums))); sums = [1] if st["at"] == "answer" and len(sums) == 1 else sums[:m] + [(sums[m] * 3 + (st["at"] != "verdict")) % P] + sums[m + 1:]
                    log.extend([((st["round"], len(sums)), sums)] if len(b) == 4 else [])
                    return sums
                most, before = int(rng.integers(1, 12)), alive(shadow)
                out = w.rounds(b, n, alive(b), report, most=most)
                w.rounds(shadow, n, before, lambda st, sums: dict(log).get((st["round"], len(sums)), sums), most=most)      # copies take the same reports
            run[2] = {i: out.get(i) if "z" not in (out.get(i) or {}) else None for i in b}


def schedule(net, seed=0, steady=True, sets=False, moves=80):
    """Signer 0 cheats. Each of two pools has a lead that never falls and, if steady is set, is never copied. The second pool has another lead, row or set in some runs. Gives what shows, and counts."""
    w = World(net, T=4, counts=COUNTS, form=("bound", "late")[seed % 2], lever=seed % 3 == 0, wide=seed % 5 == 0, keep=70)
    count, old, swap = collections.Counter(), {}, seed % 4 >= 2 and not sets
    for turn in range(2):
        v = w if not turn else other_set(w) if sets else other_row(w) if net.rng.random() < .5 else w
        lead, falls = 2 if swap and turn else v.S[-1], [1] if swap else [1, 2]; loose = set(v.S) - ({lead} if steady else set())
        [old.pop(i, None) for i in ((2, 3) if swap else ())]
        br = trunk(v, lead, loose, falls, old, count)
        if br:
            count["ready pools"] += 1
            [v.tell(p, m) for p in br.values() for m in (b"m", b"n") if (p.i, m) != (2, b"n")]
            nonces(v, br, lead, loose, falls, count, moves)
    out = both(w.judge.early, w.judge.look()); count.update(falls=len(w.judge.held) - 1, releases=w.judge.releases)
    return out, count
