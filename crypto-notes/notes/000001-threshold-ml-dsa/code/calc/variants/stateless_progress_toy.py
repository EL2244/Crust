"""Progress of key generation, repair and resharing for the stateless signers (proofs/stateless-progress.md).

Run:  python3 stateless_progress_toy.py   (about two minutes)

Values are ideal. A point is true or carries an error, a tag is the name of its key with its text, and a byte is held or not.
The coordinator follows section 2 of proofs/stateless-keygen.md on a list with Q commits, at one index and out of calm. The first
sending of a request is short: it carries no item and names the view. Each later sending is whole. A reply names the bytes of its
request and nothing else. The rules X1 to X6 of the proof can be dropped. Without X6 the coordinator reads a reply as the answer to
the newest sending of these bytes, or to the oldest one under the option "oldest". The option "count" puts a count in place of a stamp.
Five options read other words of the proof loosely. "check" and "kind" keep one answer of a party for a whole check, or for each kind
of answer, in place of one for each subject. "resend" meets X4 by sending an open request for a hello again. "unasked" lets any final
signature close a repair. "file" takes replies to closed requests too, and hands on all tags.
"""
import random
import sys
from itertools import combinations

ALL = frozenset(["X1", "X2", "X3", "X4", "X5", "X6"])
AFTER = ("cubes", "key", "final")      # step 9, step 10 and its signature


def freeze(x):
    if isinstance(x, dict):
        return frozenset((k, freeze(v)) for k, v in x.items())
    return frozenset(x) if isinstance(x, set) else tuple(x) if isinstance(x, list) else x


class World:
    def __init__(w, N, f, bad, move=False):
        w.N, w.f, w.bad, w.move, w.all = N, f, set(bad), move, range(1, N + 1)
        w.good = [j for j in w.all if j not in w.bad]
        w.listed, w.sets = list(w.all)[:f + 1], list(combinations(w.all, N - f))
        w.P, w.net, w.t, w.signed, w.log = {j: Party(w, j) for j in w.all}, [], 0, set(), []

    def covers(w, it):
        kind, i, d, j, _ = it
        who = w.listed if kind == "forward" else [i] * (i in w.listed and d == 1)
        return {(l, A) for A in w.sets if i in A and j in A for l in who if l in A}

    def finish(w, who, parts=True):
        for j in who:
            p = w.P[j]
            p.bytes, p.final, p.parts = True, True, {k: 1 for k in w.all if k != j and parts}
            w.signed.add(j)

    def done(w): return all(w.P[j].final and all(w.P[j].key(k) == w.P[k].key(j) != None for k in w.good if k != j) for j in w.good)

    # Moves of the network with the cheaters. Each is a request that anyone may send.

    def mend(w, j):
        """A repair with forwards alone, which carry no part."""
        its = [r["item"] for i in w.all if i != j for r in [w.P[i].handle(dict(do="forward", to=j, d=w.P[j].d, items=[]))] if "item" in r]
        return "final" in w.P[j].handle(dict(do="repair", items=its, finals=w.signed))

    def prime(w, j, q):
        """The transcript of a view with no item, so that a short request finds it in memory."""
        if w.P[j].bytes:
            w.P[j].view = q["view"]


class Party:
    def __init__(s, w, j): s.w, s.j, s.d, s.parts, s.bytes, s.final, s.view, s.named = w, j, 1, {}, False, False, None, True
    def key(s, k): return frozenset({(s.j, s.d), (k, s.parts[k])}) if k in s.parts else None
    def tags(s, on): return {k: (s.key(k), on) for k in s.parts}
    def valid(s, tags, on): return {i for i, ts in tags.items() if i != s.j and s.key(i) and (s.key(i), on) in ts}
    def report(s, restart): s.w.net += [("report", s.j, dict(restart=restart, commits=s.bytes, hello=None if s.final else s.d, final=s.final and s.w.move))] * s.named

    def restart(s, lose=False, draw=False, named=True):
        """named is False while the caller has not named the coordinator again. The name then brings the report."""
        s.view, s.named = None, named
        if lose or draw:
            s.parts, s.bytes, s.final, s.d = {}, False, False, s.d + draw
        s.w.net = [m for m in s.w.net if not (m[0] == "ask" and m[1] == s.j and s.w.rnd.random() < 0.5)] if hasattr(s.w, "rnd") else s.w.net
        s.report(True)

    def write(s, final):
        new = not s.bytes or final and not s.final and s.w.move
        s.bytes, s.final = True, s.final or final
        if final:
            s.w.signed.add(s.j)
        if new:
            s.report(False)

    def handle(s, q):
        w, do, j = s.w, q["do"], s.j
        mine = [it for it in q["items"] if it[3:] == (j, s.d)]
        for kind, i, d, *_ in mine:
            if kind == "deal" and d > s.parts.get(i, 0):
                s.parts[i] = d
        if do == "hello":
            return dict(hello=s.d)
        if do == "deal":
            return dict(item=("deal", j, s.d, q["to"], q["d"]))
        if do == "hand":
            return dict(ok=True)
        if do == "marks":
            return dict(commits=s.bytes)
        if do == "repair" and s.final:
            return dict(final=True)
        need = {(l, A) for A in w.sets if j in A for l in w.listed if l in A and (l != j or s.d > 1)}
        if not s.bytes and not need <= set().union(*[w.covers(it) for it in mine]):
            return dict(lack=True)
        if do == "forward":
            return dict(item=("forward", j, 0, q["to"], q["d"]))
        if do == "repair":
            if len(q["finals"]) <= w.f:
                return dict(refuse=True)
            s.write(True)
            return dict(final=True)
        if w.move:      # R2 and R3; the value of R1 is taken as held
            if do == "final" and len(s.valid(q["tags"], "delta")) < 2 * w.f:
                return dict(refuse=True)
            s.write(do == "final")
            return dict(final=True) if do == "final" else dict(tags=s.tags("delta"))
        if not q["whole"] and do != "one" and (s.view is None or s.view[:len(q["rests"])] != q["rests"]):
            return dict(lack=True)
        s.view = s.view if s.view is not None and s.view[:len(q["view"])] == q["view"] else q["view"]
        if do in ("one", "two"):
            return dict(err=0)
        if do in ("prove", "sign"):
            return dict(nu=0, tags=s.tags(("proof", q["check"])), sig=do == "sign")
        if do == "ends":
            miss = set(q["check"][1]) - {j} - q["sigs"] - s.valid(q["tags"], ("proof", q["check"]))
            return dict(complain=miss) if miss else dict(tags=s.tags(("ends", q["check"])))
        for on in [("ends", q["check"]), "cubes", "key"][:AFTER.index(do) + 1]:
            if len(s.valid(q["tags"], on)) < 2 * w.f:
                return dict(refuse=True)
        s.write(do == "final")
        return dict(final=True) if do == "final" else dict(tags=s.tags(do))


class Lead:
    """The honest named coordinator. It starts out of calm."""

    def __init__(s, w, rules=ALL, holders=None, old=False, fresh=0):
        s.w, s.rules, s.reqs, s.hello, s.items = w, rules, {}, {}, {j: set() for j in w.all}
        s.fresh, s.count, s.sent, s.reports, s.began = random.Random(fresh), 0, {}, [], -1
        s.holders, s.lacking, s.due, s.finals, s.replies = set(holders or list(w.all)[:(w.N + w.f) // 2 + 1]), set(), {j: 0 for j in w.all}, set(), old
        s.pts, s.o, s.checks, s.kept, s.carry, s.liars, s.vecs = {}, (), {}, [], None, set(), {}
        s.tags, s.gave, s.took, s.told = {j: {} for j in w.all}, {}, {}, {j: -1 for j in w.all}
        if old:      # it ran the key generation and kept what it received
            s.finals, s.items = set(w.all), {j: {("deal", i, 1, j, 1) for i in w.all if i != j} for j in w.all}
        [w.P[j].report(True) for j in w.good]

    def restart(s):
        """It forgets its sendings, asks anew, and takes the reports that it kept as if they came now."""
        s.sent, s.began, kept, s.reports = {}, s.w.t, s.reports, []
        [s.report(j, r) for j, r in kept]
        [s.send(q, True) for q in s.reqs.values() if q["open"]]

    def shown(s, k): return {i: {t for _, t in ts.values() if t} for i, ts in s.tags[k].items()}

    def ask(s, key, j, do, carry=(), **a):
        if key not in s.reqs:
            s.reqs[key] = q = dict(key=key, j=j, do=do, a=a, open=True, whole=False, carry=carry)
            s.send(q, False)

    def held(s, q):
        """All that it holds for this request. For steps 9 and 10 this takes in all ends and tags of the check that they carry."""
        j, c = q["j"], s.carry if q["do"] in AFTER else q["a"].get("check")
        ends = [(k, i, t) for k in s.tags for i, ts in s.shown(k).items() for t in ts if t[1] == ("ends", c)] if q["do"] in AFTER else []
        return (frozenset(s.items[j]), freeze(s.shown(j)), c, frozenset(s.checks[c]["sigs"]) if c else None, frozenset(ends), frozenset(s.finals) if q["do"] == "repair" else None)

    def send(s, q, whole):
        w, j, do = s.w, q["j"], q["do"]
        q["whole"], q["held"], w.t = q["whole"] or whole, s.held(q), w.t + 1
        m = dict(q["a"], do=do, whole=whole, items=set(s.items[j]) if whole or do == "repair" else set(q["carry"]))
        m.update(tags=s.shown(j) if do in AFTER + ("ends",) else {}, finals=set(s.finals) if do == "repair" else set())
        c = s.carry if do in AFTER else m.get("check")
        if c:
            m.update(check=c, view=c[0], rests=c[0][:1] if do == "prove" else c[0], sigs=set(s.checks[c]["sigs"]))
        s.count += 1
        m["stamp"] = s.fresh.getrandbits(64) if "X6" in s.rules else s.count if "count" in s.rules else None
        m["bytes"] = freeze(m)
        s.sent.setdefault((j, m["bytes"]), []).append((q, w.t))
        w.net.append(("ask", j, m))

    def report(s, j, r):
        s.reports += [(j, r)] * ((j, r) not in s.reports)
        s.holders |= {j} if r["commits"] else set()
        if r["final"]:
            s.finals.add(j)
            s.replies = True
        if r["hello"]:
            s.hello[j], s.due[j] = max(s.hello.get(j, 0), r["hello"]), s.due[j] + 1
            s.lacking.add(j)
        if r["restart"]:
            s.told[j] = s.w.t
            [s.send(q, True) for q in s.reqs.values() if q["open"] and q["j"] == j]

    def reply(s, j, m, o):
        w, do = s.w, m["do"]
        known = (s.sent.get if m["stamp"] is None else s.sent.pop)((j, m["bytes"]), [])
        named = [x for x in known if x[0]["open"]]
        on = (dict(prove="proof").get(do, do), m["check"]) if do in ("prove", "ends") else do      # the subject
        if "file" in s.rules and known:
            s.hello[j] = max(s.hello.get(j, 0), o.get("hello", 0))
            [s.items[it[3]].add(it) for it in [o.get("item")] if it]
            [s.tags[k].setdefault(j, {}).update({("filed", t): (0, t)}) for k, t in o.get("tags", {}).items() if do != "sign"]
        if not named:
            if "final" in o:      # a final signature needs no request
                s.finals.add(j)
                s.holders.add(j)
                [q.update(open=False) for q in s.reqs.values() if "unasked" in s.rules and q["j"] == j and q["do"] == "repair"]
            return
        q = named[-1][0]
        left = s.sent[j, m["bytes"]][0][1] if "oldest" in s.rules else named[-1][1]
        if "lack" in o or "refuse" in o:
            s.lacking |= {j} if "lack" in o else set()
            if "lack" in o and (not q["whole"] or "X2" in s.rules) or "refuse" in o and "X1" in s.rules:
                s.send(q, True)
            return
        c = s.checks.get(m.get("check"))
        if do == "sign" and not o["sig"] or "complain" in o and (not o["complain"] or o["complain"] & m["sigs"] or not o["complain"] <= set(m["check"][1])):
            return
        q["open"] = False
        [s.took.setdefault((j, it), []).append((left, w.t)) for it in m["items"]]
        if "complain" in o:
            c["owed"] |= o["complain"] - c["sigs"]
            c["wait"].append((j, o["complain"]))
            return
        s.hello[j] = max(s.hello.get(j, 0), o.get("hello", 0))
        s.holders |= {j} if o.get("commits") or "final" in o else set()
        s.finals |= {j} if "final" in o else set()
        if "item" in o:
            s.items[o["item"][3]].add(o["item"])
        if "err" in o:
            s.pts.setdefault(m["view"], {}).setdefault(j, o["err"])
        if do == "prove":
            c["proofs"].setdefault(j, o["nu"])
        if do == "sign":
            c["sigs"].add(j)
            c["owed"].discard(j)
        if "tags" in o and do != "sign":
            s.vecs.setdefault(on, set()).add(j)
            slot = on if on in AFTER + ("delta",) else "check" if "check" in s.rules else on[0] if "kind" in s.rules else on
            if left >= s.gave.get((j, slot), (-1,))[0]:      # the reply whose sending left last is kept
                s.gave[j, slot] = (left, m["items"], q, on)
                [s.tags[k].setdefault(j, {}).update({slot: (left, o["tags"].get(k))}) for k in w.all if k != j]

    def draw(s, views):
        busy = {q["j"] for q in s.reqs.values() if q["open"] and q["do"] in ("one", "two", "prove", "sign") and q["key"][0] != "again"}
        S = tuple(j for j in s.w.all if j not in busy | s.liars and all(j in s.pts.get(v, ()) for v in views))[:2 * s.w.f + 1]
        return S if len(S) > 2 * s.w.f else None

    def through(s, S, v): return tuple((h, s.pts[v][h], S) for h in S if s.pts[v][h])      # the empty tuple is the true reply

    def start(s, S):
        c = (s.o, S)
        s.checks.setdefault(c, dict(proofs={}, sigs=set(), owed=set(), wait=[], n=0, over=False))
        [s.ask(("prove", c, h), h, "prove", check=c) for h in S]

    def products(s):
        w = s.w
        [s.ask(("one", j), j, "one", view=()) for j in w.all]
        if not s.o and (S := s.draw([()])):
            s.o = (s.through(S, ()),)
        [s.ask(("two", s.o[0], j), j, "two", view=s.o[:1], rests=()) for j in w.all if s.o]
        if s.o and not any(not s.checks[c]["owed"] for c in s.kept) and (S := s.draw([(), s.o[:1]])):
            if not s.kept and s.through(S, ()) != s.o[0]:
                s.o = (s.through(S, ()),)
            else:
                s.o = s.o if s.kept else (s.o[0], s.through(S, s.o[:1]))
                s.start(S)
        for c, x in list(s.checks.items()):
            false = {h for h in x["proofs"] if s.pts[()][h] or s.pts[c[0][:1]][h]}
            s.liars |= {h for h in false if x["proofs"][h] == 0}      # a true sum beside false points
            [s.ask(("sign", c, h), h, "sign", check=c) for h in x["owed"]]
            for j, hs in list(x["wait"]):
                if hs <= x["sigs"]:
                    x["wait"].remove((j, hs))
                    x["n"] += 1
                    s.ask(("ends", c, j, x["n"]), j, "ends", check=c)
            if len(x["proofs"]) == len(c[1]) and not x["over"] and not s.liars & set(c[1]):
                [s.ask(("ends", c, j), j, "ends", check=c) for j in w.all]
                if len(s.vecs.get(("ends", c), ())) > 2 * w.f:
                    x["over"] = True
                    s.liars |= {h for h, nu in x["proofs"].items() if nu == "false"}      # the product is missed
                    if not s.liars & set(c[1]):
                        assert c[0] == ((), ())
                        s.kept.append(c)
                        s.o = c[0]
        s.carry = next((c for c in s.kept if not s.checks[c]["owed"]), s.carry)
        for before, do in zip((None,) + AFTER, AFTER):
            if s.carry and (not before or len(s.vecs.get(before, ())) > 2 * w.f):
                [s.ask((do, j), j, do) for j in w.all]
        s.replies = s.replies or len(s.vecs.get("key", ())) > 2 * w.f

    def again(s):
        """The rule on tags, on the kept reply. Under rule X3 only sendings count that left after the latest report of a restart."""
        for (j, _), (left, its, q, on) in list(s.gave.items()):
            if isinstance(on, tuple) and on[1][0] != s.o:
                continue
            since = s.told[j] if "X3" in s.rules else s.began
            for it in [it for it in sorted(s.items[j]) if it[0] == "deal" and it[4] == s.hello.get(j)]:
                if not (left > since and (it in its or any(since < l and came < left for l, came in s.took.get((j, it), ())))):
                    s.ask(("again", j, on, it, since, left), j, q["do"], carry=[x for x in s.items[j] if x[:2] == it[:2]], **q["a"])

    def step(s):
        w = s.w
        for j in w.all:
            since = s.told[j] if "X4" in s.rules else -1
            if "resend" in s.rules and not shut(s, j, "hello"):      # the report has sent the open request again
                s.reqs.setdefault(("hello", j, since), dict(j=j, do="hello", open=False))
            s.ask(("hello", j, since), j, "hello"), s.ask(("marks", j), j, "marks")
            d = s.hello.get(j)
            [s.ask(("deal", i, s.hello[i], j, d), i, "deal", to=j, d=d) for i in w.all if d and i != j and s.hello.get(i)]
            [s.ask(("forward", i, j, d), i, "forward", to=j, d=d) for i in s.holders - {j} if d and j in s.lacking]
            [s.ask(("hand", j, it, s.due[j], since), j, "hand", carry=[it]) for it in sorted(s.items[j]) if it[4] == d]
            if s.replies and len(s.finals) > w.f and (s.due[j] or j not in s.finals and len(s.finals) > 2 * w.f):
                s.ask(("repair", j, s.due[j]), j, "repair")
        if not s.replies or len(s.finals) <= 2 * w.f:
            if w.move:
                [s.ask(("delta", j), j, "delta") for j in w.all]
                [s.ask(("final", j), j, "final") for j in w.all if len(s.vecs.get("delta", ())) > 2 * w.f]
            elif any(s.due.values()):
                s.products()
            s.again()
        [s.send(q, True) for q in list(s.reqs.values()) if q["open"] and q["held"] != s.held(q)]


def run(w, L, ticks, hold=lambda m: False, evil=lambda j, q: None, before=lambda m: None, until=None, ahead=lambda m: None, echo=None):
    """Each tick delivers all that is not held. Gives True once until() holds. ahead gives a reply that overtakes the true one, and echo repeats old messages."""
    for _ in range(ticks):
        L.step()
        if echo and w.log and echo.random() < 0.3:
            w.net.append(tuple(list(echo.choice(w.log))))
        now, w.net = w.net, []
        for m in now:
            w.t += 1
            if hold(m):
                w.net.append(m)
            elif m[0] == "ask":
                before(m)
                w.net += [("reply", m[1], m[2], o) for o in [ahead(m)] if o]
                o = evil(m[1], m[2]) if m[1] in w.bad else w.P[m[1]].handle(m[2])
                w.net += [("reply", m[1], m[2], o)] if o else []
            else:
                w.log.append(m)
                L.report(*m[1:]) if m[0] == "report" else L.reply(*m[1:])
        if (until or w.done)():
            return True
    return False


def asks(m, j, *do): return m[0] == "ask" and m[1] == j and (not do or m[2]["do"] in do)
def shut(L, j, *do): return not any(q["open"] and q["j"] == j and q["do"] in do for q in L.reqs.values())
def stage(w, L, ticks, until=lambda: False, **k): return run(w, L, ticks, until=until, **k)


def bare(w, L, **k):
    """Up to the pass, each sending with items to party 4 is delayed, and the network gives it the view."""
    stage(w, L, 60, hold=lambda m: asks(m, 4) and m[2]["items"], before=lambda m: asks(m, 4) and "view" in m[2] and w.prime(4, dict(view=m[2]["rests"])), until=lambda: L.kept, **k)


def late_part(rules):
    """Stall 1. A resharing: the deals of party 4 come late, and R3 overtakes them."""
    w = World(4, 1, [1], move=True)
    for j in w.all:
        w.P[j].bytes, w.P[j].parts = True, {k: 1 for k in w.all if k not in (j, 4)}
    L = Lead(w, rules)
    L.items = {j: {("deal", i, 1, j, 1) for i in w.all if i not in (j, 4)} for j in w.all}
    stage(w, L, 9, hold=lambda m: asks(m, 4, "deal", "delta"))
    stage(w, L, 9, hold=lambda m: asks(m, 4, "delta") or m[0] == "ask" and m[1] in (2, 3) and m[2]["items"])
    stage(w, L, 9, hold=lambda m: m[0] == "ask" and m[1] in (2, 3) and m[2]["items"])
    return run(w, L, 300)


def rotation(rules):
    """Stall 2. Losses pass from party to party, two of three hold a final state at each time, and others repair a party behind the coordinator."""
    w = World(4, 1, [1])
    w.finish(w.all)
    L = Lead(w, rules, old=True)
    stage(w, L, 9)
    w.P[3].restart(draw=True)
    stage(w, L, 9, hold=lambda m: asks(m, 4, "forward"))
    assert w.mend(3)
    w.P[4].restart(draw=True)
    stage(w, L, 19, hold=lambda m: asks(m, 3, "forward"))
    assert w.mend(4)
    w.P[3].restart(lose=True)
    return run(w, L, 300)


def lost_parts(rules, opened):
    """Stall 3. Party 4 loses its parts after it answered on them, is repaired on forwards alone, and gives ends with no tags.
    opened: parties 2 and 3 hold marks and no final state. Else all had finished, and party 3 loses its writes before and after."""
    w = opened_key() if opened else World(4, 1, [1])
    if not opened:
        w.finish(w.all)
        w.P[3].restart(lose=True)
        w.net = []
    L = Lead(w, rules)
    assert opened or w.mend(3)
    stage(w, L, 19, hold=lambda m: asks(m, 3, "two"))
    assert shut(L, 4, "hand", "one", "two")
    w.P[4].restart(lose=True)
    assert w.mend(4)
    stage(w, L, 3, hold=lambda m: asks(m, 3, "two") or asks(m, 4))
    bare(w, L)
    if not opened:
        w.P[3].restart(lose=True)
    return run(w, L, 300)


def opened_key():
    """Parties 2 and 3 hold marks and no final state, and final signatures of 1 and 4 exist."""
    w = World(4, 1, [1])
    w.finish(w.all)
    w.P[2].final = w.P[3].final = False
    w.signed = {1, 4}
    return w


def hidden_draw(rules, opened):
    """Stall 4. Party 4 draws anew and is repaired by others before its caller names the coordinator again, so its report holds no hello."""
    w = opened_key() if opened else World(4, 1, [1])
    opened or w.finish(w.all)
    L = Lead(w, rules)
    stage(w, L, 9, hold=lambda m: opened and asks(m, 3, "one"))
    w.P[4].restart(draw=True, named=False)
    assert w.mend(4)
    w.P[4].restart()
    opened or w.P[3].restart(lose=True)
    return run(w, L, 300)


def lower_attempt(rules, N=4, f=1):
    """Stall 5. Signing in the general form, by tags alone. Attempt 0 is rejected, party N draws anew, is repaired and paired, and attempt 1 is accepted. The cheaters are silent."""
    good, d = range(f + 1, N + 1), {j: 1 for j in range(1, N + 1)}
    key = lambda j, k: frozenset({(j, d[j]), (k, d[k])})
    tags, cookie, paired = set(), {}, set()
    give = lambda j, a, who=good: tags.update((j, k, a, x, key(j, k)) for k in who if k != j for x in range(3))
    def reads(k, a):
        """The peers that a refusal names at the first step that fails."""
        return next((bad for x in range(3) for bad in [{j for j in good if j != k and (j, k, a, x, key(j, k)) not in tags}] if len(good) - 1 - len(bad) < 2 * f), None)
    [give(j, 0) for j in good]
    cookie.update({j: d[j] for j in good if reads(j, 0) is None})
    d[N] += 1      # its report renews the pairings, of which none was used
    [give(j, 1) for j in good]
    for _ in range(50):
        named = {k: reads(k, 1) or (None if cookie[k] == d[k] else reads(k, 0)) for k in good}
        if not any(named.values()):
            return True
        for k, bad in named.items():
            for j in bad or ():
                if frozenset((j, k)) not in paired:
                    paired.add(frozenset((j, k)))
                    [give(x, a, [y]) for a in ((0, 1) if "X5" in rules else (1,)) for x, y in ((j, k), (k, j))]
    return False


def late_replies(rules):
    """Stall 6, by delays alone. Party 4 takes the deals, loses its writes and is repaired on forwards. Its old replies then name the bytes that hand it the deals again."""
    w = opened_key()
    L = Lead(w, rules)
    old = lambda m: m[0] == "reply" and m[1] == 4 and m[2]["do"] == "hand"
    stage(w, L, 19, hold=lambda m: asks(m, 3, "two") or old(m))
    w.P[4].restart(lose=True)
    assert w.mend(4)
    stage(w, L, 4, hold=lambda m: asks(m, 3, "two") or asks(m, 4) and m[2]["items"] or old(m))
    stage(w, L, 2, hold=lambda m: asks(m, 3, "two") or asks(m, 4) and m[2]["items"])
    bare(w, L)
    return run(w, L, 300)


def asked_ahead(rules):
    """Stall 6, with no loss. Party 4 holds its bytes from forwards and no part. The network asks it ahead on the bytes that will leave, and keeps the replies.
    A first play on other fresh bytes gives these requests. It stands for asking parties 2 and 3 ahead for the tags and signatures in them."""
    def play(fresh, requests):
        w = World(4, 1, [1])
        w.finish(w.all)
        w.signed, w.P[4].parts = set(), {}
        for j in w.all:
            w.P[j].final = False
        early, seen, kept = Party(w, 4), [], {}
        early.bytes = True
        for q in requests or ():
            w.prime(4, dict(view=q["rests"]))
            kept[q["bytes"]] = w.P[4].handle(q)
        def ahead(m):
            if asks(m, 4, "prove", "ends"):
                seen.append(m[2])
                early.view = m[2]["rests"]
                return kept.get(m[2]["bytes"]) if requests else early.handle(m[2])
        L = Lead(w, rules, fresh=fresh)
        stage(w, L, 19, hold=lambda m: asks(m, 3, "two"))
        assert shut(L, 4, "hand") and len(w.P[4].parts) == 2
        bare(w, L, ahead=ahead)
        return run(w, L, 300) if requests else seen
    return play(2, play(1, None))


def two_lists(rules):
    """No loss. The cheater proves late on the windows of 1, 2 and 3, with no tag for 4, and signs nothing. Ends on these windows are asked after those on 2, 3 and 4."""
    w = World(4, 1, [1])
    w.finish(w.all)
    w.signed = set()
    for j in w.all:
        w.P[j].final = False
    L = Lead(w, rules)
    def evil(j, q):
        if q["do"] == "prove" and q["check"][1] == (1, 2, 3):
            o = w.P[1].handle(dict(q, whole=True))
            return dict(o, tags={k: t for k, t in o["tags"].items() if k != 4})
        return dict(err=0) if q["do"] in ("one", "two") else None
    asked = lambda: any(k[0] == "ends" and k[1][1] == (2, 3, 4) for k in L.reqs)
    given = lambda: any(on[0] == "ends" and on[1][1] == (1, 2, 3) and {2, 3} <= v for on, v in L.vecs.items() if isinstance(on, tuple))
    hold = lambda m: asks(m, 1, "prove") and not asked() or m[0] == "reply" and m[2]["do"] == "ends" and m[2]["check"][1] == (2, 3, 4)
    assert stage(w, L, 60, hold=hold, evil=evil, until=given)
    return run(w, L, 300, evil=evil)


def old_hello(rules):
    """Stall 4, while a reply of party 4 with its old hello is delayed. This reply comes after the report and before the new hello."""
    w = World(4, 1, [1])
    w.finish(w.all)
    L = Lead(w, rules)
    hello = lambda m: m[0] == "reply" and m[1] == 4 and m[2]["do"] == "hello"
    stage(w, L, 9, hold=hello)
    w.P[4].restart(draw=True, named=False)
    assert w.mend(4)
    w.P[4].restart()
    w.P[3].restart(lose=True)
    stage(w, L, 4, hold=hello)
    w.net.sort(key=lambda m: not (hello(m) and m[3]["hello"] == 1))
    return run(w, L, 300)


def old_final(rules):
    """Party 3 draws anew. Its old final signature is repeated while the forwards for it are delayed."""
    w = World(4, 1, [1])
    w.finish(w.all)
    L = Lead(w, rules, old=True)
    stage(w, L, 9)
    w.P[3].restart(draw=True)
    stage(w, L, 9, hold=lambda m: m[0] == "ask" and m[2]["do"] == "forward")
    w.net.insert(0, ("reply", 3, dict(do="repair", stamp=0, bytes=None), dict(final=True)))
    return run(w, L, 300)


def at_random(seed, N, f, rules=ALL, move=False):
    """Random cheaters, delays, repeats, restarts, losses and draws, with repairs and views set by others. f + 1 honest parties hold a final state at each time, unless it is a resharing, which has no loss."""
    w, rnd, pick, until = World(N, f, range(1, f + 1) if seed % 2 else range(N - f + 1, N + 1), move), random.Random(seed), {}, {}
    w.rnd = rnd
    if move:
        for j in w.all:
            w.P[j].bytes, w.P[j].parts = rnd.random() < 0.5 or j <= (N + f) // 2 + 1, {k: 1 for k in w.all if k != j and rnd.random() < 0.6}
    else:
        w.finish(w.all)
        w.P[rnd.choice(w.good)].restart(lose=True, draw=rnd.random() < 0.5)
        w.net = []
    L = Lead(w, rules, old=not move and seed % 5 == 0)

    def evil(j, q):
        how, err, some = pick.setdefault((j, q["do"], q.get("view"), q.get("check"), q.get("to"), q.get("d")), (rnd.random(), rnd.choice([0, 0, 1, 2]), {k for k in w.all if rnd.random() < 0.5}))
        w.P[j].bytes = True
        o = w.P[j].handle(dict(q, whole=True, sigs=set(w.all), tags={i: {(w.P[j].key(i), on) for on in ("cubes", "key", "delta", ("ends", q.get("check")))} for i in w.all}))
        if how < 0.25 or q["do"] == "sign" and how < 0.7 or q["do"] == "forward":
            return None
        if q["do"] == "ends" and how > 0.8:
            return dict(complain=set(q["check"][1]) - q["sigs"] - {j})
        if "err" in o:
            return dict(err=err)
        if "nu" in o and (L.pts[()].get(j) or L.pts[q["view"][:1]].get(j)):
            o["nu"] = "zero" if q["view"] == ((), ()) and how < 0.8 else "false" if how > 0.9 else None
            if o["nu"] is None:
                return None
        return dict(o, tags={k: t for k, t in o["tags"].items() if k in some}) if "tags" in o else o

    def hold(m):
        slow = 60 if m[0] == "ask" and (m[2]["items"] or m[2]["do"] in ("forward", "deal")) else 8
        return w.t0 < until.setdefault(id(m), (m, w.t0 + rnd.choice([0, 1, 3, slow, slow])))[1]
    for w.t0 in range(rnd.choice([30, 60, 120])):
        stage(w, L, 1, hold=hold, evil=evil, echo=rnd, before=lambda m: "rests" in m[2] and rnd.random() < 0.8 and w.prime(m[1], dict(view=m[2]["rests"])))
        j, x = rnd.choice(w.good), rnd.random()
        if x < 0.01:
            L.restart()
        elif x < 0.05:
            w.P[j].restart()
        elif x < 0.15 and not move and sum(w.P[k].final for k in w.good if k != j) > f:
            w.P[j].restart(lose=True, draw=rnd.random() < 0.3, named=rnd.random() < 0.5)
        elif x < 0.5 and not move and not w.P[j].final:
            w.mend(j)
        elif x > 0.9:
            c = rnd.choice(sorted(w.bad))      # a cheater reports a restart, or changes its part with an honest party
            w.net.append(("report", c, dict(restart=True, commits=True, hello=None, final=False)))
            w.P[j].parts[c] = w.P[j].parts.get(c, 0) + (w.P[j].parts.get(c, 0) < 4)
    [w.P[k].restart() for k in w.good if not w.P[k].named]
    if not move and all(w.P[k].final for k in w.good):
        w.P[rnd.choice(w.good)].restart(lose=True)
    return run(w, L, 400, evil=evil if seed % 4 == 0 else lambda j, q: None, echo=rnd if seed % 3 == 0 else None) and not L.liars & set(w.good)


bad = 0
for name, play, rule in (("a part comes late in a resharing", late_part, "X1"), ("losses pass round", rotation, "X2"), ("parts are lost, on an opened key", lambda r: lost_parts(r, True), "X3"),
                         ("parts are lost, on a key in use", lambda r: lost_parts(r, False), "X3"), ("a draw is hidden, on a key in use", lambda r: hidden_draw(r, False), "X4"),
                         ("a draw is hidden, on an opened key", lambda r: hidden_draw(r, True), "X4"), ("a draw above a rejected attempt", lower_attempt, "X5"),
                         ("old replies come late", late_replies, "X6"), ("a party is asked ahead", asked_ahead, "X6")):
    with_, without = play(ALL), play(ALL - {rule})
    bad += not with_ or without
    print("%s %s: it ends under all rules, and does not without rule %s" % ("ok  " if with_ and not without else "FAIL", name, rule), flush=True)
for option in ("oldest", "count"):
    late, early = late_replies(ALL - {"X6"} | {option}), asked_ahead(ALL - {"X6"} | {option})
    bad += not late or early
    print("%s the option %s in place of X6: late replies end, and a party that is asked ahead does not" % ("ok  " if late and not early else "FAIL", option), flush=True)
for name, play, options in (("ends on two lists", two_lists, ("check", "kind")), ("an old hello comes late", old_hello, ("resend",)), ("an old final signature is repeated", old_final, ("unasked",))):
    good = play(ALL) and not any(play(ALL | {x}) for x in options)
    bad += not good
    print("%s %s: it ends under all rules, and does not under the option %s" % ("ok  " if good else "FAIL", name, " or ".join(options)), flush=True)
loose = ALL - {"X6"} | {"file"}
good = asked_ahead(loose) and not late_replies(loose) and asked_ahead(loose | {"oldest"}) and late_replies(loose | {"oldest"}) and old_hello(ALL | {"resend", "file"})
bad += not good
print("%s the option file in place of X6: a party that is asked ahead ends, and late replies end only beside oldest; beside resend, an old hello ends" % ("ok  " if good else "FAIL"), flush=True)
for N, f, move, k in ((4, 1, False, 200), (7, 2, False, 40), (4, 1, True, 100), (7, 2, True, 40)):
    won = sum(at_random(i, N, f, move=move) for i in range(k))
    bad += won != k
    print("%s %s among %d, random moves: %d of %d runs end, and name no honest party" % ("ok  " if won == k else "FAIL", "resharing" if move else "repair and part B", N, won, k), flush=True)
print("random moves among four with one rule dropped: " + ", ".join("%d of 100 end without %s" % (sum(at_random(i, 4, 1, ALL - {r}, r == "X1") for i in range(100)), r) for r in ("X1", "X2", "X3", "X4", "X6")))
print("random moves among four under all rules and one option: " + ", ".join("%d of 100 end under %s" % (sum(at_random(i, 4, 1, ALL | {x}) for i in range(100)), x) for x in ("check", "kind", "resend", "unasked")))
print("random moves among four with file in place of X6: %d of 100 end, and %d beside oldest" % tuple(sum(at_random(i, 4, 1, loose | x) for i in range(100)) for x in (set(), {"oldest"})))
sys.exit(bool(bad))
