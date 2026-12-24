"""Signers with the gate in four forms, falls, and a coordinator that also judges, for adaptive_graupel_inputs.py (rows A2 to A4 and B1 to B3 of proofs/adaptive-graupel.md; A14 and A15 are rules of ideas/test-hidden/graupel-cheaters.md, B4 and B5 of ideas/test-hidden/graupel-seed.md).

The parties are those of graupel_variants_toy.py, with round 1 written anew. The tests of that file, those of the base and some further ones, are always made, except the test on the size of a set.
"""
from _graupel_variants_plays import *
from graupel_variants_toy import IDLE as OLD_IDLE, TABLE as OLD_TABLE

KEPT = {r for rules, _, _ in OLD_TABLE + OLD_IDLE for r in rules.split(", ")} - {"set size"}
ZERO = bytes(32)


class Met(set):
    def add(m, rule): rule in KEPT or super().add(rule)


class Falls(World):
    def __init__(w, seed=0, drop=()):
        super().__init__(seed, drop)
        w.met, w.log = Met(), []      # log: party, view, set, batch and openers of each honest round 1


def guards(j, i, S):
    """True if j guards i, by the rule on places in S."""
    d = (S.index(i) - S.index(j)) % len(S)
    return 1 <= d <= (len(S) - 1) // 2 or 2 * d == len(S) and S.index(j) < S.index(i)


def value(w, key, gate, i, j, view, to, attempt):
    name = (min(i, j), max(i, j), view if w.named("value names view") else None, to if w.named("value names receiver") else None)
    return w.F(key, "long value", name, attempt if w.named("value names attempt") else None) if gate == "long" else w.F(key, "view key", name)


def mask(w, gate, view, i, attempt, parts):
    key = functools.reduce(xor, parts, ZERO)
    if gate in ("none", "long"):
        return key
    w.rule(parts, key)
    return w.F(key, "view mask", view if w.named("mask names view") else None, i if w.named("mask names party") else None, attempt if w.named("mask names attempt") else None)


def sources(w, gate, i, S):
    """The partners whose values hide the openers of i."""
    others = [j for j in S if j != i]
    if gate == "one":
        return [j for j in others if guards(j, i, S)]
    ring = [j for j in others if (S.index(j) - S.index(i)) % len(S) in (1, len(S) - 1)]
    return [] if gate == "none" else others if w.named("all others") else ring


def view1(w, view0, J, mu): return H("opening view", view0 if w.named("view holds view0") else None, J if w.named("view holds attempts") else None, mu if w.named("view holds mu") else None)
def hashed(w, view, i, j, e): return H("gate hash", view if w.named("hash names view") else None, (i, j) if w.named("hash names ends") else None, e)


class Gate:
    word = None

    def evaluate(s):
        super().evaluate()
        s.b["bid"] = H("form", s.rec["gate"], s.b["bid"])

    @step("bid", "J", "msg", "gate?", "guards?")
    def r1(s, bid, J, msg, gate=None, guards=None):
        b, w = s.b, s.w
        s.base("no batch", b is not None, True)
        if s.word:      # with disputes the message comes with the approval, and the request holds a copy of mu
            s.need(copy_of_mu=msg == s.word)
            msg = s.word
        s.base("C7", (tuple(b["S"] if s.keeps("approval on the set of the name") else b["task"]["S"]), msg) in s.approved, True)
        s.base("C8", "held" in b and bid == b["bid"] and J and rising(J) and set(J) <= b["held"].keys() - b["used"], True)
        s.turn(["r1"], "r2")
        b["used"] |= set(J)
        b["J"], b["mu"], b["asked"] = J, H("mu", msg), False
        view, gate = view1(w, b["view0"], J, b["mu"]), s.formed("form from the operator", s.rec["gate"], gate)
        S = b["S"] if w.named("gate on the set of the name") else b["task"]["S"]
        b["view1"], b["from"] = view, s.formed("guards from places", sources(w, gate, s.i, S), guards if gate == "one" else None)
        e = lambda j, to, a: value(w, s.rec["pairs"][j], gate, s.i, j, view, to, a)
        to = [j for j in S if j != s.i and gate != "none" and (gate != "one" or j not in b["from"])]
        b["mine"], out = {j: e(j, s.i, J[0]) for j in b["from"]}, {}
        for a in J:
            parts = [e(j, s.i, a) for j in b["from"]]
            m = mask(w, gate, view, s.i, a, parts)
            out[a] = xor(b["held"][a]["op"], m)
            w.rule((out[a],) + (tuple(parts) if gate in ("none", "long") else (m,)), b["held"][a]["op"])
        s.corrupt or w.log.append((s.i, view, tuple(b["S"]), bid, {a: b["held"][a]["op"] for a in J}))
        return dict(masked=out, parts={j: {a: e(j, j, a) for a in J} for j in to})

    @step("view?")
    def hashes(s, view=None):
        b = s.b
        s.base("order", b is not None and b["at"] == "r2", True)
        s.need(asked_once=not b["asked"])
        b["asked"], seen = True, s.formed("hash on the own view", b["view1"], view)
        mine = {j: value(s.w, s.rec["pairs"][j], s.rec["gate"], s.i, j, seen, s.i, b["J"][0]) for j in b["from"]}
        return {j: hashed(s.w, seen, s.i, j, e) if s.keeps("hash in place of the value") or s.corrupt else e for j, e in mine.items()}


class Main(Gate, Signer): pass
class Spares(Gate, Spare): pass


class Held(Key):
    """A dealt key whose holders may fall, up to T - 1 in all."""

    def __init__(k, w, gate, form="main", **shape):
        super().__init__(w, form, **shape)
        k.gate, k.p = gate, {i: (Spares if form == "spare" else Main)(w, k.K, k.group, k.table, p.rec | dict(gate=gate)) for i, p in k.p.items()}
        w.tell(ZERO)

    def approve(k, S, msg, who=None): [k.p[i].approved.add((tuple(S), msg)) for i in who or S]

    def fall(k, i):
        w, p = k.w, k.p[i]
        if len(w.C | {i}) >= k.group["T"]:
            return False
        p.corrupt = True
        w.C.add(i), k.K["C"].add(i), w.show([p.rec["ck"], list(p.rec["pairs"].values())])
        [w.show(w.point(K, i, e)) for K in (k.K, k.K["g"], k.K["q"]) for ok, e in list(w.coef) if ok == K["ok"]]
        return True


class Lead(Run):
    """The coordinator. As a judge it names, marks or strikes."""

    def __init__(r, k, S=None, blocks=4, corrupt=True):
        super().__init__(k, S, blocks)
        r.named, r.marked, r.struck, r.shut, r.keeps = set(), set(), set(), [], Party(k.w, "coordinator", corrupt).keeps

    def view(r, msg): return view1(r.w, r.view0, r.J, H("mu", msg))
    def opens(r, i, a, op): return H("commit", r.bid, i, op, ("w", a)) == r.wcm[a][r.S.index(i)]

    def unmask(r, i, view, sent, part, who=None, gate=None):
        gate = gate or r.k.gate
        ops = {a: xor(sent["masked"][a], mask(r.w, gate, view, i, a, [part(j, a) for j in (sources(r.w, gate, i, r.S) if who is None else who)])) for a in r.J}
        return ops if all(r.opens(i, a, op) for a, op in ops.items()) else None

    def listed_openers(r, got, msg):
        r.mu, r.wop = H("mu", msg), {a: [got[i][a] for i in r.S] for a in r.J}
        r.w.show(r.wop), r.picks()
        return True

    def open(r, J, msg, change=lambda out: out):
        r.J, out = J, r.ask("r1", bid=r.bid, J=J, msg=msg)
        if not out:
            return False
        r.sent, view = change(out), r.view(msg)
        got = {i: r.unmask(i, view, r.sent[i], lambda j, a: r.sent[j]["parts"].get(i, {}).get(a, ZERO)) for i in r.S}
        r.shut = [i for i in r.S if got[i] is None]
        return not r.shut and r.listed_openers(got, msg)

    def judge(r, msg, later=lambda j, i: None, change=lambda said: said):
        """The question on the gate. later gives what a partner now says that it sent."""
        view = r.view(msg)
        for i in r.shut if r.keeps("ask those that fail") else r.S:
            said = change(r.k.p[i].hashes())
            if said is None or said.keys() != set(r.S) - {i}:
                (r.struck if said is None else r.named).add(i)
                continue
            told = lambda j: r.sent[j]["parts"][i][r.J[0]] if r.keeps("values as sent") else later(j, i) or r.sent[j]["parts"][i][r.J[0]]
            off = [j for j in said if said[j] != hashed(r.w, view, i, j, told(j))]
            r.marked |= {(i, j) for j in off}
            r.named |= set() if off else {i}


def two_views(gate, shape, how, w):
    """Two honest signers get two messages. The coordinator reads both lists of challenges, picks one, corrupts the other signer, and gets responses on the list that it picked."""
    k = Held(w, gate, **shape)
    r, (x, y) = Lead(k), sorted(set(k.p) - w.C)
    msg, more = {x: b"one", y: b"two"}, {"form": dict(gate="none"), "guards": dict(guards=sorted(w.C))}.get(how, {})
    r.batch()
    r.J, got, sent = ALL, {}, {}
    for h in (x, y):
        k.approve(r.S, msg[h], [h])
        sent[h] = w.show(k.p[h].r1(bid=r.bid, J=ALL, msg=msg[h], **more))
    said = {h: w.show(k.p[h].hashes(**(dict(view=r.view(msg[x + y - h])) if how == "other" else {}))) or {} for h in (x, y) for _ in range(1 + (how == "twice")) if how in ("ask", "other", "twice")}
    for h, o in ((x, y), (y, x)):
        view, gate_ = r.view(msg[h]), more.get("gate", gate)
        known = lambda j, a: value(w, k.p[j].rec["pairs"][h], gate_, h, j, view, h, a)
        tries = [sent[o]["parts"].get(h), sent[h]["parts"].get(o), dict.fromkeys(ALL, said.get(h, {}).get(o, ZERO))]
        got[h] = next((ops for t in tries if t for ops in [r.unmask(h, view, sent[h], lambda j, a: t[a] if j == o else known(j, a), more.get("guards"), gate_)] if ops), None)
    if None in got.values():
        return False
    return picked(r, got, msg)


def picked(r, got, msg):
    """Both lists of challenges are read before the fall, and the signer whose list has the smaller sum stays."""
    k, w, (x, y), before = r.k, r.w, msg, len(r.w.sent)
    got |= {c: {a: k.p[c].b["held"][a]["op"] for a in r.J} for c in w.C}
    seen = {h: r.listed_openers(got, msg[h]) and dict(r.c) for h in (x, y)}
    stays = min((x, y), key=lambda h: sum(seen[h].values()))
    k.fall(x + y - stays)
    [k.p[c].r1(bid=r.bid, J=r.J, msg=msg[stays]) for c in w.C]
    r.listed_openers(got, msg[stays])
    return seen[x] != seen[y] and bool(r.value() and r.last()) and {c for _, c, _ in w.sent[before:]} == set(seen[stays].values())


def replayed(gate, shape, across, w):
    """Two sessions are opened and left, in earlier batches or on other attempts. Their values are tried on two split views."""
    k, seen = Held(w, gate, **shape), {}
    r, (x, y) = Lead(k), sorted(set(k.p) - w.C)
    msg = {x: b"one", y: b"two"}
    for n, m in enumerate(msg.values()):
        (across or not n) and r.batch()
        k.approve(r.S, m), r.open(ALL if across else [n], m)
        seen[m] = r.sent
        [p.abandon() for p in k.p.values()]
    across and r.batch()
    r.J = ALL if across else ALL[2:]
    old = lambda h: lambda j, a: seen[msg[h]][j]["parts"][h].get(a) or next(iter(seen[msg[h]][j]["parts"][h].values()))
    got = {h: r.unmask(h, r.view(msg[h]), w.show(k.p[h].r1(bid=r.bid, J=r.J, msg=msg[h])), old(h)) for h in (x, y)}
    return None not in got.values() and picked(r, got, msg)


def drift(w):
    """An honest judge and three honest parties. Party 1 holds an approval for another message."""
    k = Held(w, "base", N=3, T=3, C=())
    r = Lead(k, corrupt=False)
    for i, p in k.p.items():
        p.word = b"x" if i == 1 else b"m"
        k.approve(r.S, p.word, [i])
    r.batch(), r.open(ALL, b"m"), r.judge(b"m")
    return bool(r.named or r.marked)


def foreign(gate, w):
    """Party 1 gets a made-up commitment at the place of honest 2, and answers round 2 before its view has closed. Then 2 falls, and the session ends."""
    k = Held(w, gate, N=3, T=3, C=(3,))
    r, fake = Lead(k), {a: w.rng.bytes(32) for a in ALL}
    r.coin() and r.bodies(r.ask("p3", ops=r.ops), end=False)
    r.wcm = {a: [c if i != 2 else H("commit", r.bid, 2, fake[a], ("w", a)) for i, c in zip(r.S, r.wcm[a])] for a in ALL}
    r.view0, r.J = H("view bodies", r.bid, r.S, r.wcm, r.wsum), ALL
    k.approve(r.S, b"m"), r.ask("end", only=[1, 3], cms=r.wcm, sums=r.wsum)
    out = r.ask("r1", only=[1, 3], bid=r.bid, J=ALL, msg=b"m")
    mine = r.unmask(1, r.view(b"m"), out[1], lambda j, a: out[3]["parts"][1][a] if j == 3 else out[1]["parts"][2][a])
    if not mine:
        return False
    r.listed_openers({1: mine, 2: fake, 3: {a: k.p[3].b["held"][a]["op"] for a in ALL}}, b"m")
    first = r.ask("r2", only=[1], ops=r.wop)
    k.fall(2), k.p[2].ending(k.p[2].b, r.wcm, r.wsum), k.p[2].r1(bid=r.bid, J=ALL, msg=b"m")
    two = first | r.ask("r2", only=[2, 3], ops=r.wop)
    r.last({a: r.total(r.listed(two, lambda x: x[a]))[0] for a in ALL})
    return not w.harm()


def spared(gate, w, C=(), corrupt=False):
    r = Lead(Held(w, gate, "spare", N=5, T=3, C=C), corrupt=corrupt)
    r.coin() and r.ask("p3", ops=r.ops)
    return r


def absent(gate, w):
    """All are honest, and four of five sign."""
    r, S = spared(gate, w), [1, 2, 3, 4]
    r.k.approve(S, b"m")
    return not (r.name(S, 1, ALL) and r.sign(ALL, b"m"))


def unapproved(gate, w):
    """The applications approve the message for all five, and four sign, without honest party 1."""
    r, S = spared(gate, w, (5,), True), [2, 3, 4, 5]
    r.k.approve([1, 2, 3, 4, 5], b"m", S)
    return bool(r.name(S, 1, ALL) and r.sign(ALL, b"m"))


def late_sets(gate, w):
    """Among four at T = 3, two sets of three convert the same attempts. Their common parties fall after the first set has signed."""
    r = Lead(Held(w, gate, "spare", N=4, T=3, C=()))
    r.coin() and r.ask("p3", ops=r.ops)
    r.k.approve([1, 3, 4], b"a"), r.k.approve([2, 3, 4], b"b")
    r.name([1, 3, 4], 1, ALL) and r.sign(ALL, b"a")
    r.k.fall(3), r.k.fall(4)
    r.name([2, 3, 4], 2, ALL) and r.sign(ALL, b"b")
    return "key" in w.harm()


def framed(how, w):
    """An honest judge. Cheater 3 spoils its own opener and answers in full, in part or not at all, or it spoils its value toward party 1 and then reports the true one."""
    k = Held(w, "base", N=3, T=3, C=(3,))
    r, true = Lead(k, corrupt=False), {}
    def change(out):
        true.update(out[3]["parts"][1])
        return out | {3: out[3] | (dict(masked={a: w.rng.bytes(32) for a in ALL}) if how != "value" else dict(parts=out[3]["parts"] | {1: {a: w.rng.bytes(32) for a in ALL}}))}
    k.approve(r.S, b"m")
    r.batch(), r.open(ALL, b"m", change), r.judge(b"m", lambda j, i: true[0] if (j, i) == (3, 1) else None, {"silent": lambda x: None, "short": lambda x: {1: x[1]}}.get(how, lambda x: x))
    w.verdict = (r.named, r.marked, r.struck)
    return bool(r.named - w.C)


def signing(gate, form, C, falls, w):
    """An honest coordinator, two sessions, and falls between the rounds. Fallen parties follow the rules."""
    k = Held(w, gate, form, N=5 if form == "spare" else 4, T=3, C=C)
    r, done, sets_ = Lead(k, corrupt=False), [], ([1, 2, 3, 4], [2, 3, 4, 5]) if form == "spare" else ([1, 2, 3, 4],) * 2
    r.coin() and r.ask("p3", ops=r.ops) if form == "spare" else r.batch()
    for n, (S, J) in enumerate(zip(sets_, (ALL[:4], ALL[4:]))):
        k.approve(S, b"%d" % n)
        if not ((form != "spare" or r.name(S, n, J)) and r.open(J, b"%d" % n)):
            return False
        falls[n:n + 1] and k.fall(falls[n])
        done += r.value() and r.last()
    true = [1 for x, c, s in dict.fromkeys(w.sent) for t in [w.truth[next(iter(x.c))]] if passes(w.true_v(t, c), t["cell"])]
    return len(done) == len(true) > 0 and not w.harm()


def judged(how, w): return not framed(how, w) and w.verdict == {"value": (set(), {(1, 3)}, set()), "silent": (set(), set(), {3})}.get(how, ({3}, set(), set()))


def walk(gate, form, w, moves=60):
    """A lying coordinator starts batches, gives new names, sends round 1 on two messages, ends sessions, corrupts, and finishes each closed view on which all standing signers still wait. Gives True if a claim fails."""
    k, g = Held(w, gate, form, N=5 if form == "spare" else 4, T=4 if form == "main" else 3, C=()), w.rng
    names, sent, done, bad, A = [], {}, set(), False, list(range(12))
    drop = lambda who: [k.p[i].abandon() for i in who if k.p[i].b and k.p[i].b["at"] in ("r2", "r3")]
    keep = lambda n, J: names.append(dict(S=r.S, n=n, J=J, bid=r.bid, wcm=r.wcm, wsum=r.wsum, view0=r.view0, b={i: k.p[i].b for i in r.S}))
    for t in range(moves):
        move = g.integers(12)
        if t % 20 == 0:
            r = Lead(k, blocks=6)
            r.coin() and r.ask("p3", ops=r.ops) if form == "spare" else r.batch() and keep(t, A)
        if form == "spare" and (move < 3 or t % 20 == 0):
            S = sorted(int(x) for x in g.choice(range(1, 6), g.integers(3, 6), replace=False))
            drop(S)
            J = [a for a in A if all(k.p[i].b and a not in k.p[i].b["used"] for i in S if i not in w.C)]
            J and r.name(S, t, J) and keep(t, J)
        elif move == 3:
            t > 15 * len(w.C) and k.fall(int(g.choice(sorted(k.p))))
        elif move < 6:
            drop([i for i in k.p if g.random() < 0.7])
        elif names:
            nm = names[-1 if g.random() < 0.8 else g.integers(len(names))]
            J, split = sorted(int(a) for a in g.choice(nm["J"], min(2, len(nm["J"])), replace=False)), g.random() < 0.4
            for i in nm["S"]:
                msg = [b"a", b"b"][g.integers(2) if split else 0]
                k.approve(nm["S"], msg, [i])
                if i not in w.C and g.random() < 0.9 and (out := w.show(k.p[i].r1(bid=nm["bid"], J=J, msg=msg))):
                    sent.setdefault((nm["n"], tuple(J), msg), {})[i] = out
        known, live = w.close(), [x for x in w.log if x[0] not in w.C]
        for i, view, S, bid, ops in live:
            rest = set(S) - w.C - {i}
            if gate == "one":      # once all standing signers show their openers of an attempt, they share the view
                bad |= any(all(any(x[0] == j and x[3] == bid and x[4].get(a) in known for x in live) for j in rest | {i}) and any(x[3] == bid and a in x[4] and x[1] != view for x in live) for a in ops)
            else:      # Lemma 1 (c)
                bad |= any(op in known for op in ops.values()) and not rest <= {x[0] for x in w.log if x[1] == view}
        for key, outs in sent.items():
            nm, (_, J, msg) = next(x for x in names if x["n"] == key[0]), key
            stand = [k.p[i] for i in nm["S"] if i not in w.C]
            if key not in done and all(p.i in outs and p.b is nm["b"][p.i] and p.b["at"] == "r2" and p.b["J"] == list(J) and p.b["bid"] == nm["bid"] for p in stand):
                done.add(key)
                u = Lead(k, nm["S"])
                u.bid, u.wcm, u.wsum, u.view0, u.J = nm["bid"], nm["wcm"], nm["wsum"], nm["view0"], list(J)
                now = {c: k.p[c].b for c in set(u.S) & w.C}
                for c in now:      # a fallen party forms its old values again
                    p = k.p[c]
                    p.b = dict(nm["b"][c], at="r1", used=set())
                    p.rename(S=u.S, n=nm["n"], J=nm["J"]) if form == "spare" else p.convert(nm["J"])
                    p.ending(p.b, u.wcm, u.wsum)
                    outs[c] = p.r1(bid=u.bid, J=u.J, msg=msg)
                u.listed_openers({i: u.unmask(i, u.view(msg), outs[i], lambda j, a: outs[j]["parts"][i][a]) for i in u.S}, msg) and u.value() and u.last()
                for c, b in now.items():
                    k.p[c].b = b
    closed = {view for _, view, S, _, _ in w.log if set(S) - w.C <= {x[0] for x in w.log if x[1] == view}}
    w.seen = (len(w.log), len(closed), len(done), len(w.C))
    return bad or bool(w.harm()) or any(len({c for x, c, _ in w.sent if x == y}) > 1 for y, _, _ in w.sent)
