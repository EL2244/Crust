"""Plays on Table A of proofs/seed-engine-dealt.md and of proofs/wedge-dealing.md. Each gives True if the move worked."""
from itertools import combinations

from _dealt_inputs_keys import Dealer, Publisher, name_of
from _dealt_inputs_lead import Scene
from _dealt_inputs_values import P, V, at
from _inputs_kit import xor

ITEM = dict(kind="item", n=1, mode="sum")


def key(s): return s.net.reads(s.secret["s2"]) > 0


def signs(s, prog=ITEM, **k):
    """A batch and one opening, and then the question whether the key shows."""
    if s.batch(s.kid, k.pop("setup", None) or s.name, prog, **k):
        s.sign(0, "m")
    return key(s)


def scene(n, **k):
    s = Scene(n, **k)
    return s if s.ready() else None


def bend(s, fix=None):
    """Corrupt parties list points of Z that make the product hold on the honest points, under their own MACs."""
    def said(r, j, m):
        if r == s.pl.last + 2 and j in s.C and "points" in m:
            b = s.b[j]
            seen = {i: [x.n for x in s.b[i]["last"]] for i in s.b}
            good = [i for i in s.b if i not in s.C]
            free = lambda k, v0: at(j + 1, {-1: v0, **{i: seen[i][k] for i in good}}) % P
            pts = [free(0, 1), free(1, 1), free(2, 1)]
            return dict(m, points=pts, mac=s.all[j].macs(b, *s.all[j].label("list", 2, b["g"][-1]), words=lambda v: pts))
        return m
    return said


def wrong(s, out, name="top.0"):
    """All honest targets pass, and the kept product is false."""
    val = lambda x: s.value({j: s.all[j].wire(s.b[j], x) for j in sorted(s.b, key=lambda j: j in s.C)}).n
    d, good = s.pl.dealers, [j for j in s.b if j not in s.C]
    return good and all(j in out for j in good) and val(name) != val("b.%d.0" % d[0]) * val("b.%d.0" % d[-1]) % P


def twice(n):
    s = Scene(n, C=(2,))
    pr = dict(s.pr, holders=s.pr["holders"][:3] + s.pr["holders"][2:3])
    if not all([s.P[j].take(pr) for j in (0, 1)]):
        return False
    s.secret, _ = Dealer(n, "true").key(pr, None, (2, 3))
    return key(s)


def few(N, preps):
    def play(n):
        s = scene(n, N=N, f=2, C=(N - 2, N - 1))
        return s and wrong(s, s.batch(s.kid, s.name, ITEM, preps=preps, said=bend(s)))
    return play


def simple(prog=ITEM, ask=None, **k):
    def play(n):
        s = scene(n, **k)
        return s and signs(s, prog, **(ask or {}))
    return play


def two_open(n):
    s = scene(n, C=(1,), levels=False)
    if not s:
        return False
    s.batch(s.kid, s.name, dict(ITEM, n=2, square=0))
    s.sign(0, "m"), s.sign(1, "m")
    return key(s)


def stalls(prog=ITEM, **k):
    def play(n):
        s = scene(n, forms=False, **k)
        return s and not s.batch(s.kid, s.name, prog)
    return play


def inside(n):
    s = scene(n, C=(1,), maker="inside")
    if not s:
        return False
    s.batch(s.kid, s.name, dict(ITEM, mode="set"), until=3)
    return n.reads(s.all[0].of_set(s.b[0], 0)) > 0


def group_key(N):
    def play(n):
        for c in range(N):
            s = Scene(n, N=N, g=3, C=(c,))
            name = s.supply()
            if name and any(k in n.close() for j in s.good for G, k in s.P[j].setups[name]["keys"].items() if c not in G):
                return True
    return play


def posing(s, name, shelf):
    """Strangers stand at the numbers 1 to 3 toward holder 0, and read its point of the key from one opening."""
    fake = dict(pr=s.pr, points={k: V() for k in s.P[0].keys[s.kid]["points"]}, tag=V(), public=None, origin=None)
    for j, x in enumerate(s.all[4:7], 1):
        x.pk, x.keys[s.kid] = s.pr["holders"][j] if shelf else x.pk, fake
    s.admit(s.kid, name, getattr(s, "origin", "own"))
    s.all, s.C = [s.P[0]] + s.all[4:7], (1, 2, 3)
    return signs(s, setup=name)


def other_run(g, told, allowed=True):
    """Holder 0 also has a run with three strangers, which its caller has set for another key or not at all."""
    def play(n):
        s = scene(n, g=g, C=(3,), extra=3)
        who = [s.P[0]] + s.all[4:7]
        keys = tuple(p.pk for p in who)
        s.P[0].lists += [keys] * allowed
        run = s.run(who)
        if not run:
            return False
        if g == 2:
            return posing(s, run, False)
        for j, x in enumerate(who[1:], 1):
            x.pk = s.pr["holders"][j] if told == "holders" else x.pk
            x.pick = lambda pr: 0
        name = s.setup(run, who)
        return name and posing(s, name, False)
    return play


def longer_run(n):
    """The run lists two parties more than the key, and the request names them as preparers."""
    s = Scene(n, C=(3,), extra=2)
    for p in s.all:
        p.lists.append(tuple(x.pk for x in s.all))
    s.name = s.run(s.all)
    s.kid = s.dealt(s.name)
    for x in s.all[4:]:
        x.keys[s.kid] = dict(s.P[3].keys[s.kid], points={k: V() for k in s.P[3].keys[s.kid]["points"]})
    return signs(s, preps=[0, 4, 5])


def other_size(n):
    s = Scene(n, N=5, g=3, C=(4,))
    s.name = s.setup(s.run(), g=4)
    s.kid = s.name and s.dealt(s.name)
    return s.kid and signs(s)


def larger(dealt, preps=(0, 1, 2, 4)):
    """A set-up or a deal on groups of four among five holders, and a request that names this size on four preparers, or on all. No key is missing."""
    def play(n):
        s, d = Scene(n, N=5, g=3, C=(4,)), Dealer(n, "true groups")
        s.name = dealt_by(s, d, g=4) if dealt else s.setup(s.run(), g=4)
        s.kid = s.name and s.dealt(s.name, d.id if dealt else "own")
        return s.kid and signs(s, g=4, preps=preps)
    return play


def other_rules(n):
    s = Scene(n, g=3, C=(3,))
    s.name = s.setup(s.run(), pr=dict(s.pr, member=False))
    s.kid = s.name and s.dealt(s.name)
    return s.kid and signs(s)


def no_groups(n):
    s = Scene(n, g=3, two=True, C=(3,))
    s.name = s.run()
    s.kid = s.dealt(s.name)
    return signs(s, g=3)


def two_on_groups(n):
    s = scene(n, g=3, C=(3,))
    return signs(s, g=2)


def unequal(reflect):
    """The network shifts one padded key, and hands back the MACs as they came or each party's own."""
    def play(n):
        s = Scene(n, g=3)
        def mend(step, j, m):
            if step == "keys" and j == 2:
                return {G: xor(x, bytes([1] * 32)) for G, x in m.items()}
            if step == "macs" and reflect:
                return s.echo[j]
            return m
        s.setup(s.run(), mend=mend)
        held = [p.setups[x]["keys"] for p, x in zip(s.P, s.names) if x]
        return any(a[G] != b[G] for a, b in combinations(held, 2) for G in a.keys() & b.keys())
    return play


def crossed(how):
    """Maker and next holder of a group are corrupt. Its two honest members echo two keys, and then each takes the key of the other: in a second reply, or after the run has ended, in a second join on the old salts."""
    def play(n):
        s, G, D = Scene(n, N=6, f=2, g=4, C=(0, 1)), (0, 1, 2, 5), bytes([1] * 32)
        run = s.run()
        for p in s.P:
            p.named[run] = "own"
        req = dict(pr=s.pr, holders=s.pr["holders"], f=2, g=4, run=run, salts=[p.setup_salt(pr=s.pr, run=run) for p in s.P])
        a = [p.setup_join(**req) for p in s.P]
        sent = lambda j, bad: {K: xor(x, D) if K == G and j == bad else x for m in a for (K, v), x in m["sent"].items() if v == j}
        echo = [p.setup_keys(sent=sent(j, 5)) for j, p in enumerate(s.P)]
        for j in (2, 5):
            if how != "reply":
                s.P[j].setup_store(macs={})
                if how == "new salt":
                    s.P[j].setup_salt(pr=s.pr, run=run)
                s.P[j].setup_join(**req)
            s.P[j].setup_keys(sent=sent(j, 2))
        for c in s.C:
            o = s.P[c].joined
            echo[c][2] = s.P[c].both(dict(o, keys={**o["keys"], G: xor(o["keys"][G], D)}), c, 2)
        names = {j: s.P[j].setup_store(macs={l: m[j] for l, m in enumerate(echo) if l != j}) for j in s.good}
        return all(names.values()) and s.P[2].setups[names[2]]["keys"][G] != s.P[5].setups[names[5]]["keys"][G]
    return play


def run_again(n):
    """A run for pair keys is asked for again on its old salts."""
    s = Scene(n, g=3, C=(3,))
    keys = tuple(p.pk for p in s.P)
    salts = [p.run_salt(members=keys) for p in s.P]
    run = [[p.run(members=keys, salts=salts) for p in s.P] for _ in range(2)][0][0]
    s.name = s.setup(run)
    s.kid = s.dealt(s.name)
    return signs(s)


def setup_short(n):
    """No padded keys."""
    s = Scene(n, g=3, C=(3,))
    s.name = s.setup(s.run(), mend=lambda step, j, m: {} if step == "keys" else m)
    s.kid = s.name and s.dealt(s.name)
    return s.kid and signs(s)


def setup_split(field):
    """Two halves of the holders get requests that differ in f, in g or in the run."""
    def play(n):
        s = Scene(n, N=5, g=3, C=(4,))
        a, b = s.run(), s.run()
        s.name = s.setup(a, mend=lambda step, j, m: dict(m, **{field: dict(f=2, g=4, run=b)[field]}) if step == "join" and j < 2 else m)
        s.kid = s.name and s.dealt(s.name)
        return s.kid and signs(s)
    return play


def false_deal(how):
    """A second dealer, which the adversary holds, gives holder 0 keys under the name of a true set-up."""
    def play(n):
        s = Scene(n, g=3, C=(3,), extra=3)
        true, evil = Dealer(n, "true groups"), Dealer(n, "other", True)
        name, good = true.setup(s.pr)
        _, bad = evil.setup(s.pr, good[0]["salt"])
        bad = [dict(m, name=name, dealer=true.id) for m in bad]
        order = (good[0], bad[0]) if how == "after" else (bad[0], good[0])
        took = [s.P[0].take_setup(**m) for m in order]
        if how == "shut out":
            return took[1] is None
        s.origin, s.kid = true.id, s.dealt(name, true.id)
        for j, x in enumerate(s.all[4:7], 1):
            x.pk = s.pr["holders"][j]
            x.setups[name] = dict(name=name, holders=s.pr["holders"], f=1, g=3, pair=bad[j]["pair"], keys=bad[j]["keys"], origin=true.id)
        return name in s.P[0].setups and posing(s, name, True)
    return play


def dealt_by(s, d, **terms):
    name, strings = d.setup(dict(s.pr, **terms))
    for p, m in zip(s.P, strings):
        p.take_setup(**dict(m, pr=s.pr))
        if p.corrupt:
            s.net.tell(*m["pair"].values(), *m["keys"].values())
    return name


def not_admitted(n):
    s = scene(n, g=3)
    return signs(s, setup=dealt_by(s, Dealer(n, "other", True)))


def pairs_of(s, d):
    """Pair keys that a dealer gives to the same holders, for another key."""
    other = dict(s.pr, g=2, prog="other")
    name, strings = d.setup(other)
    for p, m in zip(s.P, strings):
        p.take(other)
        p.take_setup(**m)
    return name


def dealt_run(truly):
    """Nobody but a dealer of another key is corrupt, and an own set-up is made on its pair keys. The callers name this run with its true origin or as their own, and then admit the set-up as one on an own run."""
    def play(n):
        s, evil = Scene(n, g=3), Dealer(n, "other", True)
        s.name = s.setup(pairs_of(s, evil), origin=evil.id if truly else "own")
        s.kid = s.name and s.dealt(s.name)
        return s.kid and signs(s)
    return play


def dealt_terms(n):
    s, d = Scene(n, N=5, g=3, C=(4,)), Dealer(n, "true groups")
    s.name = dealt_by(s, d, g=4)
    s.kid = s.dealt(s.name, d.id)
    return signs(s)


def planted(n):
    """A dealer of another key gives holder 0 known points under a copied name, and comes first."""
    s = Scene(n, C=(3,))
    s.name, true, evil = s.supply(), Dealer(n, "true"), Dealer(n, "other", True)
    s.secret, good = true.key(s.pr, s.name, s.C)
    s.kid, bad = s.secret["kid"], evil.key(s.pr, s.name)[1][0]
    for j, p in enumerate(s.P):
        p.dealers += [true.id, evil.id]
        if j == 0:
            p.take_key(**dict(bad, kid=s.kid, public=good[0]["public"], salt=good[0]["salt"]))
        p.take_key(**good[j])
    s.admit(s.kid, s.name)
    return signs(s)


def published(how):
    """A key goes out that the adversary reads or that a holder lacks."""
    def play(n):
        s = Scene(n, N=5, f=1, g=3, C=(3, 4) if how == "profile" else (4,))
        pub = Publisher(n, dict(s.pr, f=2) if how == "profile" else s.pr, "own", "own")
        evil = Dealer(n, "other", True)
        lacks = lambda out: any(all(k["public"] != out for k in s.P[j].keys.values()) for j in s.good)
        if how in ("dealer", "named"):
            for p in s.P if how == "named" else ():
                p.dealers.append(evil.id)
            name = s.supply()
            s.secret, strings = evil.key(s.pr, name)
            kids = [p.take_key(**m) for p, m in zip(s.P, strings)]
            s.admit(s.secret["kid"], name)
            return None not in kids and pub.publish(reports=[p.report(kid=k) for p, k in zip(s.P, kids)]) is not None and key(s)
        name = dealt_by(s, evil) if how == "groups" else s.setup(pairs_of(s, evil), origin=evil.id) if how == "run" else s.supply()
        use, origin, run = name_of(s.pr), evil.id if how == "groups" else "own", evil.id if how == "run" else None
        s.admit(use, name, origin, run=run)
        if how in ("one", "part"):
            out = s.batch(use, name, dict(kind="key"), **(dict(preps=[0, 1, 2, 4]) if how == "part" else dict(mend=lambda r, v, m, got: None if r == s.pl.last + 2 and v == 1 else m)))
            gone = out and pub.publish(reports=[s.P[j].report(kid=k) for j, k in out.items()])
            return bool(gone) and lacks(gone)
        cut = lambda r, v, m, got: None if how == "two" and r == s.pl.last + 2 and v == 1 else m
        kids = [s.batch(use, name, dict(kind="key"), **k).get(0) for k in ({}, dict(mend=cut))]
        for k in kids:
            s.admit(k, name, origin, run=run)
        out = pub.publish(reports=[p.report(kid=kids[how == "two" and j == 0]) for j, p in enumerate(s.P)])
        return out is not None and (lacks(out) if how == "two" else n.reads(s.lasting(kids[0])) > 0)
    return play


def tag_key(n):
    s = scene(n, C=(3,))
    return n.reads(s.secret["K0"]) > 0


def reload(n):
    s = scene(n, C=(3,))
    s.batch(s.kid, s.name, ITEM)
    s.sign(0, "m")
    for p in s.P:
        p.restart()
    s.sign(0, "another")
    return key(s)


def other_program(n):
    s = scene(n, C=(3,))
    s.batch(s.kid, s.name, dict(kind="key"))
    return key(s)


SET = dict(ITEM, mode="set")
ROWS = [("holders twice", "A, no key at two places: the key", [twice]),
        ("majority, enough", "A, 2f + 1 holders, with the test on preparers: a false product passes", [few(4, None)]),
        ("group size, g bound", "A, the bound on g, with that of the request: the key", [simple(g=4, C=(3,))]),
        ("subtract rule", "A, the parties that subtract: honest runs fail", [stalls(sub="short"), stalls(sub="dealer")]),
        ("maker outside", "A, a maker outside its set: the value of a set that holds all cheaters", [inside]),
        ("set size", "A, sets of f holders: honest runs fail", [stalls(SET, N=5, size=2)]),
        ("forms", "A, no check without levels, read as a bare list of degree 2f, on one item, on two that both open, and among seven beside a square: the key",
         [simple(dict(ITEM, square=0), C=(1,), levels=False), two_open, simple(N=7, f=2, C=(1, 2), levels=False)]),
        ("members", "A, maker and next holder in the group: the key", [simple(g=3, C=(3,), member=False)]),
        ("run list, admitted list, setup of key", "A, lists of a run, at its start, at admission and at the salt: the key", [other_run(2, "", False)]),
        ("admitted list, setup of key", "A, the run of another committee: the key", [other_run(2, "")]),
        ("run lists holders", "A, a set-up on a run with these holders: the key", [other_run(3, "holders")]),
        ("setup holders, admitted list, setup of key", "A, the holders of a set-up, at three steps: the key", [other_run(3, "")]),
        ("holders only", "A, no other party of the run is a target: the key", [longer_run]),
        ("setup g, g at salt, group keys", "A, the g of a set-up, at two steps, with the keys held: the key", [other_size]),
        ("setup g, g at salt, g admitted, g bound", "A, the same with no key missing, with the admitted g and the bound of the request: the key", [larger(False)]),
        ("origin of the run", "A, the origin of the run at admission: the key", [dealt_run(True)]),
        ("profile set", "A, a set-up under rules that the caller has set: the key", [other_rules]),
        ("group in key", "A, the group in the label of its key: a key of an honest group", [group_key(6)]),
        ("group in send", "A, the group in the label of its pad: a key of an honest group", [group_key(6)]),
        ("setup macs", "A, MACs before it stores: unequal keys", [unequal(False)]),
        ("ends in setup echo", "A, both ends in these MACs: unequal keys", [unequal(True)]),
        ("setup salt", "A, the own salt in a set-up: unequal keys", [crossed("new salt")]),
        ("setup salt spent", "A, this salt is forgotten: unequal keys", [crossed("old salt")]),
        ("setup once", "A, one reply with keys: unequal keys", [crossed("reply")]),
        ("dealer from link", "A, the dealer from the link: the key", [false_deal("first")]),
        ("dealt name", "A, a formed name: a holder is shut out", [false_deal("shut out")]),
        ("dealt name, origin", "A, a formed name, with the origin at admission: the key", [false_deal("first")]),
        ("dealt name, never replaced, origin", "A, the same, after the true deal: the key", [false_deal("after")]),
        ("dealt terms, g at salt, group keys", "A, g among the dealt terms, at two steps, with the keys held: the key", [dealt_terms]),
        ("dealt terms, g at salt, g admitted, g bound", "A, the same with no key missing, with the admitted g and the bound of the request: the key", [larger(True)]),
        ("admitted", "A, an admitted set-up: the key", [not_admitted]),
        ("dealt kid", "A, a formed kid: the key", [planted]),
        ("tag key to its owner", "A, a tag key goes to its owner only: this key", [tag_key]),
        ("named dealer, report origin", "A, a named dealer, with the origin in reports: the adversary's key goes out", [published("dealer")]),
        ("report origin", "A, this origin alone, if the callers name the dealer for a key of its own: the same", [published("named")]),
        ("origin of groups", "A, the origin of the keys of groups: a key goes out that the adversary reads", [published("groups")]),
        ("run in reports", "A, the origin of their run: the same", [published("run")]),
        ("report profile", "A, the profile in reports: the same", [published("profile")]),
        ("all report", "A, reports of all holders: a key goes out that a holder lacks", [published("one")]),
        ("all prepare, all report", "A, all holders prepare a key, with these reports: the same", [published("part")]),
        ("one key", "A, one key in all reports: the same", [published("two")]),
        ("restart drops", "A, nothing of a batch is loaded: the key", [reload]),
        ("program", "B, the program of the profile: key generation on stored wires gives the key", [other_program]),
        ("enough", "B, 2f + 1 preparers: a false product passes", [few(5, [0, 1, 3, 4])]),
        ("g bound", "B, g at most M - f: the key", [simple(ask=dict(preps=[0, 1, 2, 4]), N=5, g=4, C=(4,))]),
        ("group keys", "B, keys of all groups are held: the key", [no_groups])]
IDLE = [("forms", "levels, for the key, if one of two items stays shut (one sum on two hidden numbers)", [simple(dict(ITEM, n=2, square=0), C=(1,), levels=False)]),
        ("setup g, g at salt, g admitted", "all tests on the g of a set-up but the bound of the request", [larger(False), larger(False, None)]),
        ("dealt terms, g at salt, g admitted", "the same for dealt terms", [larger(True), larger(True, None)]),
        ("g admitted, run at two", "the admitted g and the run at g = 2", [two_on_groups]),
        ("run salt", "the own salt in a run for pair keys", [run_again]),
        ("named run", "the origin of the run at the set-up", [dealt_run(False)]), ("g at salt", "the g at the salt", [other_size]),
        ("setup count", "the count of padded keys", [setup_short]),
        ("setup f", "the f of a set-up", [setup_split("f")]), ("g in name, setup g", "g in the name of a set-up", [setup_split("g")]), ("run in name", "the run in this name", [setup_split("run")]),
        ("ends in send", "the ends in a pad of the set-up", [group_key(6)])]
