"""Plays on Tables A to D of proofs/resets-seeds.md: parties take messages, can be copied, and make the tests of the tables.

Run:  python3 resets_seeds_inputs.py      (about a minute)

Four to seven holders, one or two corrupt, on seeds for all sets and on two or three slots. Key generation, batches with seals, fresh places, late strings, parts and a check that folds,
runs, Commit and a release run as messages. Set-ups are ideal, and each signer is a model with one coefficient. The adversary supplies all bytes.
A play gives True if the view fixes a hidden value while each name keeps its budget (on admitted guards: while each admitted set keeps a good member), if a count passes its cap, or if a run with no cheat fails.
The signer reads slot 0 of the key, and a play on the key must show this slot. A further check runs all plays under all rules on a weaker aim, where a sum on any slots counts.
Another runs them with their rules dropped under a stricter judge, for which a value shows only if linear algebra on the numbers of the view gives it.
On rows A12 and A14 the move works under all rules too. There the judge refuses it, and no party, since it lies outside the budget.
Where a rule refuses a profile or a program, the same move also runs on the nearest one that is admitted (ADMITTED).
"""
import sys

from _resets_seeds_lead import *

bad, WEAK = [], []      # WEAK is set for the check on the weaker aim
FRESH, ALL4, M = dict(all="fresh"), (0, 1, 2, 3), b"m"
PAIR = dict(S=(0, 1), T=2)                                                  # cores: 0 corrupt, 1 good, helpers 2 to 4
TRIO = dict(S=(0, 1, 2), late=True)                                         # cores: 1 may be hit
FRA = dict(S=(0, 1, 2), form="frazil")
FRA4, FRA6 = FRA | dict(N=4, k=2), FRA | dict(S=(0, 1, 2, 3, 4), C=(0, 1), N=6, f=2, k=2, T=5, fold=True)
YED = dict(S=ALL4, N=4, k=2, T=4, form="yedoma")


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def shift(i, by=1): return lambda q: q | dict(reply=q["reply"] | {i: (q["reply"][i] + by) % PRIME})
def snap(stage, *who): return lambda L, now: L.snap(*who) if now == stage else None
def won(L, *forms): return L.net.learns(*forms) > 0 and L.net.covered(L.C)


def admitted(L):
    """The budget on admitted sets: on each name, each set keeps a member that is neither corrupt nor hit. With the rule dropped a host counts only the sets that callers admit now."""
    rule = "admitted sets count for all time"
    inside = all(set(S) - L.C - {j for j, ps in at.items() if len(ps) > 1} for at in L.net.procs.values() for S in (L.ever if L.net.on(rule) else L.now))
    L.net.refused.extend([] if inside else [("game", "copy", rule)])
    return inside


def world(n, S, **fields):
    L = Lead(n, sets=[S], **fields)
    L.S = S
    return L if L.kid else None


def resumed(base, stage, who, i, aim, times=1, more=1, dealer=None, ask={}, told=False, **fields):
    """A true batch and a release. Then copies from this stage take a changed reply and send on."""
    def play(n):
        L = world(n, **base | fields)
        g = L and L.batch(L.S, dealer=dealer, at=snap(stage, *who), more=ask)
        if not g:
            return False
        keep, goal = (L.told, L.g), aim(L)
        if not L.finish(g, L.S):
            return False
        L.told = keep[0]
        for by in range(1, times + 1):
            [L.resume(x.twin(), stage, i if callable(i) else shift(i, by), more, **dict(digest=keep[1][stage]) if told else {}) for x in L.kept.values()]
        return won(L, *goal)
    return play


key = lambda L: L.slots if WEAK else L.key
src = lambda *names, owner=None: lambda L: [L.src(x, owner) for x in names]


def plainly(base, aim, dealer=None, **fields):
    """No copy: a true batch and a release."""
    def play(n):
        L = world(n, **base | fields)
        g = L and L.batch(L.S, dealer=dealer)
        goal = g and aim(L)
        return bool(g) and L.finish(g, L.S) and won(L, *goal)
    return play


def split(L, rd, i):
    """A copy of 3 joins two groups: 1 and 3 take the true reply, 2 and the copy a changed one."""
    return dict(at=snap(rd, 3), lie=lambda r, j, q: shift(i)(q) if (r, j) == (rd, 2) else q)


def short_tags(size):
    """Copies of 1 and 2 send round 3 on a false view, under seals that lack the tag of 3. Further copies test 256 guesses at this tag, by the sum K on their late strings."""
    def play(n):
        L = world(n, **FRA4 | dict(S=ALL4, T=4, late=True, tag=size))
        if not L or not L.batch(L.S, at=snap(2, 0, 1, 2)):
            return False
        sent, found = {j: L.resume(x, 2, shift(("y", 0))) for j, x in L.kept.items()}, []
        for j in (1, 2):
            known = xors(sent[l]["tags"][j] for l in sent if l != j)
            found += [t for t in (bytes([b]) + bytes(31) for b in range(256)) if L.kept[j].twin().take(**L.told[3][j] | dict(K=xor(known, t))) is not None]
        n.tell(*found)
        return won(L, *key(L))
    return play


def groups(n, lean=True):
    L = world(n, **FRA4 | dict(S=ALL4, T=4, lean=lean))
    if not L:
        return False
    L.batch(L.S, **split(L, 2, ("y", 0)))
    L.resume(L.kept[3], 2, shift(("y", 0)))
    return won(L, *key(L))


def false_rho(who):
    def play(n):
        L = world(n, **YED | dict(lean=True, at=snap(2, *who)))
        return bool(L) and ([L.resume(x.twin(), 2, shift(("rho", 0), by)) for x in L.kept.values() for by in (1, 2)], n.learns(*L.slots) >= (1 if WEAK else 2) and n.covered(L.C))[1]
    return play


def early_rho(**fields):
    """No copy and no lie. Holder 3 has not sent the round of rho. If rho shows, the others take it and send t."""
    def play(n):
        got = []
        def at(L, now):
            if now == ("send", 2):
                rho = L.src("rho")
                [L.say(x.send()) for x in L.p[:3]]
                if n.learns(rho):
                    [(x.take(reply={("rho", 0): val(rho)}), L.say(x.send())) for x in L.p[:3]]
                    got.append(bool(WEAK) or n.learns(*[L.src(("s", t)) * number(val(rho), t) + L.src(("e", t)) for t in (0, 1)]) > 0)
        world(n, **YED | dict(lean=True, at=at) | fields)
        return any(got)
    return play


def fetch(lean, **fields):
    def play(n):
        L = world(n, **YED | dict(lean=lean, change=("short Fetch",) * lean) | fields)
        g = L and L.batch(L.S)
        if not g:
            return False
        goal = [mul(L.wire["b", t], L.wire["e", t]) for t in (0, 1)]
        L.finish(g, L.S, **split(L, 1, ("top", 0)) if lean else dict(at=snap(1, 1, 2)))
        return bool(L.kept) and ([L.resume(x, 1, shift(("top", 0))) for x in L.kept.values()], won(L, *goal))[1]
    return play


def early_top(lean, **fields):
    """Copies with an approval from 1 alone open Top. Then all sign another message on this attempt."""
    def play(n):
        L = world(n, **YED | dict(lean=lean, approve=True) | fields)
        g = L and L.batch(L.S)
        if not g:
            return False
        top, first = [L.wire["w", t] for t in (0, 1)], [L.p[j].twin() for j in ((0, 1) if lean else (0, 1, 2))]
        L.approve(b"first", (1,))
        L.start(first, g, b"first", (0, 1)) and [L.say(x.send()) for x in first]
        return n.learns(*top) > 0 and L.finish(g, L.S, b"second") and n.covered(L.C)
    return play


def draws(tries=1, name="y", rounds=1, **fields):
    """Cores: a copy of signer 1 joins the name on other late bytes."""
    def play(n):
        L = world(n, **TRIO | fields)
        g = L and L.batch(L.S, dealer=2, at=snap("salt", 1))
        if not g:
            return False
        true = L.p[1].noise(L.p[1].att[g], name)
        for _ in range(tries):
            x = L.kept[1].twin()
            x.join(**L.q, more=L.data()), x.joined(macs=L.macs[1])
            m = L.say(x.send())
            if tries == 1 or m[("late", 1), 0] == L.sent[1][1][("late", 1), 0]:
                break
        other = x.noise(x.cur, name)
        L.resume(x, 1, more=rounds)
        return other != true and won(L, true, other)
    return play


def redraw(n):
    """Cores: a copy that has noted its string is given other bytes when it enters."""
    L = world(n, **TRIO)
    L.batch(L.S, dealer=2, at=lambda L, now: L.snap(1) if now == 1 else L.kept.update(a=L.p[1].noise(L.p[1].cur, "y")) if now == 2 else None)
    x = L.kept[1]
    L.resume(x, 1)
    return x.noise(x.cur, "y") != L.kept["a"] and won(L, x.noise(x.cur, "y"), L.kept["a"])


def commits(stage, j=1, ask=lambda L: {}, **fields):
    """Frazil: a copy of a preparer passes on the view of the run, and commits on another seed."""
    def play(n):
        L = world(n, **FRA | dict(N=4) | fields)
        g = L and L.batch(L.S, at=snap(stage, j))
        if not g or not L.finish(g, L.S, at=snap(stage, j)):
            return False
        x, true = L.kept[j], L.p[j].noise(L.p[j].att[g], "y")
        if stage == ("send", 3) and (L.say(x.send(more=L.data())) is None or L.resume(x, 3) is None) or stage == "last" and L.say(x.verdict(more=L.data())) is None:
            return False
        if stage != "commit" and x.finish(sum=L.sums[j]) != g or L.say(x.commit(att=g, **ask(L))) is None:
            return False
        return x.noise(x.att[g], "y") != true and won(L, true, x.noise(x.att[g], "y"))
    return play


def own_pick(n):
    L = world(n, **PAIR | dict(C=()))
    L.p[2].likes = ("q", "fresh")
    return not L.batch(L.S, dealer=2)


def guards(old):
    """3 of 5 with 0 and 1 corrupt. Callers admit 0, 2, 3, a batch names 0, 1, 4, and 4 is copied. If old, callers had admitted 0, 1, 4 before, and the stores of that time come back."""
    def play(n):
        now, then = (0, 2, 3), (0, 1, 4)
        L = world(n, S=then if old else now, C=(0, 1), f=2, fold=True)
        if old:
            stores = [copy.deepcopy(x.store) for x in L.p]
            L.admit(now)
            for x, store in zip(L.p, stores):
                x.store = store
                x.start()
        g = L.batch(then)
        if not g or not L.finish(g, then, at=snap("top", 4)):
            return False
        L.say(L.kept[4].respond(att=g, top=(L.topped + 1) % PRIME))
        return n.learns(*key(L)) > 0 and admitted(L)
    return play


def fewer(n):
    """Callers admit 0, 1, 2. A batch runs on a set-up of 0, 3, 4, with these as signers, and 3 and 4 are copied."""
    L, S = world(n, S=(0, 1, 2), fold=True), (0, 3, 4)
    g = L.batch(S, procs=L.smaller(S))
    if not g or not L.finish(g, S, at=snap("top", 3, 4)):
        return False
    [L.say(x.respond(att=g, top=(L.topped + 1) % PRIME)) for x in L.kept.values()]
    return n.learns(*key(L)) > 0 and admitted(L)


def reload(n):
    """Constant bytes. After a release the good signer loads its keys, draws the old salt and takes the recorded batch again."""
    L = world(n, **PAIR)
    n.tell(bytes(64))
    L.data = lambda size=64: bytes(size)
    [x.start() for x in L.p]
    g = L.batch(L.S, dealer=2)
    told, x = L.told, L.p[1]
    L.finish(g, L.S)
    x.load()
    x.salt(kid=L.kid, data=L.data()), x.join(**L.q, more=L.data()), x.joined(macs=L.macs[1]), L.say(x.send(more=L.data()))
    L.resume(x, 1, more=len(told)), x.finish(sum=L.sums[1])
    L.say(x.top(att=g, msg=M)), L.say(x.respond(att=g, top=(L.topped + 1) % PRIME))
    return won(L, *key(L))


def counted(restore):
    """A cap of four names. Copies that hold a salt join requests that differ in the salt of the cheater, or disks come back."""
    def play(n):
        L = world(n, **PAIR | dict(cap=4))
        L.snap(*L.prof.all)
        for _ in range(6):
            if restore:
                P = [x.twin() for x in L.kept.values()]
                [x.start() for x in P]
                L.batch(L.S, procs=P)
            else:
                if _ == 0:
                    salts = {j: L.say(x.salt(kid=L.kid, data=L.data())) for j, x in L.kept.items()}
                L.named([x.twin() for x in L.kept.values()], dict(kid=L.kid, who=L.prof.all, S=L.S, salts=salts | {0: L.data()}, dealer=1))
        return sum(len(at) == 5 for at in n.procs.values()) > 4 and n.covered(L.C)
    return play


def slices(both):
    def change(q):
        q["slices"] = ((q["slices"][0] + 1) % PRIME, q["slices"][1])
        q["reply"]["slices"][2] = H("slices", change.rid, 2, q["slices"]) if both else q["reply"]["slices"][2]
        return q
    def aim(L):
        change.rid = L.rid
        return [L.src("n", 1)]
    return resumed(PAIR, 1, (2,), change, aim, dealt=True)


TABLE = [
    ("one rule for gates", "A3, one rule for gates: a run with no cheat fails", [own_pick]),
    ("tags of 24 bytes or more", "A3, tags of one byte, which copies find by tests of K: the key", [short_tags(1)]),
    ("late bytes not in the plain form, no place up to the late round reads a seed, no input reads a late seed",
     "A4 with B10, no late bytes with the hash left alone: the difference of two private values", [draws(name="v", form="plain")]),
    ("lean for Yedoma only", "A7, Corollary 1 for Yedoma only: the key, from one copy in two groups", [groups]),
    ("lean among all holders", "A7, all holders guard: the key", [resumed(YED, 1, (1, 3, 4), ("h", 0), key, S=(0, 1, 2), N=5, T=3, fold=True, lean=True)]),
    ("packed Top only if lean", "C3, a packed Top after approval only under Corollary 1: a sum on the top before the message is bound", [early_top(False)]),
    ("admitted sets count for all time", "A12, admitted sets count for all time: the key", [guards(True)]),
    ("lean budget in batches", "A12, the budget of Corollary 1 in a batch: the key", [resumed(YED, 1, (1, 2), ("h", 0), key, lean=True)]),
    ("lean budget in key generation", "A12, the same in key generation: the key, after two resumptions", [false_rho((1, 2))]),
    ("one count for all processes", "A13, one count: more names than the cap", [counted(False), counted(True)]),
    ("the count moves on at the name", "A13, the count moves on at the name, not at the salt: the same", [counted(False)]),
    ("a load that sets z back is a start", "A14, a load that sets z back is a start: the key, with one process at the good signer", [reload]),
    ("admitted guards", "B5, admitted guards: the key", [guards(False)]),
    ("all holders of the key", "B5, all holders of the key, on a set-up of fewer: the key", [fewer]),
    ("each place is gated or fresh", "B6, each place is gated or fresh: a hidden factor", [resumed(PAIR, 2, (2, 3, 4), ("x", 0), src("b"), gates=dict(y="none"))]),
    ("an open place is never fresh", "B7, an open place is never fresh: a hidden wire", [resumed(FRA, 1, (3, 4), ("square", 0), lambda L: [L.wire["l", 0]], more=2, gates=dict(eo="fresh"))]),
    ("a lifted mask is never fresh", "B7, a lifted mask is never fresh: a hidden factor", [resumed(FRA, 1, (3, 4), ("x", 0), src(("b", 0)), gates=dict(l="fresh"))]),
    ("a bundle is sealed whole", "B8, a bundle with an open place is sealed: the key", [resumed(FRA6, 2, (2, 3, 5, 6), ("y", 0), key, N=7, k=3, fold=False, gates=FRESH, change=("one bundle",))]),
    ("lean from the profile", "B9, Corollary 1 from the profile: the key", [resumed(YED, 1, (1, 2), ("h", 0), key, ask=dict(lean=True))]),
    ("rho is not packed", "B9, rho is not packed: rho and a sum on t before the last holder has sent the round of rho, with no copy", [early_rho(change=("packed rho",))]),
    ("the late round lies in the program", "B10, the late round lies in the program: two Commits under one pad", [commits("last", late=True, round=4)]),
    ("each party with a late seed notes", "B10, each party with a late seed notes: two entries, or two Commits", [draws(noters=(0, 2)), commits(("send", 3), 3, late=True, noters=(0, 1, 2))]),
    ("no place up to the late round reads a seed", "B10, no place up to the late round reads a seed: two whole entries under one pad", [draws(change=("early sum",))]),
    ("late strings lie in no part", "B11, late strings lie in no part: two entries", [draws(parts={1: [("late", (1,))]})]),
    ("a string of 512 bits", "B14, a string of 512 bits, against one of 8: two entries", [draws(2000)]),
    ("a label of its own for the string", "B14, a label of its own for the string: the key, with no copy", [plainly(TRIO, key)]),
    ("seeds read the bytes of the string", "B14, seeds read the bytes of the string: two entries, or two Commits", [redraw, commits("commit", late=True, ask=lambda L: dict(more=L.data()))]),
    ("a fresh kept place reads the digest", "B15, the digest at a kept place: a hidden factor", [resumed(PAIR, 2, (2, 3, 4), ("x", 0), src("b"), gates=FRESH)]),
    ("a fresh input reads the digest", "B15, at an input: a number of a dealer", [resumed(PAIR, 1, (2,), ("coin", 0), src("n2", owner=2), dealer=2, gates=FRESH)]),
    ("a fresh loose place reads the digest", "B15, at a loose place: a tag key", [resumed(PAIR, 2, (2, 3, 4), ("x", 0), lambda L: [L.src(("K", 1), 1, L.keyrid)], gates=FRESH)]),
    ("a fresh bundle reads the digest", "B15, at a bundle: a hidden factor", [resumed(FRA4, 1, (1, 3), ("x", 0), src(("c", 0)), gates=FRESH)]),
    ("a fresh level reads the digest", "B15, at a level on slots: the key", [resumed(FRA6, 3, (2, 3, 5), ("eo", 0), key, times=12, gates=FRESH)]),
    ("its own digest in the label", "B15, its own digest: a hidden factor", [resumed(PAIR, 2, (2, 3, 4), ("x", 0), src("b"), gates=FRESH, told=True)]),
    ("a position for each fresh place", "B15, a position for each place: a relation between two numbers, with no copy", [plainly(PAIR, src("n", "n2", owner=2), 2, gates=FRESH)]),
    ("each sender seals", "B16, each sender seals, guards too: the key", [resumed(FRA4, 2, (1, 2), ("y", 0), key, S=ALL4, T=4)]),
    ("tags name both ends in order", "B16, tags name both ends in order: the key", [resumed(FRA4, 2, (1, 2), ("y", 0), key, S=ALL4, T=4)]),
    ("its own string from memory", "B19, its own string from memory: two entries, or two Commits", [draws(), commits(("send", 3), late=True)]),
    ("each place of Open is gated", "B21, each place of Open is gated: the key", [resumed(FRA6, 4, (5,), ("level", 1), key, times=6, gates=dict(Open="none"))]),
    ("a Top on a panel stays sealed", "C3, a Top on a panel stays sealed under Corollary 1: the top before the message is bound", [early_top(True, change=("Top on a panel",))]),
    ("a packed Fetch is sealed or fresh", "C4, a packed Fetch is sealed or fresh, also under Corollary 1 on a bundle that is not full: a sum of digits times parts of the key", [fetch(False, gates=dict(fetch="none")), fetch(True, gates=dict(fetch="none"))]),
    ("a fresh Fetch reads the digest of its round", "C4, the digest of its round, not the name of the run: the same", [fetch(False, gates=FRESH), fetch(True, gates=FRESH)]),
    ("the bytes of Commit from the own key", "C9, the bytes of Commit from the own key: two Commits", [commits("commit", second=True, ask=lambda L: dict(more=L.data()))]),
    ("the last digest from memory", "C9, the last digest from memory: two Commits", [commits("commit", second=True, ask=lambda L: dict(digest=L.data(32)))]),
    ("its own digest of slices", "D1, its own digest of slices: a number of a dealer", [slices(False)]),
    ("the chain reads the digests of slices", "D1, the chain reads these digests: the same", [slices(True)]),
    ("the seed of a set from its own key", "D2, the seed of a set from a key: the value of the set, with no copy", [plainly(PAIR, lambda L: [L.wire["set"]], dealt=True)]),
    ("no fresh place on dealt values", "D3, no fresh place on dealt values: a hidden factor", [resumed(PAIR, 2, (2, 3, 4), ("x", 0), lambda L: [L.wire["b"]], dealt=True, gates=dict(y="fresh"))]),
]
IDLE = [
    ("late bytes not in the plain form", "A4 alone", [draws(name="v", form="plain")]),
    ("no input reads a late seed", "B10, no input after the late round reads a late seed", [draws(name="v", change=("late input",), gates=g) for g in ({}, FRESH)]),
]
ADMITTED = [short_tags(24), short_tags(32), draws(name="v", form="plain", late=False), lambda n: groups(n, False), resumed(YED, 1, (1, 3, 4), ("h", 0), key, S=(0, 1, 2), N=5, T=3, fold=True),
            resumed(PAIR, 2, (2, 3, 4), ("x", 0), src("b")), resumed(FRA, 1, (3, 4), ("square", 0), lambda L: [L.wire["l", 0]], more=2), resumed(FRA, 1, (3, 4), ("x", 0), src(("b", 0))), early_rho(),
            commits("last", late=True), draws(), commits(("send", 3), 3, late=True), resumed(FRA6, 4, (5,), ("level", 1), key, times=6), fetch(False), fetch(True),
            resumed(PAIR, 2, (2, 3, 4), ("x", 0), lambda L: [L.wire["b"]], dealt=True)]
PARTS = {1: [("a", (1,))], 2: [("x", (0,)), ("q", (3,))], 3: [("y", (1,))]}
FORMS = [(PAIR, (2, 3, 4), {}), (PAIR, (2, 3, 4), dict(gates=FRESH, parts=PARTS)), (PAIR, (2, 3, 4), dict(dealt=True)), (TRIO, (1, 3, 4), dict(gates=FRESH, fold=True, whole=True, parts=PARTS)),
         (TRIO, (1, 3, 4), dict(late=False, form="plain", gates=dict(all="wide"))), (YED, (1, 2), {}), (YED, (1, 2), dict(gates=FRESH, parts={2: [("b", (3,))]})), (YED, (1,), dict(gates=FRESH, lean=True, approve=True, parts={2: [("b", (3,))]})),
         (YED, (1, 2), dict(change=("Top on a panel",))), (YED, (1, 2), dict(approve=True)), (YED, (1,), dict(lean=True, approve=True, change=("Top on a panel",))),
         (YED, (2, 3, 4), dict(S=tuple(range(6)), C=(0, 1), N=6, f=2, T=6, fold=True, gates=FRESH)),
         (FRA4, (1, 3), dict(gates=FRESH, late=True, second=True, parts={1: [("x", (2,))], 2: [("y", (2,))]})), (FRA6, (2, 3, 5), dict(gates=FRESH, late=True, change=("one bundle",))), (FRA6, (2, 3, 5), dict(parts={2: [("y", (4, 5))]}))]


def honest(base, who, fields):
    def run(n):
        L = world(n, **base | fields)
        [x.start() for x in L.p]
        g = L.batch(L.S, dealer=2)
        return g and L.finish(g, L.S) and not n.learns(*L.slots)
    return run


def lie_to_all(L, rd, i):
    """A false value at place i. Parties that do not see its part take the hash of the false part."""
    name = lambda x: x["id"][0] if isinstance(x["id"][0], str) else x["id"][0][0]
    def lie(r, j, q):
        if r != rd or i in q["reply"]:
            return shift(i)(q) if r == rd else q
        c = L.p[j].cur
        for k, (part, Z) in enumerate(L.prof.parts.get(r, ())):
            if j in Z and part == i[0]:
                q["hashes"][k] = H("part", r, c["g"], k, [(L.all[x["id"]] + (x["id"] == i)) % PRIME for x in c["pl"] + c["extra"] if x["r"] == r and name(x) == part])
        return q
    return lie


def sweep(base, who, fields, leak=None):
    """Under all rules: a false reply to all fails, and copies inside the budget that resume on each changed field show no key and no output of a batch that passed. A leak is planted as a control."""
    n = World(7)
    L, kept = world(n, **base | fields), {}
    g = L.batch(L.S, dealer=2, at=lambda L, now: kept.update({now: [L.p[j].twin() for j in who]}) if isinstance(now, int) else None)
    told, goal, count = L.told, L.slots + [L.wire[x] for x in L.p[1].att[g]["w"]], 0
    L.say(leak and L.wire[leak])
    for rd, xs in kept.items():
        for i in sorted({i for q in told[rd].values() for i, v in q["reply"].items() if isinstance(v, int)}, key=repr) + [None]:
            change = lambda q: shift(i)(q) if i else q | dict(hashes={h: L.data(32) for h in q["hashes"]})
            count += len([L.resume(x.twin(), rd, change, len(told) - rd + 1) for x in xs if (i in told[rd][x.j]["reply"].keys() - x.cur["mine"].keys() if i else "hashes" in told[rd][x.j])])
    hidden = not n.learns(*goal)
    if leak:
        return hidden
    if L.prof.form == "yedoma":      # the same in a run, which opens w
        run, goal = {}, L.slots + [mul(L.wire["b", t], L.wire["e", t]) for t in (0, 1)]
        L.finish(g, L.S, at=lambda L, now: run.update({now: [L.p[j].twin() for j in who]}) if isinstance(now, int) else None)
        count += len([L.resume(x.twin(), rd, shift(i), len(L.told) - rd + 1) for rd, xs in run.items() for i in L.told[rd][0]["reply"] for x in xs])
    hidden = hidden and not n.learns(*goal) and n.covered(L.C)
    good = [j for j in L.prof.all if j not in L.C and j not in who][0]
    for rd in told:      # copies join a good party on a false view, while all others go on
        for i in [i for i, v in told[rd][good]["reply"].items() if isinstance(v, int)]:
            L.batch(L.S, dealer=2, at=snap(rd, *who), lie=lambda r, j, q: shift(i)(q) if (r, j) == (rd, good) else q)
            count += len([L.resume(L.kept[j], rd, shift(i), len(L.told) - rd + 1) for j in who if i in L.told[rd][j]["reply"].keys() - L.kept[j].cur["mine"].keys()])
    hidden = hidden and not n.learns(*L.slots, *[L.src(("K", v), v, L.keyrid) for v in L.S if v not in L.C]) and n.covered(L.C)
    rows = [(rd, x["id"]) for rd in told for x in kept[rd][0].cur["pl"] + kept[rd][0].cur["extra"] if x["r"] == rd and x["kind"] in ("kept", "open")]
    lied = [L.batch(L.S, dealer=2, lie=lie_to_all(L, rd, i)) for rd, i in rows]
    return hidden and not any(lied), count, len(rows)


def square(n):
    x = n.draw(bytes(32), "root")
    n.show(mul(x, x))
    return n.learns(x)


if __name__ == "__main__":
    controls(check, TABLE, IDLE, [honest(*x) for x in FORMS], World)
    check("with their rules dropped all plays also work if each value must follow by linear algebra on the numbers of the view", all(p(Exact(i, rules.split(", "))) for rules, _, plays in TABLE for i, p in enumerate(plays)))
    check("a shown square fixes its root by rank, and not by this algebra", [square(n) for n in (World(), Exact())] == [1, 0])
    WEAK.append(True)
    check("under all rules no play works on the weaker aim", not any(p(World(i)) for _, _, plays in TABLE for i, p in enumerate(plays)))
    nets = [World(i) for i in range(len(ADMITTED))]
    check("on admitted profiles and programs %d moves fail, and no holder refuses to take the profile or to join" % len(ADMITTED),
          not any([p(n) for p, n in zip(ADMITTED, nets)]) and not any(at in ("take_profile", "join", "run") for n in nets for _, at, _ in n.refused))
    out = [sweep(*x) for x in FORMS]
    check("sweeps under all rules: %d resumptions on a changed reply show nothing, and %d false replies fail" % (sum(x[1] for x in out), sum(x[2] for x in out)), all(x[0] for x in out))
    leaks = ["y"] + [(x, t) for x in ("s", "w", "b", "zeta") for t in (0, 1)]
    check("a sweep on Yedoma fails under each of %d planted leaks" % len(leaks), not any(sweep(*FORMS[5], leak=x) for x in leaks))
    check("one copy within the budget of Corollary 1 shows nothing: key generation, Top", not any(p(World(3)) for p in (false_rho((1,)), early_top(True))))
    check("a rho on its sealed panel does not show before the last holder has sent", not early_rho()(World(3)))
    print("%d plays in %d rows that work, and %d idle rows" % (sum(len(x[2]) for x in TABLE), len(TABLE), len(IDLE)))
    sys.exit(1 if bad else 0)
