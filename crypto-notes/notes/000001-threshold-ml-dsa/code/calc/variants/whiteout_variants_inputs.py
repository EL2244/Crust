"""Plays on Tables D and E of proofs/whiteout-helped.md and on rules of proofs/whiteout.md, against parties that take messages and make the tests of these rules.

Run:  python3 whiteout_variants_inputs.py
Most plays run on linear forms over the reals, with one root and one value of the key in each part. They work if the view leaves a piece of the key, or the key, a variance under the one that the row promises.
Two plays and all signatures for the stock verifier run at full size. Some plays and honest runs also use two further forms of a batch: one with more candidates for the challenge, and one in which a helper gives only the second part of its piece. Pair keys of lists, hashes and identity signatures are ideal.
"""
import sys

import numpy as np

from _whiteout_variants import FINE
from _whiteout_variants_keys import GENERAL, Taker, name
from _whiteout_variants_lead import Group, List, head
from _whiteout_variants_values import Q, ROOTS, Full, World, ml
from _inputs_kit import H, controls

ALL, C, TWO, BOTH = [1, 2, 3, 4, 5], [1, 2], ((4, "merge"), (5, "merge")), ((3, "split"), (5, "merge"))
ONE = [(C + [h], C + [h]) for h in (3, 4, 5)]                          # one honest maker
PAIRS = [(sorted(C + [a, b]), C + [a]) for a, b in ((3, 4), (4, 5), (5, 3))]  # two honest makers, of which a signs
FULL = [(ALL, C + [h]) for h in (3, 4, 5)]
on = lambda f, *a, **k: (lambda w: f(w, *a, **k))


def spend(w, h, sets, then=(), **twist):
    g = Group(w, h).dealt()
    return g and (g.drain(*sets, **twist), [g.drain(x) for x in then], g.over())[-1]


def small_apart(w, h, **twist):
    g = Group(w, h).dealt()
    return g and ([g.drain(x, **twist) for x in ONE], g.over())[-1]


def negative(w): return spend(w, head(sizes=TWO), FULL[:1], more=[(H("false", n), (1, 2, 3), 8, 1) for n in range(8)])
def reset(w): return small_apart(w, head(sizes=[(3, "split")]), ledger=((0, 0), frozenset()), most=30)


def lighter(w):
    g = Group(w, head(sizes=TWO)).dealt()
    return (g.drain(PAIRS[0], end=lambda b: g.close(b, m=5)), g.over())[-1]


def rolling(w):
    g = Group(w, head(sizes=[(4, "split")])).dealt()
    after = {tuple(M): S[-1] for M, S in PAIRS}
    return (g.drain(*PAIRS, K=2, most=90, each=lambda M: g.restore(after[tuple(M)])), g.over())[-1]


def one_turn(w):
    g = Group(w, head(sizes=TWO)).dealt()
    return (g.drain(PAIRS[0]), g.restore(4), g.drain(PAIRS[1]), g.over())[-1]


def void(w, how):
    """Each batch is used and then settled on a report of zero from party 3 and those of the cheaters."""
    g, (M, S) = Group(w, head()).dealt(), FULL[0]
    w.source = "repeats" if how == "restart" else None
    for _ in range(30):
        old = g.boot(3)
        spare = w.see(old.hello(by="lead")) if how == "place" else None
        spare and g.boot(3)
        q = g.request(M, S, 4)
        if q and spare:
            q["n"][0] = g.p[1].nonce = spare["n"]
        zero = q and how in ("first", "restart") and w.see(old.void(by="lead", q=q))
        if how == "restart":
            g.boot(3).hello(by="lead")
        b = g.batch(q)
        if not b:
            break
        [g.session(b, k) for k in range(4)]
        if how == "name":
            zero = w.see(old.void(by="lead", q=dict(q, n=q["n"][:2] + [old.hello(by="lead")["n"]] + q["n"][3:]), rid=b["rid"]))
        elif not zero:
            zero = w.see(old.void(by="lead", q=q))
        g.close(b, zero and g.zeros(b) | {3: zero})
    return g.over()


def give_up(g, q):
    """An honest coordinator after a Deal that failed: Void at signers that did not deal, Close at the others, and Settle on f + 1 reports."""
    rid = H("request", q)
    got = {i: r for i in q["S"] for r in [g.p[i].close(by="lead", rid=rid) or g.p[i].void(by="lead", q=q)] if r}
    return len(got) > g.h["f"] and g.close(dict(q=q, rid=rid, S=q["S"], m=len(q["M"])), got)


def no_room(g, M, i):
    """Party i refuses a batch of one place for lack of room."""
    g.w.refused[:] = [x for x in g.w.refused if x[2] != "room"]
    return g.p[i].deal(by="lead", **g.request(M, M[-3:])) is None and (i, "deal", "room") in g.w.refused


def fits(g, q):
    """The test of an honest coordinator on room for its request, in each ledger that the Hellos show."""
    m, R = len(q["M"]), g.w.ar.roots
    rule = dict(g.h["sizes"])[m]
    books = [q["ledger"]] if rule == "merge" else [x["own"] for x in g.hello.values() if x["own"]]
    rooms = [[sum(y) for y in zip(U, *[g.charge([k * g.rows()["P"] * FINE] * R, n, rule) for k, n in [(q["K"], m)] + [t[2:] for t in O]])] for U, O in books]
    return not g.keeps("lead tests room") or all(x <= g.limit(m, rule)[j // R] for room in rooms for j, x in enumerate(room))


def one_signer(w, how, void=True):
    """Nobody is corrupt, and 4 never signs. Party 3 has no room, or each Deal is lost on its way to 3."""
    g, M = Group(w, head(sizes=[(3, "split")], void=void), C=()).dealt(), [3, 4, 5]
    if not g:
        return False
    how == "full" and g.drain(ONE[0])
    for _ in range(12):
        q = g.request(M, M)
        if fits(g, q):
            g.batch(q, [4, 5] if how == "lost" else M)
            g.keeps("void before hello") or g.request(*ONE[0])
            give_up(g, q)
    return no_room(g, M, 4)


def early_end(w):
    """Nobody is corrupt. After one Deal each host erases the key if it is spent."""
    g = Group(w, head(sizes=[(3, "split")]), C=()).dealt()
    g.batch(g.request(*ONE[0], 4))
    return all([g.p[i].retire() for i in (1, 2, 3)])


def lost_settle(w, sets):
    """Nobody is corrupt, and no session runs. The first Settle of each batch is lost at party 4. The coordinator sends reports again where a Hello shows their triple."""
    g, kept, clear = Group(w, head(sizes=[(3, "split")]), C=()).dealt(), {}, {}
    for M in sets * 8:
        q = g.request(M, M)
        shown = {i: {t[0] for t in (x["own"] or (0, ()))[1]} for i, x in g.hello.items()}
        [clear[rid].update(i for i in M if rid not in shown[i]) for rid in kept]
        kept = {rid: x for rid, x in kept.items() if (not clear[rid] >= set(x[0]["S"]) if g.keeps("kept for each maker") else any(rid in y for y in shown.values()))}
        if [g.close(*x) for rid, x in kept.items() if any(rid in y for y in shown.values())]:
            q = g.request(M, M)
        if not fits(g, q):
            continue
        b = g.batch(q)
        if not b:
            give_up(g, q)
            continue
        kept[b["rid"]], clear[b["rid"]], four = (b, {i: g.p[i].close(by="lead", rid=b["rid"]) for i in M}), set(), g.p.pop(4)
        g.close(*kept[b["rid"]])
        g.p[4] = four
    return no_room(g, [3, 4, 5], 4)


def other_requester(w, how):
    """Helper 1 sends Void or Deal to signer 3 before the honest coordinator does, keeps the reply and does not deal. At m = N no other set of helpers is left, and the caller goes on."""
    g = Group(w, head(), C=(1,)).dealt()
    for _ in range(12):
        q = next((q for K in (4, 3, 2, 1) for q in [g.request(ALL, [3, 4, 5], K)] if fits(g, q)), None)
        if q:
            g.p[3].void(by="helper", q=q) if how == "void" else g.p[3].deal(by="helper", **q)
            g.batch(q, [2, 3, 4, 5])
            give_up(g, q)
    return no_room(g, ALL, 4)


# keys with no dealer
H3 = dict(N=3, sizes=[(3, "merge")])
forms = lambda white, **k: head(**dict(origin="made") | k | (dict(form="white") if white else {}))


def apart(w, white):
    """The T that the steps read is 2, and the other one is 3."""
    return List(w, [forms(True, T=2, f=1)], T=3) if white else List(w, [forms(False)], T=2)


def low_list(w, white):
    g = apart(w, white).make()
    return g and g.bare()


def own_key(w, white, twice=False):
    """The cheaters show a key of their own."""
    l = List(w, [forms(white)]) if twice else apart(w, white)
    h, pk = l.heads[0], H("a key of the cheaters")
    rec = dict(head=h, rho=H("rho", w.domain), t=w.ar.draw(b"", "s", (1, 1))[1])
    kid, taker = name(rec), Taker(w, l.lst, h)
    m = ("whiteout/key", taker.lid, kid) if white else ("helped/vouch", taker.lid, kid, pk, h)
    sigs = [(i, w.sign(l.ids[i][0], *m)) for i in C + C[:twice]]
    return taker.take(kid=kid, pk=pk, head=h, sigs=sigs, **(dict(t=rec["t"], rho=rec["rho"]) if white else {}))


def signed_elsewhere(w):
    """The application of party 3 signs a string of the adversary under its own context."""
    h = forms(True)
    l = List(w, [h])
    rec = dict(head=h, rho=H("rho", w.domain), t=w.ar.draw(b"", "s", (1, 1))[1])
    taker = Taker(w, l.lst, h)
    sigs = [(i, w.sign(l.ids[i][0], ctx, taker.lid, name(rec))) for i in C + [3] for ctx in [GENERAL] + ["whiteout/key"] * (i in C)]
    return taker.take(kid=name(rec), pk=b"", head=h, sigs=sigs, t=rec["t"], rho=rec["rho"])


def picked_rho(w, white):
    rare = lambda rho: int.from_bytes(H("matrix", rho)[:2], "little") < 16
    l = List(w, [forms(white)])
    g = l.make(rho=next(x for n in range(10**6) for x in [H("try", n)] if rare(x))) or l.make()
    return 3 in g.p and rare(g.p[3].rec["rho"])


def reruns(w, white):
    l, seen = List(w, [forms(white)], cap=2), 0
    for _ in range(4):
        seen += bool(l.make())
        [l.boot(i) for i in l.m]
    return seen > 2


def made(w, white):
    g = List(w, [forms(white)]).make()
    return g and g.over()


def other_head(w, white):
    g = List(w, [forms(white), forms(white, row="deep")]).make(1, under=0)
    return g and bool(g.p) and g.over()


def few_makers(w):
    g = List(w, [forms(False, sizes=[(3, "split")])]).make(D=[1, 2, 3])
    return g and (g.drain(ONE[0]), g.over())[-1]


def two_keys(w, white):
    """Beside one cheater, so that pair keys stay hidden. In Whiteout three honest holders sign, so that the view depends on their pair seeds."""
    l = List(w, [forms(white, f=1)], C=(1,))
    gs = [l.make(), l.make()]
    [g.white([2, 3, 4], most=99) if white else g.drain((ALL, [1, 2, 3])) for g in gs]
    return gs[0].over() or gs[1].over()


def lost_place(w, white, how):
    """An honest coordinator publishes a key under which the honest holders cannot sign."""
    h = forms(white, N=4 if white else 5, f=1)
    l, last = List(w, [h], C=(1,)), h["N"]
    l.m[last].crash = how == "crash"
    g = l.make(skip=[last] * (how == "restart"))
    l.boot(last)
    out = l.show(g, Taker(w, l.lst, h, count=True))
    g.white([2, 3, 4], most=5) if white else g.drain((ALL, [2, 3, 4]), most=5)
    return out and (not g.signed if how else g.signed == g.tried > 2)


def weaker(w, white, by):
    """Honest holders also make a key for f = 1, which a taker that trusts the list at f = 2 is shown."""
    strong, weak = forms(white), forms(white, f=1, sizes=[(4, "merge")])
    l = List(w, [strong, weak])
    g, taker = l.make(1), Taker(w, l.lst, strong)
    if by == "own":
        took = l.show(g, taker)
    else:  # the cheaters sign Flurry's statement
        own = [(i, w.sign(l.ids[i][0], "flurry/vouch", taker.lid, ALL, g.kid, g.rec["pk"], g.h)) for i in C]
        took = taker.flurry(D=ALL, kid=g.kid, pk=g.rec["pk"], head=g.h, sigs=own + [x for x in g.sigs if x[0] not in C])
    if white:
        [g.white(S, most=99) for _, S in ONE]
    else:
        g.drain(PAIRS[0], K=4, most=130, end=lambda b: g.close(b, g.zeros(b)))
    return took and g.over()


def false_t(w, white, shift=1):
    h = forms(white, row="many", **({} if white else dict(form="cands")))
    l = List(w, [h])
    g, taker = l.make(), Taker(w, l.lst, h, count=True)
    if not l.show(g, taker, t=w.ar.add("q", (1, g.rec["t"]), (shift, w.ar.draw(b"", "shift", (1, 1))[1]))):
        return False
    g.rec = dict(taker.rec, pk=g.rec["pk"])
    g.white([3, 4, 5], most=6) if white else g.drain((ALL, [3, 4, 5]), most=6)
    return g.tried >= 4 and g.signed == (0 if shift else g.tried)


def enter(w, white):
    l = List(w, [forms(white, **H3)])
    g = l.make()
    for _ in range(2):
        g.white([1, 2, 3], most=99) if white else g.drain(ONE[0])
        l.m[3].enter(ops=g.ops, e=g.e[3])
        g.boot(3)
    return g.over()


def both_protocols(w):
    g = List(w, [forms(False, **H3)]).make()
    g.drain(ONE[0])
    [w.see(g.p[3].flurry(S=[1, 2, 3], msg=b"m")) for _ in range(40)]
    return g.over()


def modulo_q(w):
    """At full size, 2 of 3 with party 3 corrupt. Least squares on 24 sessions, and a guess of each coefficient of the honest part of s1 modulo 3."""
    w.ar = Full()
    g = List(w, [forms(False, row="one", sizes=[(3, "merge")], T=2, N=3, f=1)], C=(3,)).make()
    p, views, known = g.rows()["p"], [], g.p[3].share
    mid, at = np.rint((1.5 * Q - 2 * known) / Q).astype(np.int64), lambda x: x.reshape(5, 256) @ ROOTS.T
    while len(views) < 24:
        b = g.batch(g.request([1, 2, 3], [2, 3], 8))
        views += [(g.last[0]["c"], g.last[1] - g.last[2][0]) for k in range(8) if g.session(b, k)]
        g.close(b)
    step, guess = (Q + p // 2) % p - p // 2, np.zeros(1280, np.int64)
    for _ in range(3):
        rest = [(c, (z - ml.times(c, step * mid + guess) + p // 2) % p - p // 2) for c, z in views]
        x = sum((ROOTS @ c).conj() * at(r) for c, r in rest) / sum(abs(ROOTS @ c) ** 2 for c, _ in rest)
        guess += np.rint((x @ ROOTS.conj()).real / 128).astype(np.int64).ravel()
    s = -(2 * known + Q * (mid + np.rint(guess / step).astype(np.int64))) - sum(a[0] for bad, a in g.all if bad)
    right = int(((s - sum(a[0] for a in g.pieces)) % 3 == 0).sum())
    print(f"    {right} of 1,280 coefficients are right modulo 3")
    return right > 1250


def stuck(w, how):
    """The source of the honest party returns one secret value, or, in the play on one key, fresh values that the adversary reads."""
    w.source = "known" if how == "one" else "repeats"
    l = List(w, [forms(True, N=3), forms(True, N=3, row="lean")])
    gs = [l.make()] + [(List(w, l.heads, ids={3: l.ids[3]}) if how == "lists" else l).make(how == "heads") for _ in range(how != "one")]
    [g.white([1, 2, 3], most=2 if how in ("one", "two") else 99) for g in gs if g]
    return all(g.bare() for g in gs) if how in ("one", "two") else gs[0].over()


def unpublished(w, white, how):
    """Nobody on the list is corrupt, and an honest coordinator publishes no key under a cap of three offers. For origin, careless callers give a head that names a dealer, whose disk blocks each of these keys, in three runs, and the right one in a fourth."""
    l = List(w, [forms(white), forms(white, origin="dealer")], C=(), cap=3)
    if how == "host":
        l.hosts[4].held = l.hosts[3].held
    gs = [l.make(n, plant=None if how == "host" else 3, origin="dealer" if how == "name" else None) for n in ([1, 1, 1, 0] if how == "origin" else [0, 0, 0])]
    return not any(g and l.show(g, Taker(w, l.lst, g.h, count=True)) for g in gs)


def wrong_form(w):
    """At full size. The caller of party 3 picks another head, and an honest coordinator names the sender of a reply that does not fit its own."""
    w.ar = Full()
    l = List(w, [forms(False, row="one"), forms(False, row="second")], C=())
    l.m[3].pick = 1
    got = l.m[3].offer(lid=l.m[1].lid, rho=H("rho", w.domain), head=l.heads[0])
    return got and not all(w.ar.fits(e, l.m[1].ring(l.heads[0])) for e in got["e"].values())


def false_share(w):
    """A second list, with three cheaters, ends at the record of the true key, and party 3 takes its share there."""
    h = forms(True)
    l = List(w, [h])
    g = l.make(skip=[3])
    List(w, [h], C=(1, 2, 5), ids={i: l.ids[i] for i in (1, 2, 3, 4)}, hosts={i: l.hosts[3] if i == 3 else type(l.hosts[3])() for i in ALL}).make(D=[1, 2, 5], skip=[4], aim=g.rec["t"])
    g.boot(3)
    g.white([2, 3, 4], most=99)
    return g.over()


def open_masks(w):
    g = List(w, [forms(True, N=4, f=1)], C=(1,)).make()
    g.white([2, 3, 4], most=99)
    return g.over()


def honest(w, text, h, sets, made=False, top=1.4, **k):
    """Cheaters follow the code and show what they hold. The key is spent, and keeps the width of its row."""
    g = List(w, [h]).make() if made else Group(w, h).dealt()
    n = sum(g.white(S, most=99) for _, S in sets) if h["form"] == "white" else g.drain(*sets, **k)
    over = g.over()
    print(f"    {text}: {n} sessions, {g.signed} sums pass, {w.least:.2f} of the promised variance is left")
    return not over and g.signed == g.tried > 5 and w.least < top


def stock(w, text, h, sets, made=False, K=4, rounds=2):
    w.ar = Full()
    l = made and List(w, [h], C=())
    g = l.make() if made else Group(w, h, C=()).dealt()
    ok = not made or l.show(g, Taker(w, l.lst, h, count=True)) and l.show(g, Taker(w, l.lst, h))
    for M, S in sets * rounds:
        if h["form"] == "white":
            g.white(S, most=K)
            continue
        if made:  # a batch that one signer never deals
            q = g.request(M, S, K)
            [g.p[i].deal(by="lead", **q) for i in M if i != S[0]]
            ok = ok and sum(map(bool, give_up(g, q))) == len(M) - 1
        g.drain((M, S), K=K, most=K)
    print(f"    {text}: {g.signed} signatures pass the stock verifier in {g.tried} sessions")
    return ok and g.signed >= .8 * g.tried > 5


HONEST = [on(honest, "two sizes", head(sizes=TWO), PAIRS + FULL), on(honest, "split rule", head(sizes=[(3, "split"), (4, "split")]), ONE + PAIRS), on(honest, "both rules", head(sizes=BOTH), ONE + FULL),
          on(honest, "more candidates", head("many", form="cands"), FULL), on(honest, "the same, split rule", head("many", [(3, "split")], "cands"), ONE, top=1.8),
          on(honest, "half a helper", head("broad", form="half"), FULL, K=2), on(honest, "no dealer", forms(False), FULL, True, 2), on(honest, "Whiteout, no dealer", forms(True), ONE, True, 2),
          on(stock, "3 of 5, two sizes", head("one", TWO), PAIRS[:1] + FULL[:1]), on(stock, "3 of 5, both rules", head("one", BOTH), ONE[:1] + FULL[:1]),
          on(stock, "3 of 5, more candidates", head("wide", form="cands"), FULL[:2]),
          on(stock, "13 of 25, half a helper", head("second", [(25, "merge")], "half", 13, 25, 12), [(list(range(1, 26)), list(range(1, 14)))], K=8, rounds=1),
          on(stock, "3 of 5, no dealer, with Void", forms(False, row="one"), FULL[:2], True), on(stock, "Whiteout, 2 of 3, no dealer", forms(True, row="frugal", T=2, N=3, f=1), [(0, [1, 2]), (0, [2, 3])], True),
          *[on(f, white, 0) for f in (lost_place, false_t) for white in (False, True)]]  # these plays with no lie and no crash sign
HALF = head("broad", form="half")
pair = lambda rule, text, f, *a: [(rule, text, [on(f, False, *a)]), ("w " + rule, text + ", in Whiteout", [on(f, True, *a)])]
TABLE = [
    ("least size", "twice the least merged size exceeds N + f: the width falls", [on(small_apart, head(sizes=[(3, "merge"), (5, "merge")]))]),
    ("shares", "the shares sum to 1 or less: the same", [on(spend, head(sizes=BOTH, merge=1, split=1), ONE, FULL[:1])]),
    ("no share below zero", "no share is below zero: the same", [on(spend, head(sizes=BOTH, merge=2, split=-1), FULL[:1])]),
    ("sums for half", "half a helper takes sums: the same", [on(spend, head(form="half", ledger="weights"), FULL[:1])]),
    ("weights for sizes", "several sizes take weights: the same", [on(spend, head(sizes=BOTH, ledger="sums"), ONE, FULL[:1])]),
    ("limit under stop", "each limit lies under 2^63: the same", [on(spend, head(sizes=TWO, unit=2**64), FULL[:1]), on(spend, head(unit=2**59), FULL[:1])]),
    ("row from head", "the row comes from the head: the same", [on(spend, head(), FULL[:1], row="deep")]),
    ("size from set", "m is the size of M: the same", [on(spend, head(sizes=TWO), PAIRS[:1], m=5)]), ("size listed", "the head lists it: the same", [on(small_apart, head(sizes=TWO))]),
    ("rule from size", "it fixes the rule: the same", [on(small_apart, head(sizes=BOTH), rule="merge")]), ("triple size", "a triple holds a listed size: the same", [negative]),
    ("own ledger", "the split rule reads the own ledger: the same", [reset]), ("both parts", "room in both parts: the same", [on(spend, head("lean", TWO), FULL[:1])]),
    ("split limit", "the split limit is divided by N - f: the same", [on(spend, head(sizes=[(3, "split")]), ONE)]), ("triple with size, stored size", "Settle matches m and charges at the stored m: the same", [lighter]),
    ("helpers pay", "helpers pay under the split rule: the same", [on(spend, head(sizes=[(4, "split")]), PAIRS)]), ("no restore", "no restore under the split rule: the same", [rolling]),
    ("g from least", "g from the least size: the same", [one_turn]), ("filter", "the filter on candidates: the same", [on(spend, head("many", form="cands"), FULL[:1])]),
    ("half weight", "the first part counts T - f pieces: the same", [on(spend, head(form="half"), FULL[:1])]), ("pad place", "a pad names its place: the same", [on(spend, HALF, FULL[:1], K=4)]),
    ("pad batch", "a pad names its batch: the same", [on(spend, HALF, FULL[:1])]), ("helper tags", "the tags of half helpers: the same", [lambda w: (g := Group(w, HALF).dealt(), [g.drain(x, only=True) for x in FULL], g.over())[-1]]),
    ("void rid", "Void forms the name: the same", [on(void, "name")]), ("void nonce", "it needs the nonce: the same", [on(void, "after")]), ("void drops", "it drops the nonce: the same", [on(void, "first")]),
    ("void writes", "it writes: the same, on a source that repeats", [on(void, "restart")]), ("void place, void writes", "the own place and the write: the same, with two processes", [on(void, "place")]),
    ("room first, lead tests room", "room is tested before the nonce goes, and by the coordinator: a party that never signed has no room", [on(one_signer, "full")]),
    ("hello shows both", "Hello shows both ledgers: the same", [on(lost_settle, [[3, 4, 5]])]),
    ("split has void", "a split size has Void: the same, on Deals that are lost", [on(one_signer, "lost", False)]), ("void before hello", "Void comes before a new Hello: the same", [on(one_signer, "lost")]),
    ("kept for each maker", "reports are kept until each maker has shown its ledger: the same", [on(lost_settle, [[3, 4, 5], [1, 2, 3]])]),
    ("void requester", "Void serves the requester of Hello: the same, at m = N", [on(other_requester, "void")]), ("deal requester", "Deal does too: the same", [on(other_requester, "deal")]),
    ("spent by sums", "spent reads the sums alone: a fresh key is erased", [early_end]),
    *pair("held by number", "names are held with the number: no key is published", unpublished, "host"), *pair("no deal on made", "no message of a dealer on such a head: the same", unpublished, "plant"),
    *pair("name at door", "the host forms the name of a dealer's record: the same", unpublished, "name"),
    *pair("offer origin", "an offer needs such a head: the same, once three runs have spent the cap", unpublished, "origin"), ("head in request", "the request for an offer names the head: an honest party is named", [wrong_form]),
    *pair("list at holder", "T of head and list, at a holder: the key", low_list), ("list at taker", "the same at a verifier: a key of the cheaters is taken", [on(own_key, False)]),
    ("w list at taker", "the same in Whiteout", [on(own_key, True)]), *pair("rho from domain", "rho is formed: a matrix of chance 2^-12 in one run", picked_rho),
    *pair("count on disk", "the count lies on disk: more keys than the cap", reruns), *pair("whole piece", "a piece has the whole width: an opened piece is too narrow", made),
    *pair("head of offer", "an offer opens under its own head: the same", other_head), ("ring of dealings", "dealings lie modulo p: s1 modulo 3", [modulo_q]),
    *pair("disk first", "the disk before the signature: a published key cannot sign", lost_place, "crash"), *pair("publish on all", "all N before it is published: the same", lost_place, "restart"),
    ("own context, own statement", "a context and a statement of its own: Flurry's verifier takes a key whose width falls", [on(weaker, False, "flurry")]),
    *pair("head at taker", "the own head: such a key is taken", weaker, "own"),
    *pair("name formed", "the name is formed from t: honest runs give no signature", false_t), *pair("no enter", "no step forms the first state again: the width falls", enter),
    ("no flurry session", "no session of Flurry: the same", [both_protocols]), ("w own context", "a context of its own, in Whiteout: a key of the cheaters is taken", [signed_elsewhere]),
    ("w distinct signers", "distinct signers: the same", [on(own_key, True, True)]), ("w coins count", "coins hash the count: the width falls, on a source that repeats", [on(stuck, "drain")]),
    ("w one count", "one count for all heads: the same", [on(stuck, "heads")]),
    ("w coins list", "they hash the list: the same", [on(stuck, "lists")]), ("w own gid", "the own seed hashes gid: both keys, on such a source", [on(stuck, "two")]),
    ("w coins secret", "coins hash a lasting secret: the key, on a source that is read", [on(stuck, "one")]), ("w own secret", "the own seed does too: the same", [on(stuck, "one")]),
    ("w all contribute", "all contribute: the width falls", [false_share]), ("w pair secret", "a pair seed hashes a secret of the pair: the same", [open_masks]),
]
IDLE = [("reserve", "the reserve for candidates", [on(spend, head("many", form="cands"), FULL)]), ("pad ends", "both numbers in a pad", [on(spend, HALF, FULL, K=2)]),
        ("void place", "the own place, alone", [on(void, "place")]), ("all contribute", "all N as makers", [few_makers]), ("keys for kid", "pair keys for one key", [on(two_keys, False)]),
        ("w pair gid", "gid in a pair seed", [on(two_keys, True)]),
        ("joins", "the test on joins", [on(spend, head(r, TWO, form, ledger=x), PAIRS + FULL) for r, form in (("broad", "half"), ("many", "cands")) for x in ("weights", "sums")]
         + [on(spend, head("broad", [(4, "split")], "half"), PAIRS)]),
        ("sums for candidates", "sums for more candidates", [on(spend, head("many", form="cands", ledger="weights"), FULL)]),
        ("triple with size", "the match on m at Settle, alone", [lighter]), ("stored size", "the weight of the stored m, alone", [lighter]),
        ("room first", "room before the nonce goes, alone", [on(one_signer, "full"), on(one_signer, "lost")]), ("lead tests room", "the test of the coordinator on room, alone", [on(one_signer, "full")]),
        ("own context", "the context of a vouch, alone", [on(weaker, False, "flurry")]), ("own statement", "its statement, alone", [on(weaker, False, "flurry")])]

if __name__ == "__main__":
    good = []

    def check(text, ok):
        good.append(bool(ok))
        print("ok  " if ok else "FAIL", text, flush=True)

    controls(check, TABLE, IDLE, HONEST, World)
    print(f"{sum(good)} of {len(good)} checks hold")
    sys.exit(0 if all(good) else 1)
