"""Plays on Tables A and B of proofs/whiteout-helped.md, against operators, hosts, processes and a coordinator that take messages and make the tests of these tables.

Run:  python3 helped_operator_inputs.py
Plays run at 2 of 5 with four makers, or for m = N at 2 of 3, with f = 1, on linear forms with one root. A play on an operator works if the charges of complete requests pass the limit of Lemma 1, or on the other outcome that its row names.
A play on the coordinator works if an honest ledger lies a reserve or more above the true sum, a batch that has room does not start, few or no signatures come, a recovery does not end, or an honest party is named.
"""
import sys
from contextlib import suppress

from _whiteout_variants_lead import head
from _whiteout_variants_values import Full
from _helped_lead import Crash, Lead, Links
from _helped_operator import FIVE, Field, Key, Op
from _inputs_kit import H, Refused, controls

OLD, NEW, S = [1, 2, 3, 4], [1, 2, 3, 5], [1, 2]
on = lambda f, *a, **k: (lambda w: f(w, *a, **k))


def twice(w, move, before=None, width=False, **k):
    """The makers 1 to 4 spend most of the limit. After the move, 1, 2, 3 and 5 spend what they have room for."""
    g = Key(w, **k).dealt()
    if not g.ready:
        return False
    kept = before and before(g)
    g.wear(OLD, S, .7)
    move(g, kept) if before else move(g)
    g.wear(NEW, S)
    if width and g.lost():
        print(f"    the true sum is {max(g.true) / g.top():.2f} of the limit, and the width falls: {g.over()}")
    return g.lost()


def both(g, **k): g.recover(2), g.recover(3, **k)
def says(g, o, req, states, to=3, kid=None): return g.op[o].word(kind="answer", kid=kid or g.kid, digest=H(g.terms()), to=to, req=req, states=states)
def for_other(g): both(g, more=lambda req: [says(g, 1, req, {2: False})])
def forged(g): both(g, more=lambda req: [dict(says(g, 1, req, {2: False}), by=2)])
def for_two(g, req): return g.op[1].word(kind="answer", kid=g.kid, digest=H(g.sites[3].terms[g.kid]), to=3, req=req, states={1: False, 2: False})


def other_ops(g):
    """The terms of operator 3 give place 2 to the corrupt operator 1."""
    both(g, more=lambda req: [for_two(g, req)])


def relayed(g):
    """The same terms. Operator 1 asks the others on their own terms, under the name of the request in hand, and hands the answers on."""
    via = lambda req, os: [x for o in os for x in [g.op[o].answer(**g.op[1].word(kind="ask", kid=g.kid, digest=H(g.sites[o].terms[g.kid]), to=o, req=req))] if x]
    g.recover(2, more=lambda req: via(req, [3]))
    g.recover(3, more=lambda req: via(req, [4, 5]) + [for_two(g, req)])


def ended(g, i, M=OLD):
    """A batch with Confirm. It gives the notice."""
    b = g.batch(g.request(M, S, 1))
    x = b and g.confirm(b, i)
    b and g.close(b)
    return x


def early(g):
    """An earlier recovery of 3, whose answers the network keeps."""
    g.back(3)
    got = g.ask(3)
    g.count(3, got), g.boot(3), g.tell(ended(g, 3))
    return got


def replay(g, got): both(g, hold=[2], more=lambda req: got)
def second_key(g): return Key(g.w, sites=g.sites).dealt()


def from_other_key(g, k):
    """Operator 1 asks operator 2 on a second key, under the name of the request of 3."""
    both(g, hold=[2], more=lambda req: [k.op[2].answer(**k.op[1].word(kind="ask", kid=k.kid, digest=H(k.terms()), to=2, req=req))])


def stranger(g):
    """A request that no operator sent."""
    both(g, hold=[2], more=lambda req: [x for x in [g.op[2].answer(**dict(g.op[1].word(kind="ask", kid=g.kid, digest=H(g.terms()), to=2, req=req), by=3))] if x])


def late(g, again):
    g.back(3)
    got = g.ask(3)
    g.bar(3), g.recover(2)
    again and g.back(3)
    g.count(3, got), g.boot(3)


def ask_first(g):
    got = g.ask(3)
    g.recover(2), g.back(3), g.count(3, got), g.boot(3)


def at_once(g):
    g.back(2), g.back(3)
    got = g.ask(2), g.ask(3)
    g.count(2, got[0]), g.count(3, got[1]), g.boot(2), g.boot(3)


def two_processes(g):
    old = g.op[2]
    g.op[2] = Op(g.w, 2, old.site)
    g.recover(2)
    g.op[2] = old
    g.recover(3)


def no_turn(g): g.recover(2), g.back(3), g.boot(3)
def no_ask(g): g.back(2), g.boot(2), g.back(3), g.boot(3)
def lost_entry(g): g.recover(2), g.sites[2].entry.clear(), g.recover(3)
def lost_store(g): g.recover(2), g.sites[2].entry.clear(), g.sites[2].terms.clear(), g.op[2].take(terms=g.terms()), g.recover(3)
def bar_on_loss(g): g.recover(2), g.sites[2].entry.clear(), g.bar(2), g.recover(3)
def old_store(g): (lambda copy: (g.recover(2), g.op[2].reload(copy=copy), g.recover(3)))(dict(g.sites[2].entry))
def barred(g): g.recover(2), g.bar(2), g.recover(3)
def timed(g): g.recover(2), g.op[2].timer(kid=g.kid, i=2), g.recover(3)


def crash(g):
    g.recover(2)
    g.op[3].crash = True
    g.back(3)
    g.op[3] = Op(g.w, 3, g.sites[3])
    g.boot(3)


def idle_process(g):
    old = g.p[3]
    g.boot(3)
    return old


def old_deals(g, old):
    g.recover(2), g.back(3)
    g.p[3] = old


def falls_to_idle(g, old):
    """The store falls back to the state that an idle process holds."""
    g.recover(2)
    g.hosts[3].disk[g.kid], g.p[3] = g.sites[3].copies[0], old


def slow_copy(g, kept):
    """The copy of the backup is slow, and other steps run before the disk changes."""
    x = []
    kept and g.recover(2)
    g.op[2].slow = lambda: (kept or g.count(2, g.ask(2)), g.boot(2), x.append(ended(g, 2)), kept or g.tell(x[0]), [p.end() for p in g.sites[2].running.get((g.kid, 2), [])])
    g.back(2), kept and g.tell(x[0]), g.boot(2), g.recover(3)


def two_restores(g, how):
    """A second process of the operator (or the same one) restores the place and sees it recover, while the first one is slow, is slow and the entries are lost, or has ended with its copy under way."""
    first = g.op[2]

    def second():
        g.op[2], first.crash = first if how == "same" else Op(g.w, 2, first.site), how == "flight"
        how in ("lost", "same") and g.op[2].reload(copy={})
        g.recover(2), g.tell(ended(g, 2)), [p.end() for p in g.sites[2].running.get((g.kid, 2), [])]
    setattr(first, "flying" if how == "flight" else "slow", second)
    g.back(2), g.boot(2), g.recover(3)


def word_waits(g, how):
    """A write of 2 fails just after the mark of a restore. A start takes up its word while the copy is slow, is slow and the entries are lost, or is under way after its process has ended."""
    first = g.op[2]

    def write():
        g.hosts[2].disk[g.kid] = first.site.copies[-2]
        r = g.p[2].hello(by="lead")
        g.p[2].deal(by="lead", kid=g.kid, M=OLD, S=S, K=1, n=[r["n"]] * 4, ledger=r["ledger"])

    def start():
        if how == "flight":
            g.op[2], first.crash = Op(g.w, 2, first.site), True
        how == "lost" and first.reload(copy={})
        g.boot(2), g.count(2, g.ask(2)), g.boot(2), g.tell(ended(g, 2)), [p.end() for p in first.site.running.get((g.kid, 2), [])]
    first.marked = write
    setattr(first, "flying" if how == "flight" else "slow", start)
    g.back(2), g.boot(2), g.recover(3)


def race(g):
    n = g.op[3].begin(kid=g.kid, i=3)
    g.recover(2), g.back(3), g.boot(3, n)


def false_notice(g):
    g.recover(2)
    g.tell(dict(kid=g.kid, i=2, rid=H("x"), name=g.state(2)[1], tag=bytes(32)))
    g.recover(3)


def neighbour(g):
    """The operator of 2 also keeps the corrupt place 1, whose process writes a notice for 2."""
    g.recover(2)
    g.tell(dict(kid=g.kid, i=2, rid=H("x"), name=g.state(2)[1], tag=g.w.F(g.p[1].path, "notice", g.kid, 2, H("x"), g.state(2)[1])))
    g.recover(3)


def slow_notice(g):
    g.recover(2)
    x = ended(g, 2)
    g.recover(2), g.tell(x), g.recover(3)


def alone(g):
    """2 deals by itself, on made-up nonces."""
    g.recover(2)
    r = g.p[2].hello(by="lead")
    q = dict(kid=g.kid, M=NEW, S=[1, 3], K=1, n=[r["n"] if j == 2 else H(j) for j in NEW], ledger=r["ledger"])
    g.p[2].deal(by="lead", **q)
    g.tell(g.p[2].confirm(rid=H("request", q), tags={j: bytes(32) for j in NEW if j != 2}))
    g.p[2].settle(triple=(H("request", q), (1, 3), 1, 4), R={})
    g.recover(3)


def first_batch(g):
    b = g.batch(g.request(OLD, [1, 2, 3], 1))
    g.close(b)
    return b


def same_seed(g, b):
    """The old request and the old tags end both recoveries."""
    for i in (2, 3):
        g.recover(i)
        if i in g.p:
            g.p[i].hello(by="lead"), g.p[i].deal(by="lead", **b["q"]), g.tell(g.confirm(b, i))


def replica(g, listen=True, ends=False):
    """The store falls back to an old replica under a live process, whose next write fails."""
    for i in (2, 3):
        g.hosts[i].disk[g.kid] = g.sites[i].copies[0]
        r = g.p[i].hello(by="lead")
        g.p[i].deal(by="lead", kid=g.kid, M=NEW, S=S, K=1, n=[r["n"]] * 4, ledger=r["ledger"])
        if ends:  # the operator takes the word, and its process ends
            g.op[i].hear()
            g.op[i].crash, g.op[i] = True, Op(g.w, i, g.sites[i])
        listen and g.op[i].listen()
        if g.state(i)[0] == "mark":
            g.count(i, g.ask(i)) or g.bar(i)
        g.boot(i)


def new_terms(g):
    g.recover(2)
    [op.take(terms=g.terms(named=[3])) for op in g.op.values()]
    g.recover(3)


def other_disk(w):
    """Rule 1 names place 5, whose operator also keeps place 3. The slot of 5 takes old copies of both in turn."""
    g = Key(w, owner={5: 3}, rule=1, named=[5]).dealt()
    g.wear([1, 2, 3, 5], [1, 3], .95)
    for _ in range(4):
        if not (g.back(5, of=3) and g.boot(5) and g.back(5) and g.boot(5)):
            return False
        q = g.request([1, 3, 4, 5], [1, 3], 8)
        got = {i: g.p[i].deal(by="lead", **q) for i in (1, 4, 5)} if q else {}
        g.back(5, of=3)
        got[3] = q and g.p[3].deal(by="lead", **q)
        if None in got.values():
            break
        b = dict(q=q, rid=H("request", q), got=got, S=[1, 3], m=4)
        [g.p[i].admit(rid=b["rid"], tags={j: got[j]["tags"][i] for j in (4, 5)}) for i in (1, 3)]
        [g.session(b, k) for k in range(8)]
    return g.lost()


def unknown(w):
    """Nobody is corrupt. A process does not learn the outcome of its write."""
    g = Key(w, C=(), rule=1, named=[2]).dealt()
    g.p[3].blind = True
    g.batch(g.request(OLD, S, 1))
    return not g.boot(3)


def named_lost(w):
    """Nobody is corrupt. A named place loses its entry."""
    g = Key(w, C=(), rule=1, named=[2]).dealt()
    g.sites[2].entry.clear()
    return not g.recover(2)


def split(w):
    """A head with one split size, and restores in turn."""
    g = Key(w, head(sizes=((4, "split"),), T=2, N=5, f=1)).dealt()
    for n in range(40):
        i = 2 + n % 4
        g.recover(i)
        b = g.batch(g.request(sorted({1, i, 2 + (n + 1) % 4, 2 + (n + 2) % 4}), [1, i], 4))
        if b:
            g.tell(g.confirm(b, i)), [g.session(b, k) for k in range(4)], g.close(b)
    return g.over()


def deadlock(w):
    """Nobody is corrupt. Two places mark at once, and then ask in turn."""
    g = Key(w, C=()).dealt()
    g.back(2), g.back(3)
    got = g.ask(2), g.ask(3)
    [g.count(i, x) or g.bar(i) for i, x in zip((2, 3), got)]
    return not any(g.recover(i) for i in (2, 3, 2, 3))


# the coordinator
def lead(w, h=FIVE, C=(1,)):
    g = Key(w, h, C).dealt()
    x = Links(g)
    return g, x, Lead(x, g.rec, g.kid, lambda msg, v, ch, z: w.ar.assemble(g.rec, g.rec["pk"], msg, v, ch, z, g.ring("p"), g.s1))


def waste(g, c, places=1):
    """True if an honest ledger with its reserves lies a reserve or more above the true sum, once the coordinator has done all that it does."""
    c.links.cut = lambda *a: False
    c.tidy()
    P, books = g.rows()["P"], [x.disk[g.kid][1][1]["merge"] for i, x in g.hosts.items() if i not in g.C]
    return max(max(U) / g.h["unit"] + P * sum(t[2] for t in O) for U, O in books) - max(c.spent) >= places * P


def shows(w, what, h=FIVE, signers=(2, 3)):
    """The Hellos of party 1 show large sums, a triple of no batch, or a triple that was settled."""
    g, x, c = lead(w, h)
    b = c.run(signers, 8 if what == "kept" else 4)
    more = dict(sums=lambda U, O: ((int(.8 * g.top() * h["unit"]),) * 2, O), made=lambda U, O: (U, O | {(H("x"), tuple(signers), 4, c.m)}), kept=lambda U, O: (U, O | {b["t"]}))[what]
    x.lie = lambda name, m, r: dict(r, ledger=more(*r["ledger"])) if name == "hello" else r
    [c.run(signers, 2) for _ in range(4)]
    x.lie = lambda name, m, r: r
    return waste(g, c)


def unreported(w):
    """Nobody is corrupt. A signer restarts before Close, so all makers pay the reserve. No later batch starts."""
    g, x, c = lead(w, C=())
    b = c.open([2, 3], 4)
    c.sign(b, 0), g.boot(3), c.close(b["t"])
    return not any([c.run([2, 3], 2) for _ in range(4)])


def near(w):
    """Nobody is corrupt. Near the limit, a batch of four places ends after one, and the next batch has room once this one is settled."""
    g, x, c = lead(w, C=())
    while max(c.spent) < .75 * g.top() and c.run([2, 3], 1):
        pass
    return c.run([2, 3], 4, 1) and not c.run([2, 3], 4, 1)


def at_count(w):
    """Helper 1 follows the code for two batches, and then shows sums at the count."""
    g, x, c = lead(w)
    c.run([2, 3], 4, 1), c.run([2, 3], 1)
    x.lie = lambda name, m, r: dict(r, ledger=(c.d["U"], r["ledger"][1])) if name == "hello" else r
    c.run([2, 3], 1)
    x.lie = lambda name, m, r: r
    return waste(g, c)


def old_triples(w):
    """Helper 1 shows the triple of the last batch until a Settle with no reports has come, so it stays a maker. Last, it shows sums at the count, up to 0.9 of the limit."""
    g, x, c = lead(w)
    old, done, sums = [], set(), []

    def lie(name, m, r):
        name == "settle" and not m["R"] and done.add(m["triple"])
        if name != "hello" or not r:
            return r
        return dict(r, ledger=(tuple(min(u, int(.9 * g.top() * g.h["unit"])) for u in c.d["U"]) if sums else r["ledger"][0], r["ledger"][1] | set(old[-1:]) - done))
    x.lie = lie
    while max(c.spent) < .42 * g.top():
        old.append(c.run([2, 3], 4)["t"])
    c.run([2, 3], 1), sums.append(True)
    assert c.run([2, 3], 1) and 1 in c.last
    x.lie = lambda name, m, r: r
    return g, c, len(done)


def between(w, h):
    """Nobody is corrupt. A batch of eight places ends after the first Hello for the next request."""
    g, x, c = lead(w, h, ())
    b = c.open([2, 3], 8)
    [c.sign(b, k) for k in range(8)]
    b = c.meanwhile([2, 3], 1, b["t"])
    c.sign(b, 0), c.close(b["t"])
    return waste(g, c)


def behind(w, how):
    """At m = N, one holder pays a whole reserve alone, after a false tag or a restore. No later batch starts."""
    g, x, c = lead(w, THREE, (1,) * (how == "tag"))
    if how == "tag":
        x.lie = lambda name, m, r: dict(r, tags=dict(r["tags"]) | {3: bytes(32)}) if name == "close" else r
        c.run([1, 2], 4)
        x.lie = lambda name, m, r: r
    else:
        [c.run([2, 3], 2) for _ in range(3)], c.tidy()
        g.recover(3, [k for k, d in enumerate(g.sites[3].copies) if d[1][1]["merge"][1]][-1])
    return not any([c.run([2, 3], 1, want=[3]) for _ in range(4)])


def helper_tag(w, how):
    """Helper 1 gives party 3 a false tag of Deal."""
    g, x, c = lead(w)
    x.lie = lambda name, m, r: dict(r, tags=dict(r["tags"]) | {3: bytes(32)}) if name == "deal" and r else r
    if how in ("rank", "cap", "order"):
        signs = [a < b for a, _, b in [(c.signed, c.run([2, 3], 2, want=[1]), c.signed) for _ in range(16)]]
        return "".join("-+"[x] for x in signs) if how == "order" else sum(signs) < (1 if how == "rank" else 13)
    if how == "once":
        g.recover(5)
        x.lie = lambda name, m, r: dict(r, tags={j: bytes(32) for j in r["tags"]}) if name == "deal" else r
        c.run([2, 3], 2, want=[5])
        x.lie = lambda name, m, r: r
        x.cut = lambda i, name, m: i == 5
        c.run([2, 3], 2, want=[5])
        x.cut = lambda *a: False
        [c.run([2, 3], 2, want=[5]) for _ in range(6)]
        return g.state(5)[0] != "clear"
    if how == "confirm":
        g.recover(3)
        [c.run([2, 4], 1, want=[3]) for _ in range(4)]
        return g.state(3)[0] != "clear"
    [c.run([2, 3], 4) for _ in range(1 if how == "cost" else 4)]
    return waste(g, c, 2) if how == "cost" else not c.signed


def last_room(w):
    """Nobody lies until the count has room for fewer than four reserves. Then helper 1, as a place that recovers, gives party 3 a false tag of Deal."""
    g, x, c = lead(w)
    while c.limit(c.m, "merge")[0] - max(c.d["U"]) >= 4 * max(c.charge([c.P] * c.R, c.m, "merge")):
        c.run([2, 3], 1), c.flush()
    before = c.signed
    x.lie = lambda name, m, r: dict(r, tags=dict(r["tags"]) | {3: bytes(32)}) if name == "deal" and r else r
    [c.run([2, 3], 1, want=[1]) for _ in range(8)]
    return c.signed == before


def bad_helper(w, how):
    """Helper 1 is silent at each Deal, also as a place that recovers, or sends the correction of another place."""
    g, x, c = lead(w)
    turn = lambda r: dict(r, places=[dict(p, d=q["d"]) for p, q in zip(r["places"], r["places"][::-1])])
    x.lie = lambda name, m, r: (turn(r) if how == "false" else None) if name == "deal" and r else r
    [c.run([2, 3], 2, want=[1] * (how == "ranked")) for _ in range(6)]
    return not c.signed


def outbid(w):
    """At m = N, signer 1 settles at holder 3 by itself, with its own report at the reserve. No later batch starts."""
    g, x, c = lead(w, THREE)
    b = c.run([1, 2], 4, 1)
    got = {1: g.p[1].report(b["t"][0], [4 * c.P]), 2: next(o["body"] for i, name, o in x.log if (i, name) == (2, "close"))}
    g.p[3].settle(triple=b["t"], R={l: dict(rep=r["rep"], tag=r["tags"][3]) for l, r in got.items()})
    return not any([c.run([2, 3], 1) for _ in range(4)])


def counted_twice(w):
    """5 is away. Signer 1 reports the reserve, is taken at it, shows the triple again and then sums at the count."""
    g, x, c = lead(w)
    x.cut, seen = (lambda i, name, m: i == 5), []
    x.lie = lambda name, m, r: g.p[1].report(m["rid"], [4 * c.P]) if name == "close" else r
    t = c.run([1, 2, 3], 4, 1)["t"]
    x.lie = lambda name, m, r: dict(r, ledger=(tuple(c.charge([4 * c.P], 4, "merge")), r["ledger"][1])) if name == "hello" else r
    c.run([2, 3], 1, 0)
    x.lie = lambda name, m, r: dict(r, ledger=(r["ledger"][0], r["ledger"][1] | {t}) if seen.append(1) or len(seen) < 3 else (c.d["U"], r["ledger"][1])) if name == "hello" else r
    c.run([2, 3], 1, 0)
    return g.hosts[2].disk[g.kid][1][1]["merge"][0][0] > 6 * g.rows()["P"] * g.h["unit"]


def no_room(w):
    """Requests with no room raise the count, and party 1 then shows sums near the limit."""
    g, x, c = lead(w)
    while max(c.spent) < .72 * g.top():
        c.run([2, 3], 1)
    [c.run([2, 3], 8) for _ in range(2)]
    x.lie = lambda name, m, r: dict(r, ledger=((int((g.top() - 3) * g.h["unit"]),) * 2, r["ledger"][1])) if name == "hello" else r
    c.run([2, 3], 1, want=[1])
    x.lie = lambda name, m, r: r
    return waste(g, c)


def in_hand(w):
    g, x, c = lead(w, C=())
    [c.close(b["t"]) for b in c.both([2, 3], [3, 4], 4, (5, 1)) if b]
    return waste(g, c)


def silent_helper(w):
    g, x, c = lead(w)
    x.lie = lambda name, m, r: None if name == "deal" else r
    c.run([2, 3], 4)
    return waste(g, c)


def plain(w, h=FIVE, K=4, use=2, n=2):
    g, x, c = lead(w, h, ())
    [c.run([2, 3], K, use) for _ in range(n)]
    return waste(g, c)


def stops(w, at):
    g, x, c = lead(w, C=())
    x.stop = at
    try:
        b = c.open([2, 3], 4)
        c.sign(b, 0)
    except Crash:
        pass
    x.stop = None
    return waste(g, c.again())


def reports(w, how):
    g, x, c = lead(w)
    def lie(name, m, r):
        if name != "close":
            return r
        return g.p[1].report(m["rid"], [4 * c.P]) if how == "large" else dict(r, tags=dict(r["tags"]) | {4: bytes(32)})
    x.lie = lie
    c.run([1, 2, 3], 4, 1)
    return waste(g, c)


def missed(w, how):
    """A Settle does not reach a holder."""
    g, x, c = lead(w, C=())
    if how == "away":  # 5 takes the first triple from the request of a second batch, and is away for a time
        pair = c.both([2, 3], [2, 3], 6, (5, 1))
        [(c.sign(b, 0), c.close(b["t"])) for b in pair]
        x.cut = lambda i, name, m: i == 5
        c.run([2, 3], 1)
        return waste(g, c)
    c.run([2, 3], 6, 1)
    x.cut = lambda i, name, m: i == 4 and name == "settle"
    c.flush()
    return waste(g, c.again() if how == "restart" else c)


def outside(w):
    g, x, c = lead(w, C=())
    [(c.sign(b, 0), c.close(b["t"])) for b in c.both([2, 3], [2, 3], 6, (5, 1))]
    return waste(g, c)


def endless(w, i, n):
    """Nobody is corrupt. A place is restored to its state n, and its mark stands after four batches."""
    g, x, c = lead(w, C=())
    [(c.run([2, 3], 1), c.tidy()) for _ in range(12)]
    g.recover(i, n)
    [c.run([2, 3], 1, want=[i]) for _ in range(4)]
    return g.state(i)[0] != "clear"


def blames(w, how):
    g, x, c = lead(w)
    b = c.open([2, 3], 4)
    c.sign(b, 0)
    if how == "replay":
        x.swap = lambda i, name, out: next(o for j, n, o in x.log if (j, n) == (i, name)) if (i, name) == (2, "reveal") else out
    if how == "helper":
        b["got"][1]["places"][1]["d"] = b["got"][1]["places"][2]["d"]
    c.sign(b, 1, b"other" if how == "refusal" else b"m")
    return bool(c.named - {1})


def turns(w, rule):
    """Each place that may is restored in its turn, beside a cheater that follows the code, until the key is spent."""
    g = Key(w, rule=rule, named=[2] * (rule == 1)).dealt()
    done = 0
    for n in range(60):
        i = 2 if rule == 1 else 2 + n % 4
        M = sorted({1, i} | set([j for j in (2, 3, 4, 5) if j != i][n % 2:][:2]))
        g.recover(i, n=0)
        b = i in g.p and g.batch(g.request(M, [1, i], 2))
        if not b:
            break
        done += rule == 1 or bool(g.tell(g.confirm(b, i)))
        [g.session(b, k) for k in range(2)]
        g.close(b)
    print(f"    rule {rule}: {done} restores, and the true sum is {max(g.true) / g.top():.2f} of the limit, with {'less' if g.over() else 'no less'} than the promised variance left")
    return done > 20 and not g.lost() and not g.over()


def shuffle(w, h, owner):
    """Random steps of operators, with crashes, lost entries, failed writes, and answers and notices that come late or twice. It gives the largest number of places at which a live process can write on a restored disk before a batch is dealt, less g."""
    g = Key(w, h, owner=owner).dealt()
    r, N, m = w.rng, h["N"], h["sizes"][0][0]
    answers, notices, starts, stale, worst = [], [], [], set(), 0

    def fall(i):
        """The store falls back to the first disk under a live process, whose next write fails."""
        p, old = g.p.get(i), g.sites[g.owner[i]].copies[g.copy(i)]
        if p and p.up and p.last != old[1]:
            g.hosts[i].disk[g.kid] = old
            stale.add(i)
            with suppress(Refused):
                p.write()
    for _ in range(400):
        i, a = int(r.integers(2, N + 1)), int(r.integers(14))
        op = g.op[g.owner[i]]
        if a == 0:
            op.crash, was = r.random() < .2, g.hosts[i].disk[g.kid]
            other = lambda: (op.site.entry.pop((g.kid, i), None), op.site.open.pop((g.kid, i), None)) if r.random() < .2 else setattr(op, "crash", r.random() < .3)
            op.slow, op.flying = lambda: (g.count(i, g.ask(i)), g.boot(i)), lambda: (other(), g.recover(i, -1))
            op.marked = lambda: r.random() < .3 and fall(i)
            g.back(i)
            op.marked = op.slow = op.flying = None
            g.hosts[i].disk[g.kid] is was or stale.add(i)
            g.op[op.o] = Op(w, op.o, op.site) if op.crash else op
        elif a == 1: answers += g.ask(i)
        elif a == 2: g.count(i, [x for x in answers[-12:] if r.random() < .8])
        elif a == 3: g.bar(i)
        elif a == 4: g.boot(i)
        elif a == 5: notices and g.tell(notices[int(r.integers(len(notices)))])
        elif a == 6: starts.append((i, op.begin(kid=g.kid, i=i)))
        elif a == 7 and starts: (lambda j, n: n and g.boot(j, n))(*starts.pop())
        elif a == 8 and r.random() < .1: op.site.entry.pop((g.kid, i), None), op.site.open.pop((g.kid, i), None)
        elif a == 9: g.recover(i), stale.add(i)
        elif a == 10: fall(i)
        elif a == 11: op.listen()
        elif a >= 12:
            M = sorted([1] + sorted((j for j in g.p if j != 1 and g.p[j].up), key=lambda j: g.p[j].last[1]["merge"][0])[:m - 1])
            b = len(M) == m and g.batch(g.request(M, M[:h["T"]], 1))
            if b:
                stale -= set(M)
                notices += [x for j in M[1:] for x in [g.confirm(b, j)] if x and x["name"]]
                g.close(b)
        worst = max(worst, sum(any(p.up and p.last == g.hosts[j].disk[g.kid][1] for p in g.sites[g.owner[j]].running.get((g.kid, j), [])) for j in stale))
    return worst - (2 * m - N - h["f"] - 1)


def random_steps(w):
    cases = [(FIVE, ()), (FIVE, {3: 2}), (head(sizes=((6, "merge"),), T=3, N=7, f=2), ())]
    over = [sum(shuffle(Field(n, drop), *x) > 0 for x in cases for n in range(30)) for drop in ((), ["op silence counts"])]
    print(f"    random steps of operators at g = 1 and 2: more than g places run on a restored disk in {over[0]} of 90 runs, and in {over[1]} if silence does not count")
    return over[0] == 0 < over[1]


def stock(w):
    """At full size, with an honest coordinator, a restart of it and a restore."""
    w.ar = Full()
    g, x, c = lead(w, head("one", ((4, "merge"),), T=2, N=5, f=1), ())
    c.run([2, 3], 4)
    g.recover(2, 0)
    marked = g.state(2)[0] == "turn"
    c.run([2, 4], 4, want=[2])
    n = c.signed, c.tried
    c = c.again()
    c.run([3, 5], 4)
    print(f"    2 of 5 with four makers: {c.signed + n[0]} signatures pass the stock verifier in {c.tried + n[1]} sessions")
    return marked and g.state(2)[0] == "clear" and c.signed + n[0] >= 9 and not c.named and not waste(g, c)


def hoard(w):
    g, c, shown = old_triples(w)
    while c.run([2, 3], 1):
        pass
    print(f"    beside a helper that shows {shown} old triples and then sums at the count, the true sum is {max(c.spent) / g.top():.2f} of the limit")
    return shown > 5 and max(c.spent) > .9 * g.top()


def calm(w):
    g, x, c = lead(w)
    n = 0
    while c.run([1, 2, 3][n % 2:], 2):
        n += 1
    print(f"    an honest coordinator: {n} batches, {c.signed} sums pass, and the true sum is {max(c.spent) / g.top():.2f} of the limit")
    return c.signed == c.tried > 40 and not c.named and not waste(g, c)


LOST, MORE = ": the count is lost", ": an honest ledger lies a reserve above the true sum"
t = lambda move, **k: [on(twice, move, **k)]
THREE = head(sizes=((3, "merge"),), T=2, N=3, f=1)
MOVED = {3: dict(ops={1: 1, 2: 1, 3: 3, 4: 4, 5: 5})}
ODD = t(other_ops, odd=MOVED)
FLIGHT = t(lambda g: two_restores(g, "flight")) + t(lambda g: word_waits(g, "flight"))
TABLE = [
    ("op named at most g", "at most g places are named (a careless caller)" + LOST, t(both, rule=1, named=[2, 3])), ("op terms once", "terms are stored once (a careless caller)" + LOST, t(new_terms, rule=1, named=[2])),
    ("op named", "rule 1 restores named places only (a careless caller)" + LOST, t(both, rule=1, named=[2])), ("op own disk, op own disk at start, op one process", "the disk bears the number of the place at a restore and at a start, with one process for a place" + LOST, [other_disk]),
    ("op same terms, op terms in answer", "a request needs the same terms, with the terms in its answer (a careless caller)" + LOST, ODD),
    ("op store apart", "no restore reaches the entries" + LOST, t(no_ask)), ("op reads store", "entries are read in the step" + LOST, t(two_processes)),
    ("op missing entry", "a missing entry is a mark" + LOST, t(lost_entry)), ("op entry with first disk", "a clear entry comes with the first disk only" + LOST, t(lost_store)),
    ("op seeds apart", "seeds do not return" + LOST, t(same_seed, before=first_batch)),
    ("op mark first", "the mark comes before the disk changes" + LOST, t(crash)), ("op ends processes, op one process", "older processes end, at a restore and at a start" + LOST, t(old_deals, before=idle_process)),
    ("op one process", "they end at a start" + LOST, t(falls_to_idle, before=idle_process) + t(falls_to_idle, before=idle_process, rule=1, named=[2])),
    ("op words before start", "their words are taken first" + LOST, t(lambda g: replica(g, False))),
    ("op word stored", "a word is stored" + LOST, t(lambda g: replica(g, ends=True)) + t(lambda g: replica(g, ends=True), rule=1, named=[2])),
    ("op open mark", "an open mark bars other steps" + LOST, t(lambda g: slow_copy(g, False)) + t(lambda g: slow_copy(g, True))), ("op one restore", "one restore in hand" + LOST, t(lambda g: two_restores(g, "slow")) + t(lambda g: word_waits(g, "slow"))),
    ("op missing waits", "also on a missing entry" + LOST, t(lambda g: two_restores(g, "lost")) + t(lambda g: two_restores(g, "same")) + t(lambda g: word_waits(g, "lost"))),
    ("op no copy in flight, op end waits for copies", "no copy is under way at a restore, with the wait for copies at an end" + LOST, FLIGHT),
    ("op store never back", "the entries are never set back" + LOST, t(old_store)), ("op no turn on split", "no turn under a split size: the width falls", [split]),
    ("op clear under rule 1", "rule 1 writes a missing entry again: an honest place is silent for good", [named_lost]),
    ("op ends starts", "starts under way end" + LOST, t(race)), ("op failed write", "a failed write counts as a restore" + LOST, t(replica) + t(replica, rule=1, named=[2])),
    ("op reads link", "the link on the disk spares a place: an honest place is silent for good", [unknown]),
    ("op ask after mark, op mark stands", "the request follows the mark, with the test that this mark stands" + LOST, t(ask_first)), ("op fresh request", "its name is fresh" + LOST, t(replay, before=early)),
    ("op mark counts", "a mark with no turn counts" + LOST, t(at_once)), ("op answer signed", "the link authenticates an answer" + LOST, t(forged)),
    ("op this request", "an answer repeats the name" + LOST, t(replay, before=early)), ("op key in answer, op terms in answer, op receiver in answer", "it names key, terms and receiver" + LOST, t(from_other_key, before=second_key)),
    ("op terms in answer, op receiver in answer", "it names terms and receiver (a careless caller)" + LOST, t(relayed, odd=MOVED)),
    ("op named operator", "it speaks for the places of its sender" + LOST, t(for_other)), ("op silence counts", "silence counts" + LOST, t(lambda g: both(g, hold=[2]))),
    ("op own places", "own places count" + LOST, t(both, owner={3: 2})), ("op at most g", "at most g recover" + LOST, t(both, width=True)),
    ("op mark stands", "the mark of the request still stands" + LOST, t(lambda g: late(g, False)) + t(lambda g: late(g, True))),
    ("op bar without turn, op bar ends processes", "a bar replaces no turn, and follows the end of all processes" + LOST, t(barred)), ("op no start on bar", "no start on a bar" + LOST, t(lambda g: (both(g), g.boot(3)))),
    ("op no start without turn", "no start on a mark with no turn" + LOST, t(no_turn)), ("op tags first", "the notice follows the tags" + LOST, t(alone)),
    ("op own path", "it comes from an own process" + LOST, t(false_notice)), ("op path of place", "on a path of this place" + LOST, t(neighbour, owner={1: 2})),
    ("op name in notice", "it holds the name of the mark" + LOST, t(slow_notice)),
    ("op fresh name", "each restore has a fresh name" + LOST, t(slow_notice)), ("op no timer", "no time clears a mark" + LOST, t(timed)),
    ("op bar not counted", "answers do not count a bar: no place gets a turn", [deadlock]),
    ("co sums", "sums lie within the count" + MORE, [on(shows, "sums")]), ("co triples", "triples do" + MORE, [on(shows, "made"), on(shows, "kept")]),
    ("co stops when short", "no request on fewer than m such Hellos" + MORE, [on(shows, "sums", THREE)]),
    ("co settles again", "Settle again for a triple that a Hello shows" + MORE + ", or a recovery does not end", [on(missed, "once"), on(endless, 4, 1)]),
    ("co other sets", "other sets of reports" + MORE, [on(reports, "tag")]), ("co within figure", "reports within the figure first" + MORE, [on(reports, "large")]),
    ("co keeps for each holder", "replies are kept for each holder" + MORE, [on(missed, "away")]), ("co replies on disk", "they lie on disk" + MORE, [on(missed, "restart")]),
    ("co stores first", "the request is stored before it leaves" + MORE, [on(stops, "deal")]), ("co closes at restart", "Close after a restart" + MORE, [on(stops, None)]),
    ("co closes failed deal", "Close after a failed Deal" + MORE, [silent_helper]), ("co closes after use", "Close after the last place" + MORE, [plain]),
    ("co forwards at peak", "openings go on when the peak test fails" + MORE, [on(plain, head("many", ((4, "merge"),), T=2, N=5, f=1), 8, 8, 5)]),
    ("co one in hand", "one request in hand for a holder" + MORE, [in_hand]), ("co tests room", "room is tested first" + MORE, [no_room]),
    ("co closes at lost signer", "Close at a lost signer: an honest ledger lies two reserves above the true sum", [on(helper_tag, "cost")]),
    ("co other helpers", "other helpers after a failure: no signature, or a recovery does not end", [on(helper_tag, "sign"), on(helper_tag, "confirm"), on(bad_helper, "silent"), on(bad_helper, "false")]),
    ("co rank is lost", "a place that recovers loses its rank (room for three reserves is left): no signature", [last_room]),
    ("co rank is lost, co rank has a cap", "a place that recovers loses its rank, with the cap: none of 16 batches signs", [on(helper_tag, "rank")]),
    ("co rank returns", "the rank returns once a batch has served: a recovery does not end", [on(helper_tag, "once")]),
    ("co rank has a cap", "the rank has a cap: under 13 of 16 batches sign, or none of 6", [on(helper_tag, "cap"), on(bad_helper, "ranked")]),
    ("co reserve adds once", "a triple adds its reserve once: honest sums pass all reserves", [counted_twice]),
    ("co holds settle", "no first Settle while a request is in hand" + MORE, [on(between, FIVE), on(between, THREE)]),
    ("co raises when short", "the count may take a whole reserve: no batch starts", [on(behind, "tag"), on(behind, "restore"), outbid]),
    ("co settles first", "Settle before Hello: a batch that has room does not start", [near]),
    ("co count grows", "the count grows at Settle" + MORE, [at_count]), ("co later empty set", "a later Settle with no reports adds nothing" + MORE, [lambda w: waste(*old_triples(w)[:2])]),
    ("co count on disk", "it lies on disk" + MORE, [on(stops, None)]),
    ("co counts reserve, co raises when short", "it grows by the reserve with too few reports, with the rule for too few makers: no batch starts", [unreported]),
    ("co recovering first", "a place that recovers is a maker: its recovery does not end", [on(endless, 5, 0)]), ("co sends confirm", "it gets Confirm: the same", [on(endless, 4, 0)]),
    ("co bound replies", "a reply is bound to its request: an honest party is named", [on(blames, "replay")]),
    ("co refusal names nobody", "a refusal names nobody: the same", [on(blames, "refusal")]), ("co retry names nobody", "a failed Assemble names nobody: the same", [on(blames, "helper")]),
]
IDLE = [("op bar ends processes", "the end of processes before a bar, alone", t(bar_on_loss) + t(barred)), ("op own disk, op own disk at start", "both tests of the number on the disk, while one process serves", [other_disk]),
        ("op own disk, op one process", "the test at a restore and one process, while a start tests the number (the play on the number)", [other_disk]), ("op own disk at start, op one process", "the test at a start and one process, while a restore tests the number (the play on the number)", [other_disk]),
        ("op same terms", "the same terms at a request, alone", ODD), ("op terms in answer", "the terms in an answer, alone", ODD + t(relayed, odd=MOVED)), ("op ask after mark", "the request after the mark, alone", t(ask_first)),
        ("co counts reserve", "the reserve in the count with too few reports, alone", [unreported]), ("op ends processes", "the end of processes at a restore, alone", t(old_deals, before=idle_process)), ("op bar without turn", "the test that a bar replaces no turn, alone", t(barred)), ("op request signed", "the sender of a request", t(stranger)), ("op key in answer, op terms in answer", "key and terms in an answer, while it names the receiver", t(from_other_key, before=second_key)),
        ("op key in answer, op receiver in answer", "key and receiver in an answer, while it names the terms", t(from_other_key, before=second_key)),
        ("op receiver in answer", "the receiver in an answer, alone", t(relayed, odd=MOVED)), ("co all holders", "Settle at all N, alone", [outside]),
        ("op no copy in flight", "the test on copies at a restore, alone", FLIGHT), ("op end waits for copies", "the wait for copies at an end, alone", FLIGHT)]

if __name__ == "__main__":
    held = []

    def check(text, ok):
        held.append(ok)
        print("ok  " if ok else "FAIL", text)

    controls(check, TABLE, IDLE, [on(turns, 1), on(turns, 2), random_steps, calm, hoard, stock], Field)
    print("    16 batches beside a false tag, + where one signs: %s under all rules, and %s without the loss of the rank" % tuple(helper_tag(Field(0, drop), "order") for drop in ((), ["co rank is lost"])))
    print(f"{len(TABLE)} rows with {sum(len(p) for _, _, p in TABLE)} plays")
    print(f"{sum(held)} of {len(held)} checks hold")
    sys.exit(not all(held))
