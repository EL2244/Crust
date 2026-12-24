"""Plays on Table C of proofs/whiteout-helped.md: a host of helped Whiteout that keeps links and counts in a store which no return reaches.

Run:  python3 helped_links_inputs.py
Operators, processes and batches are those of helped_operator_inputs.py, at 2 of 5 with four makers, f = 1 and g = 1. Here the memory of a process may be copied and resumed, with its disk or without.
Real: the order of steps, calls and writes, ledgers, links, numbers and counts. One honest run has the true size of ML-DSA-65 and a stock verifier.
Ideal: hashes, signatures, the store and the tags of calls. The carrier of calls holds, loses and repeats them, and changes only what no tag covers.
Plays run on linear forms over the reals, with one root, one value of the key in each part and a budget of some dozens of sessions.
The count is lost if the charges of complete requests pass the limit of Lemma 1. The key shows if the view leaves no variance on a part of it.
"""
import copy
import sys

import _helped_operator as ho
from _whiteout_variants import Base
from _whiteout_variants_lead import head
from _whiteout_variants_values import Full
from _inputs_kit import H, Refused, controls, step
from helped_operator_inputs import NEW, OLD, S, ended, first_batch, on, same_seed


class Own(set):
    def add(s, x): x[:3] == "st " and super().add(x)


class Field(ho.Field):
    """returns makes the source of seeds return with memory and disk."""

    def __init__(w, seed=0, drop=()):
        super().__init__(seed, drop)
        w.met, w.returns = Own(), False


class Store(Base):
    """One store for the places of a host. Each call is one act."""

    def __init__(s, net):
        super().__init__(net, "store")
        s.link, s.made, s.count, s.gone = {}, set(), {}, set()
        s.yes, s.reads, s.repeat, s.old, s.between = set(), {}, (), False, None
        s.rewrite, s.lose = False, ()

    def carry(s, kind, digest, call):
        """The carrier of calls, which may lose a call or repeat a yes on its digest."""
        if kind in s.lose:
            return None
        if kind in s.repeat and digest in s.yes:
            return True
        out = call()
        out and s.yes.add(digest)
        return out

    def fetch(s, at):
        """A read. The carrier may give an old answer, which fails on fresh bytes."""
        out = s.reads[at] if s.old and at in s.reads and not s.keeps("st fresh read") else s.read(at=at)
        s.reads.setdefault(at, out)
        between, s.between = s.between, None
        between and between()
        return out

    def cell(s, at, rid): return (at if s.keeps("st filed by number") else at[0], rid)

    @step("at", "link")
    def first(s, at, link):
        s.need(st_mark_at_erasure=at not in s.gone, st_link_once=at not in s.made)
        s.made.add(at)
        s.link[at] = (link, 0)
        return True

    @step("at")
    def read(s, at): return s.link.get(at)

    @step("at", "link", "number", "new")
    def move(s, at, link, number, new):
        s.base(at in s.link and s.link[at][0] == link)
        s.need(st_number=s.link[at][1] == number)
        s.link[at] = (new, s.link[at][1])
        return True

    @step("at", "number", "new")
    def restore(s, at, number, new):
        s.base(at in s.link and s.link[at][1] == number)
        s.link[at] = (new, number + 1)
        return True

    @step("at", "rid")
    def make(s, at, rid):
        s.base(at in s.link)
        s.need(st_make_refuses=s.cell(at, rid) not in s.count)
        s.count[s.cell(at, rid)] = 0
        return True

    @step("at", "rid", "n", "up")
    def rise(s, at, rid, n, up):
        s.base(s.count.get(s.cell(at, rid)) == n)
        s.count[s.cell(at, rid)] = n + up
        return True

    @step("at")
    def erase(s, at):
        """The mark comes first. All other calls but a read need a link or a count, which go here."""
        s.gone.add(at)
        s.keeps("st entry lasts") or s.made.discard(at)
        s.link.pop(at, None)
        s.count = {k: v for k, v in s.count.items() if k[0] != at}

    @step("at", "rid")
    def drop(s, at, rid):
        s.need(st_count_stays=False)
        s.count.pop(s.cell(at, rid), None)


class Run(ho.Run):
    """crash ends the process between the write of the disk and the call."""

    def __init__(s, op, at, mark):
        super().__init__(op, at, mark)
        s.store, s.n, s.crash = op.site.store, {}, False
        got, s.what = s.store.fetch(at), "start"
        link, s.number = got or (None, 0)
        s.saw = s.last[0], got
        ahead = got and s.last[0] == H("link", link, s.last[1]) and s.keeps("st one ahead")
        s.good = bool(got) and (s.last[0] == link or bool(ahead and s.move(link)) or not s.keeps("st start tests"))
        s.counts = not s.good and not (ahead and s.keeps("st refused call is no restore"))

    def digest(s, *x): return H(s.at, s.what, x[0], x[1:] if s.net.shapes("st links in digest") else None, s.number if s.net.shapes("st links in digest") else None)

    def move(s, old):
        link, number = s.store.link[s.at] if s.store.rewrite and not s.keeps("st tag covers links") else (old, s.number)  # the carrier changes fields that no tag covers
        return s.store.carry("move", s.digest("move", old, s.last[0]), lambda: s.store.move(at=s.at, link=link, number=number, new=s.last[0]))

    def seed(s): return H("source", s.kid, s.i, s.last[0], s.ctr) if s.net.returns and not s.corrupt else s.fresh()

    def call(s, rule, out):
        if (not rule or s.keeps(rule)) and not out():
            s.end()
            raise Refused(rule or "store")

    def write(s, **book):
        old = s.last[0]
        super().write(**book)
        if s.crash:
            s.end()
            raise Refused("crash")
        if s.keeps("st write tests"):
            s.call("st write tests", lambda: s.move(old))
        else:
            s.store.link[s.at] = (s.last[0], s.number)

    def wrap(name):
        def run(s, **m):
            s.what = (name, m)
            rid, out = m.get("rid") or H("request", m.get("q") or {k: v for k, v in m.items() if k != "by"}), getattr(ho.Run, name)(s, **m)
            try:
                if out is not None and not s.corrupt and name != "settle":
                    s.what = (name, m, out if name != "confirm" or s.keeps("st notice in digest") else None)
                    if name == "void":
                        s.call("st void makes", lambda: s.store.make(at=s.at, rid=rid))
                    elif name == "deal":
                        s.n[rid] = 0
                        s.call(None, lambda: s.store.carry("make", s.digest("make"), lambda: s.store.make(at=s.at, rid=rid)))
                    elif name == "confirm":
                        s.call("st confirm tests", lambda: s.move(s.last[0]))
                    else:
                        up = name == "reveal" or s.keeps("st close raises")
                        compares = s.keeps("st count from memory") and (name == "reveal" or s.keeps("st close compares"))
                        n = s.n[rid] if compares else s.store.count.get(s.store.cell(s.at, rid))
                        s.call("st reveal calls" if name == "reveal" else None, lambda: s.store.carry("rise", s.digest(("rise", n)), lambda: s.store.rise(at=s.at, rid=rid, n=n, up=int(up))))
                        s.n[rid] += up and (name == "close" or s.keeps("st reveal calls"))
                return out
            except Refused as e:
                s.net.refused.append((s.name, name, e.args[0]))
        return run
    deal, confirm, reveal, close, settle, void = map(wrap, ("deal", "confirm", "reveal", "close", "settle", "void"))

    def twin(s):
        """A copy of the memory."""
        x = copy.copy(s)
        x.held, x.n, x.approved = copy.deepcopy(s.held), dict(s.n), set(s.approved)
        return x


class Op(ho.Op):
    """hold keeps the next call to the store back, in late."""
    hold = None

    def mark(s, at):
        super().mark(at)
        x = s.site.store
        s.site.number[at] = (x.reads[at] if x.old and not s.keeps("st fresh read at a restore") else x.read(at=at) or (None, None))[1]

    def begin(s, kid, i):
        at = (kid, i)
        if s.get(at)[0] == "turn" and s.shut(at) and s.keeps("st number with mark") and (s.site.store.read(at=at) or (0, 0))[1] <= s.site.number[at]:
            s.settle(at)
        return super().begin(kid=kid, i=i)

    def first(s, at, host):
        super().first(at, host)
        s.site.store.first(at=at, link=host.disk[at[0]][1][0])

    def settle(s, at):
        read = lambda: (s.site.store.read(at=at) or (None, None))[1]
        number = s.site.number[at] if s.site.terms[at[0]]["rule"] == 2 and s.keeps("st number with mark") else None if s.hold == "read" else read()
        call = lambda new=s.site.hosts[at].disk[at[0]][1][0]: s.site.store.restore(at=at, number=read() if number is None else number, new=new)
        hold, s.hold = s.hold, None
        s.site.late.append(call) if hold else call()

    def restore(s, **m):
        out, at = super().restore(**m), (m["kid"], m["i"])
        if out and (s.site.terms[at[0]]["rule"] == 1 or s.get(at)[0] == "turn" or not s.keeps("st link after turn")):
            s.settle(at)
        return out

    def count(s, **m):
        out = super().count(**m)
        out and s.settle((m["kid"], m["i"]))
        return out

    def failed(s, **m): return True

    @step("kid", "i")
    def again(s, kid, i): return s.lay((kid, i))

    def bar(s, kid, i):
        at = (kid, i)
        if s.get(at)[0] == "mark" and s.shut(at) and s.keeps("st dead link at bar"):
            s.site.store.restore(at=at, number=s.site.store.read(at=at)[1], new=bytes(64))
        return super().bar(kid=kid, i=i)

    def finish(s, n):
        """A Start that refuses the disk counts as a restore, if a second Start reads the same values."""
        if n in s.site.starting and s.ours(n=n):
            start = s.site.starting.pop(n)
            p = Run(s, *start)
            if p.counts and not s.corrupt and s.keeps("st second start"):
                saw, p = p.saw, Run(s, *start)
                p.counts = p.counts and p.saw == saw
            if p.good or s.corrupt:
                s.site.running.setdefault(p.at, []).append(p)
                p.approved.add(b"m")
                return p
            t = s.site.terms[p.at[0]]
            if not p.counts:
                return None
            s.again(kid=p.at[0], i=p.at[1]) if t["rule"] == 2 else p.at[1] in t["named"] or s.put(p.at, "bar")
            if s.get(p.at)[0] in ("turn", "clear"):
                s.settle(p.at)


class Key(ho.Key):
    def __init__(g, w, *a, **k):
        super().__init__(w, *a, **k)
        for o, x in g.sites.items():
            x.store, x.number, x.late, x.ops = Store(w), {}, [], []
            g.op[o] = Op(w, o, x, o in g.C)


def twice(w, move, before=None, returns=False, **k):
    w.returns = returns
    g = Key(w, **k).dealt()
    kept = before and before(g)
    g.wear(OLD, S, .7)
    move(g, kept)
    return g.wear(NEW, S).lost()


def twins(g): return {i: (g.p[i].twin(), g.hosts[i].disk[g.kid]) for i in (2, 3)}


def resume(g, kept):
    """Memory and disk of 2 and 3 return together."""
    for i, (p, disk) in kept.items():
        g.p[i], g.hosts[i].disk[g.kid] = p, disk


def rewritten(g, kept):
    for i in kept:
        g.sites[i].store.rewrite = True
    resume(g, kept)


def after_bar(g, kept):
    """2 loses its entry under a turn, gets no new one and is barred. A version from the lost turn is resumed."""
    twin = g.recover(2).twin()
    g.sites[2].entry.clear(), g.recover(2, hold=[3, 4, 5]), g.recover(3)
    g.p[2] = twin


def disks(g, kept):
    for i, (_, disk) in kept.items():
        g.hosts[i].disk[g.kid] = disk
        g.boot(i)


def lost_link(g, kept):
    """The store loses two links, and the hosts try to make them again on old disks."""
    for i, (_, disk) in kept.items():
        g.hosts[i].disk[g.kid] = disk
        del g.sites[i].store.link[g.kid, i]
        g.sites[i].store.first(at=(g.kid, i), link=disk[1][0])
        g.boot(i)


def before_turn(g, kept):
    """3 waits for a turn on its first disk, and an old memory of it is resumed."""
    g.recover(2), g.back(3)
    g.p[3] = kept[3][0]


def dropped(g, b):
    [g.sites[i].store.drop(at=(g.kid, i), rid=b["rid"]) for i in (2, 3)]
    same_seed(g, b)


def late_call(w, hold):
    """2 and 3 restore their disks as they stand and recover, while the call of each operator is held or slow. It lands when the key is worn, and the disks return."""
    g, kept = Key(w).dealt(), {}
    for i in (2, 3):
        g.op[i].hold = hold
        g.recover(i, -1)
        kept[i] = (None, g.hosts[i].disk[g.kid])
        g.tell(ended(g, i))
    g.wear(OLD, S, .7)
    [call() for i in (2, 3) for call in g.sites[i].late]
    disks(g, kept)
    return g.wear(NEW, S).lost()


def old_number(w):
    """As above, after one true recovery. At a further restore the operator gets the first answer to its read again."""
    g, kept = Key(w).dealt(), {}
    for i in (2, 3):
        g.recover(i, -1), g.tell(ended(g, i))
        g.op[i].hold = "call"
        g.back(i, -1), g.count(i, g.ask(i))
        kept[i], g.sites[i].store.old = (None, g.hosts[i].disk[g.kid]), True
        g.back(i, -1)
        g.sites[i].store.old = False
        g.boot(i), g.tell(ended(g, i))
    g.wear(OLD, S, .7)
    [call() for i in (2, 3) for call in g.sites[i].late]
    disks(g, kept)
    return g.wear(NEW, S).lost()


def erased(w):
    """A spent key is erased, and versions from the first step run again."""
    g = Key(w).dealt()
    first = {i: x.disk[g.kid] for i, x in g.hosts.items()}
    g.wear(OLD, S)
    for i in first:
        g.sites[i].store.erase(at=(g.kid, i))
        g.hosts[i].disk[g.kid] = first[i]
        g.sites[i].store.first(at=(g.kid, i), link=first[i][1][0])
        g.boot(i)
    return g.wear(NEW, S).lost()


def confirmed(g):
    b = g.batch(g.request(OLD, [1, 2, 3], 1))
    [g.confirm(b, i) for i in (2, 3)]
    g.close(b)
    return b


def repeated(g, b, old=False):
    """The old request after a true restore. The carrier repeats the yes at Deal, or gives an old read and repeats each yes on a link too."""
    for i in (2, 3):
        x = g.sites[i].store
        x.repeat, x.old = ("make", "move")[:1 + old], old
        g.recover(i)
        if i in g.p:
            g.p[i].hello(by="lead"), g.p[i].deal(by="lead", **b["q"]), g.tell(g.confirm(b, i))
        x.repeat, x.old = (), False
        g.boot(i)


def helpers_only(g):
    b = g.batch(g.request(OLD, [1, 4], 1))
    g.close(b)
    return b


def silent(g, i):
    """Neither a further start nor the operator brings the place back."""
    return not g.boot(i) and not g.recover(i, -1)


def barred(w, how):
    """Nobody is corrupt. While a place starts, reads get an old answer, calls are lost, or a call of an ended process lands."""
    g = Key(w, C=(), rule=1, named=[2]).dealt()
    x, at = g.sites[3].store, (g.kid, 3)
    old, g.p[3].crash = x.link[at], how != "read"
    b = g.batch(g.request(OLD, S, 1))
    b and g.close(b)
    x.old, x.lose = how == "read", ("move",) * (how == "lost")
    x.between = how == "call" and (lambda: x.move(at=at, link=old[0], number=old[1], new=g.hosts[3].disk[g.kid][1][0]))
    g.boot(3)
    x.old, x.lose = False, ()
    return silent(g, 3)


def two_challenges(w):
    g = Key(w).dealt()
    b = g.batch(g.request(OLD, S, 1))
    twin, own = g.p[2].twin(), g.p[1].twin()
    g.session(b, 0)
    g.p[2], g.p[1] = twin, own
    b["got"][1]["places"][0]["v"] = w.ar.add("w", (1, b["got"][1]["places"][0]["v"]), (1, w.ar.draw(b"", "shift", (1, 1))[1]))
    g.session(b, 0)
    return g.bare()


def zero_reports(w, first):
    """A copy from after Deal closes each batch, after the sessions or before them."""
    g = Key(w).dealt()
    for _ in range(40):
        b = g.batch(g.request(OLD, S, 4))
        if not b:
            break
        twin = g.p[2].twin()
        early = first and twin.close(by="lead", rid=b["rid"])
        [g.session(b, k) for k in range(4)]
        report = early if first else twin.close(by="lead", rid=b["rid"])
        g.p[2].up or g.boot(2)
        g.close(b, g.zeros(b) | {2: report} if report else None)
    return g.lost()


def voided(w):
    """On a source that returns, 2 is restored under its turn to the state before each batch, draws the old nonce and voids the used batch."""
    w.returns = True
    g = Key(w).dealt()
    for _ in range(40):
        g.boot(2)
        n, b = len(g.sites[2].copies) - 1, g.batch(g.request(OLD, S, 4))
        if not b:
            break
        [g.session(b, k) for k in range(4)]
        g.recover(2, n)
        report = g.p[2].hello(by="lead") and g.p[2].void(by="lead", q=b["q"])
        g.boot(2), g.close(b, g.zeros(b) | {2: report})
    return g.lost()


def torn(w):
    """Nobody is corrupt. A process ends between the write of its disk and the call."""
    g = Key(w, C=(), rule=1, named=[2]).dealt()
    g.p[3].crash = True
    g.batch(g.request(OLD, S, 1))
    g.boot(3)
    return silent(g, 3)


def shared(w):
    g = Key(w, C=(), owner={3: 2}).dealt()
    return not g.batch(g.request(OLD, S, 1))


def honest(w, full):
    """Restarts, a torn write and a restore in each turn."""
    if full:
        w.ar = Full()
    g = Key(w, head("one", ((4, "merge"),), T=2, N=5, f=1)).dealt() if full else Key(w).dealt()
    n = 0
    while n < (3 if full else 99):
        i = 2 + n % 4
        g.recover(i), g.boot(2 + (n + 1) % 4)
        b = i in g.p and g.batch(g.request(sorted({1, i, 2 + (n + 1) % 4, 2 + (n + 2) % 4}), [1, i], 4))
        if not b or not g.tell(g.confirm(b, i)):
            break
        [g.session(b, k) for k in range(4)]
        g.p[2 + (n + 2) % 4].crash = True
        g.close(b), g.boot(2 + (n + 2) % 4)
        n += 1
    print(f"    {n} restores, {g.signed} of {g.tried} {'signatures pass the stock verifier' if full else 'sums pass, at %.2f of the limit' % (max(g.true) / g.top())}")
    return n >= 3 and g.signed >= .8 * g.tried > 5 and not g.lost()


t = lambda move, before=twins, **k: [on(twice, move, before, **k)]
LOST = ": the count is lost"
TABLE = [
    ("st write tests", "a write tests the stored link" + LOST, t(resume)), ("st write tests, st start tests", "write and Start do" + LOST, t(disks)),
    ("st link once", "the link is made once" + LOST, t(lost_link)), ("st link after turn, st number", "the link is set after the turn, with a new number" + LOST, t(before_turn)),
    ("st make refuses", "Deal refuses a count that exists, on a source that returns" + LOST, t(same_seed, first_batch, returns=True) + t(same_seed, helpers_only, returns=True)),
    ("st number with mark", "the number is kept with the mark, and a start waits for a higher one" + LOST, [on(late_call, "call"), on(late_call, "read")]),
    ("st tag covers links", "the tag of a call covers links and number" + LOST, t(rewritten)), ("st dead link at bar", "a link of no disk before a bar" + LOST, t(after_bar)),
    ("st fresh read at a restore", "the read at a restore is fresh" + LOST, [old_number]),
    ("st entry lasts, st mark at erasure", "the entry of the first link outlasts an erasure, with the mark of erasure" + LOST, [erased]), ("st void makes", "Void makes the count, on a source that returns" + LOST, [voided]),
    ("st links in digest", "links and number in each digest, on such a source" + LOST, t(repeated, confirmed, returns=True)),
    ("st fresh read, st notice in digest", "a fresh read, with the notice in the digest of Confirm" + LOST, t(lambda g, b: repeated(g, b, True), confirmed, returns=True)),
    ("st fresh read, st confirm tests", "a fresh read, with the test at Confirm" + LOST, t(lambda g, b: repeated(g, b, True), confirmed, returns=True)),
    ("st count from memory", "the count comes from memory: the key", [two_challenges]),
    ("st fresh read", "a fresh read: an honest place is silent for good", [on(barred, "read")]), ("st refused call is no restore", "a call at Start with no answer is no restore: the same", [on(barred, "lost")]),
    ("st refused call is no restore, st second start", "a refused call at Start is no restore, with the second Start: the same", [on(barred, "call")]),
    ("st count stays", "a count stays, on such a source" + LOST, t(dropped, first_batch, returns=True)),
    ("st reveal calls", "Reveal compares and raises: the key", [two_challenges]), ("st close compares", "Close compares" + LOST, [on(zero_reports, False)]),
    ("st close raises", "Close raises" + LOST, [on(zero_reports, True)]), ("st one ahead", "Start takes a disk that is one write ahead: an honest place is silent for good", [torn]),
    ("st filed by number", "counts are filed by number: a batch fails", [shared]),
]
IDLE = [("st start tests", "the test at Start, alone", t(disks)), ("st number", "the number, alone", t(before_turn)), ("st link after turn", "the order of turn and link, alone", t(before_turn)),
        ("st confirm tests", "the test at Confirm, alone", t(lambda g, b: repeated(g, b, True), confirmed, returns=True)),
        ("st notice in digest", "the notice in the digest, alone", t(lambda g, b: repeated(g, b, True), confirmed, returns=True)),
        ("st fresh read", "a fresh read, alone, on the count", t(lambda g, b: repeated(g, b, True), confirmed, returns=True)),
        ("st entry lasts", "the lasting entry of the first link, alone", [erased]), ("st mark at erasure", "the mark of erasure, alone", [erased]),
        ("st refused call is no restore", "the rule on a refused call at Start, alone", [on(barred, "call")]),
        ("st second start", "the second Start, alone", [on(barred, x) for x in ("call", "lost", "read")] + [torn])]

if __name__ == "__main__":
    held = []

    def check(text, ok):
        held.append(ok)
        print("ok  " if ok else "FAIL", text)

    controls(check, TABLE, IDLE, [on(honest, False), on(honest, True)], Field)
    print(f"{len(TABLE)} rows with {sum(len(p) for _, _, p in TABLE)} plays")
    print(f"{sum(held)} of {len(held)} checks hold")
    sys.exit(not all(held))
