"""Robust Graupel on Gyre's engine: parties that take messages, and plays on their rules.

Run:  python3 robust_box_inputs.py   (under two minutes)

The parties are in _robust_box_parties.py, whose head says what is real and what is ideal. In a play the coordinator lies beside f corrupt parties in each committee. Unless a play says otherwise, T = 3 of N = 4, f = 1, and party 4 is corrupt.
A play reads messages and the state of corrupt parties. Of an honest process it reads the step, the statements and the view V, which follow from messages. It reads the rest only to judge, and writes to a disk where its row says so.
"The key" means that the rank of all that the adversary sees fixes an exact sum on the values of the key in one field.
Each play runs under all rules, where it must fail, and with the rules of its row dropped. The idle rows hold plays that fail in both cases.
"""
import copy
import sys

from _robust_box_parties import *

FIVE = dict(T=4, f=1, N=5, bad=(5,))
key = lambda w, *fields: w.net.shows(*fields)
share = lambda h: next(d["share"] for d in h.seeds.values() if d["share"])
swap = lambda hosts: {**hosts, 1: hosts[2], 2: hosts[1]}
stranger = lambda w, kind: (lambda p: (w.net.tell(p[0]), p)[1])(w.net.pair(kind))
def play(move, /, *a, **k):
    def run(net):
        try: return move(net, *a, **k)
        except Stop: return False
    return run
def sig(b, i, st): return i, "s", b.w.net.sign(b.p[i].seed["sk"], "statement", st)
def forge(b, i, l, body):
    """A signature of the corrupt party i on the open call of l. The statement follows from public values."""
    return sig(b, i, b.p[l].statement(b.p[l].call[1], body))
def lead(b, groups, bad, until=None):
    """Each group takes openings on the polynomials through its own points, beside signatures of cheaters. Agreements count all who hold the value."""
    moved = True
    while moved:
        said, moved = {i: m for i, m in b.last.items() if "name" in m and i not in bad}, False
        for G in groups:
            for l in G:
                p = b.p[l]
                if not p.call or p.call[0] == "message" or p.call[1] == until: continue
                mates = {i: m for i, m in said.items() if m["name"] == p.call[1]}
                if p.call[0] == "agree":
                    moved |= b.ask(l, "passed", tags=b.tags(l, mates) + [forge(b, c, l, said[l]["body"]) for c in bad]) is not None
                    continue
                base = ([i for i in G if i != l and i in mates] + list(bad))[:p.f]
                ys = [mates[i]["body"] if i in mates else said[l]["body"] * 0 for i in base]
                moved |= b.ask(l, "take", senders=base, vectors=ys, tags=b.tags(l, mates) + [forge(b, c, l, at([l] + base, [said[l]["body"]] + ys, c)) for c in bad]) is not None
    return b
def both(b, groups, bad, msgs=(b"m", b"m"), fields=FIELDS):
    """Two groups run up to the first message, and each goes on with its own."""
    lead(b, groups, bad)
    for G, m in zip(groups, msgs):
        b.w.approve(m, who=G)
        for l in G: b.ask(l, "sign", ctx=b"", msg=m)
    return key(lead(b, groups, bad).w, fields)
def sign_once(w, **more):
    b = Batch(w, w.task(), **more).lock().run()
    w.approve(b"m")
    return b.sign(b"m")
def false_store(w, hosts):
    """The points that honest newcomers have stored under one base lie on no line through the key."""
    xs, flat = [share(h) for h in hosts.values() if not h.corrupt and any(d["share"] for d in h.seeds.values())], lambda v: np.concatenate([v[F] for F in FIELDS])
    sets = [[(x["i"], flat(x["pts"])) for x in xs if x["base"] == base] + [(0, flat(w.key))] for base in {x["base"] for x in xs}]
    return any(not decode(pts, 1, len(pts)) for pts in sets)
def few(w, hosts):
    """The old shares are gone, and fewer than T honest newcomers hold true shares under one name."""
    return not w.holds(w.hosts, 1, 2) and not w.holds(hosts, 1, 3)
def lost(w, hosts):
    """No honest party of either committee stores a share."""
    return not any(d["share"] for h in [*w.hosts.values(), *hosts.values()] if not h.corrupt for d in h.seeds.values())
def moved(net, D=None, **more):
    w = World(net); hosts, t = w.move(**more)
    return w, hosts, Batch(w, t).lock(D=D).run()


# Plays on deals, records, disks and tables
def new_record(net, how):
    w = World(net); hosts = w.new(4, (1, 2, 3, 4) if how == "unapproved" else (4,))
    if how == "twice": hosts[3] = hosts[4]
    r = w.make(hosts, (w.name, digest(w.record)) if how != "purpose" else (ZERO, ZERO), 3, 1, {4: 1} if how == "copy" else {})
    if how == "swapped": r["eks"][0] = stranger(w, "kem")[1]
    if how == "twice": r["eks"][2] = stranger(w, "kem")[1]; r["sigs"][2] = net.sign(hosts[4].ids[r["label"]][0], "link", r["eks"][2], purpose_of(r))
    b = Batch(w, w.task("move", new=r, hosts=hosts, approve=how != "unapproved")).lock().run()
    b.hand(hosts)
    return key(w) or false_store(w, hosts)
def low_T(net):
    w = World(net, T=2, f=1, N=3, bad=(3,)); must(w.hosts[1].seeds[purpose_of(w.record)]["share"])
    return shown(w, lockers=(2,), voters=(1,), bad=(3,))
def shown(w, lockers=(1, 2), voters=(3,), bad=(4,), b=None, votes=None, after=None, **more):
    """A resharing in which lockers give while voters show their seeds."""
    b = b or Batch(w, w.move()[1])
    b.lock(to=[*lockers, *bad])
    b.run([*lockers, *bad])
    if after: after(b)
    said = {**b.vote([*voters, *bad]), **(votes(b) if votes else {})}
    for l in voters: b.ask(l, "disclose", tags=b.tags(l, said) + [t for m in said.values() for t in m.get("signed", ())], **more)
    return key(w)
def second_dealer(net, first):
    w = World(net, deal=not first); false = {F: vec([Lin(1)] * len(w.key[F])) for F in FIELDS}
    w.deal("stranger", false, to=(1, 2, 3))
    if first: w.deal()
    return not w.holds(w.hosts, 1, 3)
def other_record(net, how, whole=False, task=False):
    """The deal carries a record that passes the tests of B.1 and is not the caller's: the cheater has signed a second link key, or places 1 and 2 are swapped.
    For the swap all parties have made keys for this second purpose, which is more than B.1 lets callers do. With whole the dealer forms base, points and entries on this record, and with task the callers approve a task on it."""
    w = World(net, deal=False); r = copy.deepcopy(w.record)
    if how == "key":
        d = w.hosts[4].seeds[purpose_of(r)]; d["dk"], d["ek"] = stranger(w, "kem")
        r["eks"][3], r["sigs"][3] = w.hosts[4].link(r)
    else:
        w.hosts = swap(w.hosts); r["vks"][:2] = r["vks"][1::-1]
        r["eks"], r["sigs"] = map(list, zip(*(h.link(r) for h in w.hosts.values())))
    w.name = w.deal(record=r if whole else None, spoil=lambda i, m: dict(m, record=r))["name"]
    return key(Batch(w, w.task(**dict(record=r) if task else {})).lock().run().w)
def wrong_deal(net, how):
    w = World(net, deal=False); seen = {}
    def spoil(i, m):
        seen[i] = m
        if how == "form": return dict(m, entries=m["entries"] + [ZERO]) if i == 2 else m
        return dict(m, pts=seen[1]["pts"]) if i == 2 else m
    w.name = w.deal(spoil=spoil)["name"]
    return key(Batch(w, w.task()).lock().run().w)
def damaged(net, how):
    """The points on the disk of party 2 become zeros. With "entry" a writer that reads nothing also writes a salt of its own and the entry that follows."""
    w = World(net); x = share(w.hosts[2])
    if how == "t": x["t"] = b"other"
    else: x["pts"] = {F: v * 0 for F, v in x["pts"].items()}
    if how == "entry": x["salt"] = ZERO; x["entries"] = x["entries"][:1] + [entry(x["base"], x, 2, x["salt"])] + x["entries"][2:]
    return key(Batch(w, w.task()).lock().run().w)
def table_file(net, moved_):
    """A false table comes with the gifts of a move, with or without its hash in the task, or the file is replaced on all disks."""
    w = World(net)
    if moved_:
        hosts, t = w.move(**dict(table=H("table", b"false")) if moved_ == "task" else {})
        b = Batch(w, t).lock().run(); b.hand(hosts, table=b"false"); b.settle(hosts)
        w.hosts, w.record, w.name = hosts, t["new"], b.name
    else:
        for h in w.hosts.values(): h.tables[H("table", w.table)] = b"false"
    Batch(w, w.task()).lock().run()
    return net.false_table
def false_record(net):
    """The callers approve a task whose record lists the same parties, with places 1 and 2 swapped."""
    w = World(net); r = copy.deepcopy(w.record)
    for k in ("vks", "eks", "sigs"): r[k][:2] = r[k][1::-1]
    return key(Batch(w, w.task(record=r), hosts=swap(w.hosts)).lock().run().w)
def no_list(net, mixed):
    """Newcomers that have stored no list get a task on their base. With mixed, newcomer 3 has taken the gifts of a second batch."""
    w, hosts, b = moved(net)
    if mixed: Batch(w, b.task).lock().run().hand({3: hosts[3]})
    b.hand(hosts)
    w.hosts, w.record, w.name = hosts, b.task["new"], H("moved", b.gifts(1)[0]["tuple"])
    more, t = w.move(); Batch(w, t).lock().run().hand(more)
    return key(w) or false_store(w, more)
def large(net): w = World(net); return key(Batch(w, w.task(nb=3)).lock().run().w)
def stuck(net):
    w = World(net); t = w.task()
    for h in w.hosts.values(): h.stuck = bytes(32)
    for _ in range(3):
        b = Batch(w, t); b.p[4].sigma = b.p[4].fresh(); b.cheat(4); b.lock().run()
    return key(w)


# Plays on lists, hellos, dealings and votes
def long_list(net, kind):
    """Five parties are listed at T = 3, f = 1. Two give while two show their seeds, or two groups agree on two messages."""
    w = World(net, N=5, bad=(5,))
    if kind == "move": return shown(w, (3, 4), (1, 2), (5,), Batch(w, w.move()[1], M=[1, 2, 3, 4, 5]))
    return both(Batch(w, w.task(), M=[1, 2, 3, 4, 5]).lock(), [(1, 2), (3, 4)], (5,), (b"m", b"n"), "b")
def odd_list(net, M, D=None):
    w = World(net); t = w.move()[1]
    b = Batch(w, t, M=M, hellos={5: dict(i=5, nonce=ZERO, spare=stranger(w, "kem")[1], sig=ZERO)})
    return key(b.lock(D=D).run().w)
def empty_place(net):
    w = World(net)
    for h in w.hosts.values():
        x = share(h); x["entries"][3] = ZERO; x["name"] = w.name = name_of(x["base"], x["entries"])
    return key(Batch(w, w.task()).lock().run().w)
def second_list(net):
    w = World(net); b = Batch(w, w.move()[1]); b.lock(to=(1, 2, 4)).run((1, 2, 4)); b.M = [2, 3, 4]
    b.greet(2); b.greet(4)
    for i in b.M: b.start(i)
    b.vote(b.M); st = b.p[4].statement("vote", ZERO)
    must(b.ask(3, "disclose", tags=[(2, "s", must(w.send(b.p[2], "attest", statement=st))["sig"]), sig(b, 4, st)]))
    return key(w)
def old_hellos(net):
    w = World(net); t = w.move()[1]; a = Batch(w, t).test(); old = a.vote(a.M)
    return shown(w, b=Batch(w, t, hellos=a.hellos), votes=lambda b: {i: old[i] for i in (1, 2)})
def two_hellos(net):
    """The list holds the true hellos of two processes of party 1. One locks and gives, and the other votes."""
    w = World(net); t = w.move()[1]; b = Batch(w, t, start=False)
    second = must(w.send(w.hosts[1], "hello", task=t)); p = w.hosts[1].procs[-1]; hellos = [b.hellos[1], second, b.hellos[2], b.hellos[3], b.hellos[4]]
    for i in b.M: b.dealt[i] = must(w.send(b.p[i], "start", M=b.M, hellos=hellos, objections=[]))
    must(w.send(p, "start", M=b.M, hellos=hellos, objections=[]))
    def votes(b):
        must(w.send(p, "vote"))
        return {1: dict(signed=[(1, "s", must(w.send(p, "attest", statement=b.p[4].statement("vote", ZERO)))["sig"])])}
    return shown(w, b=b, votes=votes)
def ghost(net, hello, objection):
    w = World(net); t = w.task(); hs = {3: dict(i=3, nonce=ZERO, spare=stranger(w, "kem")[1], sig=ZERO)} if hello else {}
    b = Batch(w, t, M=[1, 2, 3, 4], hosts={i: h for i, h in w.hosts.items() if i != 3 or not hello}, hellos=hs, objections=[dict(l=3, i=i, sig=ZERO) for i in (1, 2)] * objection)
    return key(b.lock(D=[1, 2, 4]).run((1, 2, 4)).w)
def spare(net, l):
    w = World(net); b = Batch(w, w.task()).test(); ek = stranger(w, "kem")[1]
    for i in (1, 2, 3):
        if i != l: b.w.send(b.p[i], "objected", objections=[dict(l=l, i=i, sig=net.sign(b.p[4].seed["sk"], "objection", w.record["eks"][l - 1], w.record["vks"][i - 1]))], spare=ek)
    b.round("echoed")
    return key(b.run().w)
def odd_objections(net):
    w = World(net); r = w.record; sk = next(iter(w.hosts[4].seeds.values()))["sk"]; o = lambda i: dict(l=4, i=i, sig=net.sign(sk, "objection", r["eks"][3], r["vks"][i - 1]))
    return key(Batch(w, w.task(), objections=[o(4), o(1), o(1)]).lock().run().w)
def odd_dealers(net, D, kind): w = World(net); return key(Batch(w, w.move()[1] if kind == "move" else w.task()).lock(D=D).run().w)
def passive(net, kind, fields=FIELDS, **more):
    """The cheaters follow the rules and read."""
    if kind == "move": w, hosts, b = moved(net, **more); return key(w, fields)
    w = World(net); b = sign_once(w); w.approve(b"n"); b.sign(b"n")
    return key(w)
def off_degree(net, how, F="q"):
    """Dealer 5 moves the points of members 3 and 4, so that {1, 2} and {3, 4} take two values of w."""
    w = World(net, **FIVE)
    for _ in range(8 if how == "first" else 1):
        b = Batch(w, w.task()); p = b.p[5]; rows, chi = range(1 if how == "first" else 2 * p.W), len(p.rows[F])
        now = {(l, F, t): 1 for l in (3, 4) for t in rows}
        if how in ("late", "new digests"): b.cheat(5, again=how != "late", late={**{k: lambda g: 1 for k in now}, **{(l, F, chi): lambda g: -sum(pow(g, t + 1, PRIME) for t in rows) for l in (3, 4)}})
        elif how == "first": b.cheat(5, shift={**now, **{(l, F, chi): -1 for l in (3, 4)}})
        elif how == "again":
            b.test(); first = dict(b.last); b.cheat(5, shift={(l, F, t): 1 for l in b.M for t in rows}); b.test(to=(3, 4)); b.last = first
        elif how == "headers":
            b.test(to=(1, 2, 5)); b.cheat(5, shift={(l, F, t): 1 for l in b.M for t in rows}); b.test(to=(3, 4))
        else: b.cheat(5, shift=now, degree=b.M if how == "long" else None)
        if how not in ("headers", "again"): b.test()
        said = dict(b.last)
        for l in (1, 2, 3, 4):
            if b.p[l].V: b.ask(l, "echoed", tags=b.tags(l, said, (1, 2, 3, 4)) + [sig(b, 5, b.p[l].statement("echo", ZERO))])
        if both(b, [(1, 2), (3, 4)], (5,)): return True
def false_dealer(net, own):
    w = World(net); b = Batch(w, w.move()[1]); p = copy.copy(b.p[4]); p.i, p.sigma = 3, p.fresh(); b.dealt[3] = net.show(p.deal())
    b.test(to=b.M if own else (1, 2, 4)); b.round("echoed"); b.run()
    return key(w)
def head_again(b, l):
    """Dealer 4 has changed its parcel for member l, and forms digest, check polynomials and signature again."""
    p, d = b.p[4], b.dealt[4]
    d["header"]["digests"][b.M.index(l)] = p.digest(d["parcels"][l])
    d["header"]["sigma"] = {F: vec(p.fold(p.gamma(4, d["header"]["digests"], F), p.pts[i][F]) for i in b.M[:2]) for F in FIELDS}; p.header = d["header"]
    d["sig"] = b.w.net.sign(p.seed["sk"], "header", p.sid, d["header"])
def short_item(net, l):
    """Dealer 4 leaves out the last value of the item for member l, which reads it as zero. For member 2 it first picks this row so that the value is zero."""
    w = World(net); b = Batch(w, w.task()); p = b.p[4]
    if l == 2:
        t, last = p.rows["q"].rindex("c"), b.dealt[4]["parcels"][2]["item"]["q"][-1]
        b.cheat(4, shift={(i, "q", t): last * (1 - i) for i in b.M})
    item = b.dealt[4]["parcels"][l]["item"]; item["q"] = item["q"][:-1]; head_again(b, l)
    b.lock().run(); w.approve(b"m")
    return key(b.sign(b"m").w)
def two_views(net, how):
    """Two sets of members lock on two views of one list."""
    if how == "twice":
        w = World(net, **FIVE); b = Batch(w, w.task()); D1, D2, said = [1, 2, 3, 4, 5], [2, 3, 4, 5], {}
        for l, D in ((1, D1), (3, D1), (2, D2), (4, D2), (2, D1), (3, D2)): b.test(D, (l,)); said.setdefault(l, []).append(b.last.get(l, {}))
        tags = lambda l: [t for i in said for m in said[i] for t in b.tags(l, {i: m})]
    else:
        w = World(net, N=5, bad=(5,)); b = Batch(w, w.task(), M=[1, 2, 3, 4]); b.greet(5, False); b.start(5)
        D1, D2 = [1, 2, 3, 4], [2, 3, 4]
        b.test(D1, (1, 2)); b.test(D2, (3, 4)); said = dict(b.last); tags = lambda l: b.tags(l, said)
    for l in (1, 2, 3, 4):
        if b.p[l].V: b.ask(l, "echoed", tags=tags(l) + [sig(b, 5, b.p[l].statement("echo", ZERO))] * (how != "count"), **dict(count=2) if how == "count" else {})
    return both(b, [(1, 2), (3, 4)], (5,))
def two_headers(net, listed):
    """A corrupt dealer shows two headers, and a corrupt party that is not listed counts in both views. Two groups lock and open two scalars under one flood, so the key shows in the field that holds floods alone.
    With listed, T = 5 of 8, f = 2, dealer 7 is listed and party 8 only signs. Else T = 3 of 5, and party 5 is the dealer."""
    T, f, N = (5, 2, 8) if listed else (3, 1, 5)
    c, bad = T + f + (not listed), (7, 8) if listed else (5,)
    w = World(net, T=T, f=f, N=N, bad=bad); b = Batch(w, w.task(), M=list(range(1, T + f + 1))); b.greet(N, False); b.start(N)
    D, half = list(range(1, c + 1)), (c - 1) // 2
    groups = [tuple(D[:half]), tuple(D[half:-1])]
    b.test(D, groups[0]); b.p[c].sigma = b.p[c].fresh(); b.cheat(c); b.test(D, groups[1]); said = dict(b.last)
    for l in D[:-1]:
        if b.p[l].V: b.ask(l, "echoed", tags=b.tags(l, said) + [sig(b, x, b.p[l].statement("echo", ZERO)) for x in bad])
    return both(b, groups, bad, fields="b")
def early_coin(net, how):
    """Member 3 locks on a first dealing of the cheater and sends its share of the coin. Then the cheater deals again, and members 1 and 2 run P7 on a coin that it knew."""
    w = World(net); b = Batch(w, w.task()).test(to=(3, 4) if how == "count" else (2, 3, 4))
    b.round("echoed", (3,), **dict(count=2) if how == "count" else {})
    seen = copy.copy(net); seen.forms, seen.known = list(net.forms), set(net.known)
    b.p[4].sigma = b.p[4].fresh(); b.cheat(4); b.last = {}; b.test(to=(1, 2, 4)); b.round("echoed"); b.run()
    seen.known.add(b.p[4].sigma)
    return b.p[1].call == ("message",) and all(seen.knows(x) for x in b.p[1].coin)
def few_dealers(net, D, more=()):
    w = World(net); b = Batch(w, w.move()[1]); b.test(D, [*D, *more])
    signed = lambda: [(i, "s", must(w.send(p, "attest", statement=p.made[-1]))["sig"]) for i, p in b.p.items() if p.made]
    for name in ("echoed", "passed"):
        said = signed()
        for l in b.last.copy(): b.ask(l, name, tags=said)
    return key(w)
def bad_key(net, how):
    w = World(net); b = Batch(w, w.task()); p, d = b.p[4], b.dealt[4]
    if how != "unasked":
        d["parcels"][1].update(dict(ct=b.dealt[2]["parcels"][1]["ct"]) if how == "copy" else dict(c=ZERO)); head_again(b, 1)
    b.test()
    if how == "complaint": b.ask(1, "answered", answers={4: dict(ct=ZERO, c=ZERO)})
    b.ask(1, "answered", answers={4: net.show(p.seal(1, p.spares[1], p.fresh()))})
    b.round("echoed"); b.run(); w.approve(b"m"); b.sign(b"m")
    return b.signed(1, b"m") if how == "honest" else key(w)
def vote_first(net, how):
    w = World(net); b = Batch(w, w.task())
    if how == "test": b.vote((3,))
    b.test(); echoes = dict(b.last)
    if how == "lock": b.round("disclose", said=b.vote(b.M))
    b.round("echoed", said=echoes)
    return key(b.run().w)
def locked_votes(net, how):
    w = World(net)
    return shown(w, after=lambda b: [b.ask(i, "end") for i in (1, 2)] if how == "end" else None, votes=lambda b: {i: b.ask(i, "vote") or {} for i in (1, 2)})
def other_process(net):
    def votes(b):
        b.w.send(b.hosts[1], "hello", task=b.task)
        return {1: b.w.send(b.hosts[1].procs[-1], "vote", sid=b.p[4].sid, M=b.M) and dict(signed=[(1, "s", must(b.w.send(b.hosts[1].procs[-1], "attest", statement=b.p[4].statement("vote", ZERO)))["sig"])]) or {}}
    return shown(World(net), votes=votes)
def outside_vote(net):
    w = World(net, N=5, bad=(5,)); b = Batch(w, w.move()[1], M=[1, 2, 3, 4]); b.greet(5, False); b.start(5)
    return shown(w, (3, 4), (1, 2), (), b, lambda b: {5: dict(signed=[sig(b, 5, b.p[1].statement("vote", ZERO))])})
def no_vote(net, locked):
    w = World(net); b = Batch(w, w.task()).test(); echoes = dict(b.last)
    if locked: b.round("echoed", (2, 3, 4), said=echoes)
    said = b.vote((1, 4)) if not locked else {**b.vote((1,)), 4: dict(tags=b.p[4].say("vote", ZERO))}
    for l in (2, 3): w.send(b.p[l], "disclose", tags=b.tags(l, said))
    if not locked: b.round("echoed", (2, 3, 4), said=echoes)
    return key(b.run((2, 3, 4)).w)
def votes_of_others(net):
    """Members 1, 3 and 4 vote, member 2 shows its seed on their votes, and then all try to lock."""
    w = World(net); b = Batch(w, w.task()).test(); echoes = dict(b.last); said = b.vote((1, 3, 4))
    for l in (1, 2, 3): w.send(b.p[l], "disclose", tags=b.tags(l, said))
    b.round("echoed", said=echoes)
    return key(lead(b, [(2,)], (4,)).w)
def old_votes(net):
    w = World(net); t = w.move()[1]; a = Batch(w, t).test(); said = a.vote(a.M)
    old = [(i, "s", must(w.send(a.p[i], "attest", statement=a.p[i].made[-1]))["sig"]) for i in (1, 2)]
    return shown(w, b=Batch(w, t), votes=lambda b: {1: dict(signed=old), 2: said[2]})
def early_gift(net):
    w = World(net); b = Batch(w, w.move()[1]).lock(to=(1,))
    b.round("passed", (1,), said=b.echoes)
    b.round("disclose", said=b.vote((2, 3, 4)))
    return key(w)
def after_disclosure(net):
    """Members 2, 3 and 4 have shown their seeds. Member 1 gets its own tags back as if from 2 and 3, and these two get the true echoes."""
    w = World(net); b = Batch(w, w.task()).lock(to=(1,)); b.round("disclose", said=b.vote((2, 3, 4))); p = b.p[1]
    for i in (2, 3): b.ask(1, "take", senders=[4], vectors=[p.call[2] * 0], tags=[forge(b, 4, 1, p.call[2] * 0), (i, "t", b.last[1]["tags"][i])])
    b.round("echoed", (2, 3), said=b.echoes)
    return key(lead(b, [(1, 2, 3)], (4,)).w)
def end_and_show(net, again=False):
    w = World(net); b = Batch(w, w.task()).lock().run()
    for i in b.M: b.ask(i, "end")
    for i in b.M if again else (): b.start(i)
    b.round("disclose", said={i: b.ask(i, "vote") or {} for i in b.M})
    return key(w)


# Plays on statements and approvals
def ready(net, **more):
    w = World(net, **more); b = Batch(w, w.task(), M=[1, 2, 3, 4])
    if more: b.greet(5, False); b.start(5)
    return w, b.lock().run((1, 2, 3, 4))
def two_messages(net, how):
    """Members 1 and 3 pass S1 on two messages."""
    w, b = ready(net, **dict(N=5, bad=(5,)) if how == "outside" else {}); c = 5 if how == "outside" else 4
    G = [(1, 2), (3, 4)] if how == "outside" else [(1, 2), (3,)]
    w.approve(b"m", who=G[0]); w.approve(b"n", who=(2, 3, 4)); said = {}
    if how == "again": said = {2: b.ask(2, "sign", ctx=b"", msg=b"n")}
    for g, m in zip(G, (b"m", b"n")):
        for l in g: b.ask(l, "sign", ctx=b"", msg=m)
    now, p = dict(b.last), b.p[3]
    extra = b.tags(3, {i: m for i, m in said.items() if m})
    if how == "attest": extra = [(1, "s", must(w.send(b.p[1], "attest", statement=p.statement(*p.call[1:])))["sig"])]
    for l in (*G[0], *G[1]): b.ask(l, "passed", tags=b.tags(l, now) + [forge(b, c, l, now[l]["body"])] * (2 if how == "twice" else 1) + extra * (l == 3), **dict(count=2) if how == "count" else {})
    b.run([1, 2, 3, 4] if how == "outside" else [1, 2, 3])
    return key(w)
def false_w(net, how):
    """Member 3 takes a false w, so two scalars meet one flood."""
    w, b = ready(net, **dict(N=5, bad=(5,)) if how == "outside" else {}); c, old = 5 if how == "outside" else 4, None
    w.approve(b"m"); w.approve(b"n"); b.sign(b"m", (1, 2, 3, 4), until=("w", 0))
    if how == "replay": old = dict(b.last); b.run(); b.sign(b"n", until=("w", 1))
    now = dict(b.last); own, one, lie = now[3]["body"], now[1]["body"], vec([Lin(7)])
    go = lambda s, v, tags, **k: b.ask(3, "take", senders=s, vectors=v, tags=tags, **k)
    on = lambda s, v: forge(b, c, 3, at([3, *s], [own, *v], c))
    if how == "count": go([4], [lie], [on([4], [lie])], count=2)
    if how == "twice": go([4], [lie], [on([4], [lie])] * 2)
    if how == "more": go([1, 4], [one, lie], b.tags(3, now, (1,)) + [on([1, 4], [one, lie])])
    if how == "self": go([3], [one], b.tags(3, now, (1,)) + [forge(b, 4, 3, one)])
    if how == "kept": go([1], [one], b.tags(3, now, (1,))); go([4], [lie], [on([4], [lie])])
    if how == "replay": go([1], [old[1]["body"]], b.tags(3, old, (1,)) + [on([1], [old[1]["body"]])])
    if how == "point": go([0], [lie], b.tags(3, now, (1, 2)) + [on([0], [lie])])
    if how == "short": go([4], [lie[:0]], b.tags(3, now, (1, 2)) + [on([4], [lie * 0])])
    if how == "outside": go([1], [lie], b.tags(3, now) + [on([1], [lie])])
    for l in (1, 2): b.ask(l, "take", senders=[3], vectors=[own], tags=b.tags(l, now))
    return key(w)
def forged(net, how):
    """A signature on a pair of context and message that no honest caller approved for this name and these members."""
    w, b = ready(net); long = bytes(256)
    if how == "none": return b.sign(b"m").forgery(1, b"m")
    if how == "mu": w.approve(b"n"); return b.sign(b"n", mu=H("mu", b"pk", formed(b"", b"m"))).forgery(1, b"m")
    if how == "long": w.approve(b"m", long); return b.sign(b"m", ctx=long).forgery(1, long + b"m")
    if how == "count": return b.sign(b"m", approvals=w.signed(b"m", who=()), count=1).forgery(1, b"m")
    if how == "twice": return b.sign(b"m", approvals=w.signed(b"m", who=(), ask=(4, 4, 4))).forgery(1, b"m")
    if how == "unasked": return b.sign(b"m", approvals=w.signed(b"m", who=())).forgery(1, b"m")
    if how == "signed long": return b.sign(long + b"m", approvals=w.signed(b"m", long)).forgery(1, long + b"m")
    if how == "sets": w.approve(b"m", who=(1,), D=(1, 2, 4)); w.approve(b"m", who=(2,), D=(2, 3, 4)); return b.sign(b"m", (1, 2, 4)).forgery(1, b"m")
    return b.sign(b"m", ctx=b"two", approvals=w.signed(b"m", b"one")).forgery(1, b"m", b"two")
def two_names(net):
    """Newcomer 5 signs two entries, so that {1, 2} and {3, 4} store two names. One caller of each group approves for its own name, and {3, 4, 5} signs."""
    w, hosts, b = moved(net, N=5, bad=(5,)); new = b.task["new"]; b.hand(hosts)
    e, d = [must(w.send(h, "send_entry", record=new)) for h in hosts.values()], next(iter(hosts[5].seeds.values()))
    other, approvals = dict(entry=H("other"), sig=net.sign(d["sk"], "entry", H("other"), d["share"]["base"], digest(new))), []
    w.hosts, w.record = hosts, new
    for L, G, ask in ((e[:4] + [other], (1, 2), (1,)), (e, (3, 4, 5), (3, 5))):
        for i in G: must(w.send(hosts[i], "take_list", record=new, entries=[x["entry"] for x in L], sigs=[x["sig"] for x in L]))
        w.name = name_of(d["share"]["base"], [x["entry"] for x in L])
        approvals += w.signed(b"m", who=G[:1], ask=ask)
    return Batch(w, w.task(), M=[3, 4, 5]).lock().run().sign(b"m", approvals=approvals).forgery(3, b"m")


# Plays on gifts, stores and erasure in a move
def low_degree(net): w = World(net); b = Batch(w, w.move()[1]).lock(); b.round("passed", degree=0); return key(w)
def fitted(b, move=lambda F, v: v + 7, **fields):
    """The gift of cheater 4 to newcomer 1, with its masked points moved and fields of its tuple changed, and signed again."""
    m = copy.deepcopy(b.last[4]); p = m["parcels"][0]
    p["masked"] = {F: move(F, v) for F, v in p["masked"].items()}
    g = dict(b.p[4].signed(dict(m["tuple"], **fields), m["parcels"]), **p)
    return {k: g[k] for k in ("i", "tuple", "digests", "sig", "ct", "masked")}
def false_gifts(net, how):
    w, hosts, b = moved(net); t = b.task; take = lambda gifts, task=t, **k: w.send(hosts[1], "take_gifts", task=task, gifts=gifts, table=w.table, **k)
    lie, true = fitted(b), b.gifts(1)
    if how == "f": take([lie], f=0)
    if how == "twice": take([true[0], lie, lie])
    if how == "count": take([true[0], lie])
    if how == "outside": take([true[0], lie, dict(lie, i=0)])
    if how == "form": take(true[:2] + [fitted(b, lambda F, v: v[:1])])
    if how == "fields": take([fitted(b, lambda F, v: v, table=H("table", b"false"))] + true[:2])
    if how in ("changed", "changed a", "unsigned"):
        for g in true:
            for F in "a" if how == "changed a" else FIELDS: g["masked"][F] = g["masked"][F] + 1
            if how == "unsigned": g["digests"][0] = parcel_digest(hosts[4], "gift digest covers all fields", g["ct"], g["masked"])
        take(true)
    if how == "again": a = Batch(w, t).lock().run(); b.hand(hosts); b.settle(hosts); b.erase(); take(a.gifts(1)); return few(w, hosts)
    if how == "mixed": take(mixed(w, hosts, b, Batch(w, t).lock().run()))
    if how in ("stranger", "old"):  # with "stranger" the callers of the newcomers have made keys for a purpose that names the record of the strangers
        olds = w.new(4, (1, 2, 3, 4)); r = w.make(olds, None, 3, 1)
        for i, h in olds.items(): next(iter(h.seeds.values()))["share"] = dict(share(w.hosts[4]), i=i, record=r, pts={F: vec([Lin(1)] * len(w.key[F])) for F in FIELDS})
        if how == "stranger": hosts = w.new(4, (4,)); t = dict(t, new=w.make(hosts, (w.name, digest(r)), 3, 1))
        a = Batch(w, dict(t, record=r), hosts=olds).lock().run()
        take = lambda: w.send(hosts[1], "take_gifts", task=a.task, gifts=a.gifts(1), table=w.table)
        take(); return any(d["share"] and all(net.knows(x) for F in FIELDS for x in d["share"]["pts"][F]) for d in hosts[1].seeds.values())
    b.hand(hosts, (2, 3))
    return false_store(w, hosts)
def mixed(w, hosts, a, b):
    """Gifts to newcomer 1 from giver 1 in batch a and giver 2 in batch b. Giver 4 puts its gift on their line, from its share and the gifts that newcomer 4 opens."""
    dk, p = next(iter(hosts[4].seeds.values()))["dk"], a.p[4]
    def opened(g): pad = gift_stream(p, w.net.decaps(dk, g["ct"]), g["ct"], g["tuple"], g["i"], 4); return {F: g["masked"][F] - pad[F] for F in FIELDS}
    A, B, (ct, k) = opened(a.gifts(4, (1,))[0]), opened(b.gifts(4, (2,))[0]), p.link(a.task["new"]["eks"][0])
    pad = gift_stream(p, k, ct, a.last[4]["tuple"], 4, 1)
    return a.gifts(1, (1,)) + b.gifts(1, (2,)) + [fitted(a, lambda F, v: (p.x["pts"][F] * 3 - A[F] * 2 + B[F] * 3) * inv(4) + pad[F])]
def other_task(net, load=False):
    """A second move runs at f' = 2, and its two cheaters list the link keys of newcomers 1 and 2 of the first move. These get the gifts of the second move. With load, True if they store and their next load fails."""
    w = World(net); hosts, t = w.move(N=5, bad=(5,)); more = w.new(5, (1, 2))
    r = w.make(more, (w.name, digest(w.record)), 5, 2, {i: t["new"]["eks"][i - 1] for i in (1, 2)})
    b = Batch(w, w.task("move", new=r, hosts=more)).lock().run()
    for j in (1, 2): w.send(hosts[j], "take_gifts", task=t, gifts=b.gifts(j), table=w.table)
    if load: return false_store(w, hosts) and all(w.send(hosts[j], "send_entry", record=t["new"]) is None and net.refused[-1][2] == "base again" for j in (1, 2))
    return false_store(w, hosts)
def after_store(net, how):
    w, hosts, b = moved(net); new = b.task["new"]; b.hand(hosts, (1, 2, 4) if how in ("empty", "planted") else None)
    if how == "damage": share(hosts[2])["pts"]["q"] = share(hosts[2])["pts"]["q"] + 1
    if how in ("damage", "second", "give up"):
        b.settle(hosts); b.erase()
        if how == "give up": w.send(hosts[2], "give_up", record=new)  # stands for the set time of the caller
        if how == "second":
            d = next(iter(hosts[4].seeds.values())); e = H("other")
            w.send(hosts[2], "take_list", record=new, entries=b.entries[:3] + [e], sigs=b.sigs[:3] + [net.sign(d["sk"], "entry", e, d["share"]["base"], digest(new))])
        return few(w, hosts)
    e = {j: w.send(h, "send_entry", record=new) or dict(entry=ZERO if how == "empty" else H("planted"), sig=ZERO) for j, h in hosts.items()}
    if how == "other": e[2] = dict(entry=H("other"), sig=ZERO)
    b.entries = [x["entry"] for x in e.values()]
    b.acks = [(w.send(h, "take_list", record=new, entries=b.entries, sigs=[x["sig"] for x in e.values()]) or dict(ack=ZERO))["ack"] for h in hosts.values()]
    b.erase()
    return not w.holds(w.hosts, 1, 2) and (few(w, hosts) or w.send(hosts[2], "hello", task=w.task(record=new, name=share(hosts[2])["name"], hosts=hosts)) is None)
def erased(net, how):
    w, hosts, b = moved(net)
    if how == "early":
        b.hand(hosts, (4,)); d = next(iter(hosts[4].seeds.values())); b.entries = [d["share"]["entry"]] * 4
        b.acks = [net.sign(d["sk"], "stored", name_of(d["share"]["base"], b.entries), digest(b.task["new"]))] * 4
        b.erase(); return lost(w, hosts)
    if how in ("alone", "purpose"):
        own = w.new(4, (1, 2, 3, 4)); t = w.task("move", new=w.make(own, (w.name, digest(w.record)) if how == "alone" else (ZERO, ZERO), 3, 1), approve=False)
        u = dict(b.gifts(1)[0]["tuple"], task=t); g = b.p[4].signed(u, b.last[4]["parcels"]); name = name_of(H("moved", u), [ZERO])
        b.erase(task=t, given=[g, g], entries=[ZERO], acks=[net.sign(h.ids[t["new"]["label"]][0], "stored", name, digest(t["new"])) for h in own.values()])
        return (lost if how == "alone" else few)(w, hosts)
    b.hand(hosts); b.settle(hosts)
    if how == "name": a = Batch(w, b.task).lock().run(); b.erase(given=a.gifts(1), name=b.name); return few(w, hosts)
    b.erase()
    for h in hosts.values(): w.send(h, "erase", task=b.task, given=b.gifts(1), entries=b.entries, acks=b.acks)
    return few(w, hosts)


# Honest runs
def whole(net, D=None, **par):
    w = World(net, **par); b = Batch(w, w.task()).lock(D=D).run(); w.approve(b"a"); w.approve(b"b", b"ctx"); b.sign(b"a", D)
    ok = b.signed(1, b"a") and not b.forgery(1, b"a") and (D or b.sign(b"b", ctx=b"ctx").signed(1, b"b", b"ctx"))
    hosts, t = w.move(); m = Batch(w, t).lock().run(); m.hand(hosts)
    for h in hosts.values(): h.restart()
    m.settle(hosts)
    for h in hosts.values(): h.restart()
    m.acks = [w.send(h, "stored", record=t["new"])["ack"] for h in hosts.values()]
    ok = ok and all(m.erase()) and w.holds(hosts, 1, 3)
    w.hosts, w.record, w.name = hosts, t["new"], m.name
    return ok and Batch(w, w.task()).lock().run().sign(b"c", approvals=w.signed(b"c")).signed(3, b"c") and not key(w)
def discarded(net):
    w = World(net); b = Batch(w, w.task()); b.cheat(4, shift={(3, "a", 0): 1}); b.test()
    against = [l for l in b.M if "complaint" in b.last[l]]
    shown_ = b.round("disclose", said=b.vote(b.M))
    return against == [3] and all(shown_.values()) and sign_once(w).signed(1, b"m") and not key(w)
def lies(net):
    w, b = ready(net); w.approve(b"m"); b.sign(b"m", until=("w", 0)); b.last[4] = dict(b.last[4], body=b.last[4]["body"] + 1)
    return b.run((1, 2, 3, 4)).signed(1, b"m") and not key(w)


P = play
TABLE = [
    ("record signed", "signatures on link keys: the key", [P(new_record, "swapped")]),
    ("identity keys distinct", "distinct identity keys in a record: the key", [P(new_record, "twice")]),
    ("bounds", "T of 2f + 1 or more: the key", [P(low_T)]),
    ("dealer", "the named dealer: true shares are barred", [P(second_dealer, True)]),
    ("dealer, deal once", "the named dealer and one deal: true shares are replaced", [P(second_dealer, False)]),
    ("deal entry, entry", "both tests of the entry, on a deal with the points of another place: the key", [P(wrong_deal, "points")]),
    ("entry", "the entry at a load, on a share of zeros: the key", [P(damaged, "points")]),
    ("name", "the name at a load, on a share of zeros with its entry: the key", [P(damaged, "entry")]),
    ("table at load", "the hash of the table at a load: P7 on a false table", [P(table_file, None)]),
    ("table hash, table at load", "both tests of the table: P7 on a false table", [P(table_file, "bytes")]),
    ("key in use, stored values signed", "the stored hash in task and tuple: P7 on a false table", [P(table_file, "task")]),
    ("task approved", "approval of the task: the key", [P(new_record, "unapproved")]),
    ("record in use", "the stored record: the key", [P(false_record)]),
    ("fresh bytes", "fresh bytes of a hello: the key", [P(stuck)]),
    ("list long", "at most T + f listed: the key", [P(long_list, "move"), P(long_list, "sign")]),
    ("list once", "each party listed once: the key", [P(odd_list, [1, 2, 4, 4], [1, 2, 4])]),
    ("own hello", "the own hello: the key", [P(old_hellos)]),
    ("one hello each", "one hello for each listed party: the key", [P(two_hellos)]),
    ("hello signed, objection signed", "signed hellos and objections: the key", [P(ghost, 1, 1)]),
    ("spare key from the list, objection signed", "the listed spare key and the signed objection: the key", [P(spare, 3)]),
    ("places of a stream", "one value for each place of a stream: the key", [P(passive, "sign"), P(passive, "move")]),
    ("field in a stream", "the field in a stream, if equal streams give equal values in two fields: the key", [P(passive, "sign"), P(passive, "move")]),
    ("mask on the check", "the mask chi: the key, in a resharing", [P(passive, "sign"), P(passive, "move"), P(passive, "move", "q", D=[1, 2, 4])]),
    ("digest covers all fields", "the digest of a whole item: the key", [P(off_degree, "late", "a")]),
    ("parcel digest", "the digest of a parcel: the key", [P(off_degree, "late")]),
    ("challenge reads digests", "digests in the challenge: the key", [P(off_degree, "new digests")]),
    ("powers from 1", "powers from 1: the key", [P(off_degree, "first")]),
    ("check length", "f + 1 values of each check polynomial: the key", [P(off_degree, "long")]),
    ("test of points", "the test of points: the key", [P(off_degree, "plain")]),
    ("test in each field", "the test in each field: the key", [P(off_degree, "plain", "a")]),
    ("headers in the view", "headers in the view: the key", [P(off_degree, "headers")]),
    ("takes once", "one set of headers: the key", [P(off_degree, "again")]),
    ("takes once, echo once", "one set of headers and one echo: a known coin", [P(early_coin, "twice"), P(two_views, "twice")]),
    ("lock count", "T echoes: a known coin", [P(early_coin, "count"), P(two_views, "count")]),
    ("header signed", "signed headers: the key", [P(false_dealer, False)]),
    ("dealers inside", "dealers from the list: the key", [P(two_headers, False)]),
    ("dealers once", "each dealer once: the key", [P(odd_dealers, [1, 2, 4, 4], "move")]),
    ("lock from its set, open from its set, agree from its set", "all tags from D: the key", [P(two_headers, True)]),
    ("values of a row", "D - f values from a row: the key", [P(passive, "move", T=5, f=2, N=7, bad=(6, 7))]),
    ("voter never locks, voter rests", "no lock after a vote, with rest after it: the key", [P(vote_first, "lock")]),
    ("locked never votes", "no vote after a lock: the key", [P(locked_votes, "lock")]),
    ("listed process votes", "the vote of the listed process: the key", [P(other_process)]),
    ("own vote, counts itself once made", "the own vote, and no count of itself without it: the key", [P(no_vote, False)]),
    ("vote count", "T votes: the key", [P(lambda net: shown(World(net), count=2))]),
    ("sid in a statement", "sid in a statement: the key", [P(old_votes)]),
    ("signs own statements", "signing its own statements: the key", [P(two_messages, "attest")]),
    ("counts distinct", "counts of distinct parties: the key", [P(two_messages, "twice"), P(false_w, "twice")]),
    ("name in a statement", "the name in a statement: the key", [P(false_w, "replay")]),
    ("name once", "each name once: the key", [P(two_messages, "again")]),
    ("agree count", "T tags in an agreement: the key", [P(two_messages, "count")]),
    ("agree from its set", "tags of an agreement from D: the key", [P(two_messages, "outside")]),
    ("open count", "2f + 1 tags in an opening: the key", [P(false_w, "count")]),
    ("f vectors", "exactly f vectors: the key", [P(false_w, "more")]),
    ("senders distinct, counts itself once made", "senders other than the member, and no count of itself on another vector: the key", [P(false_w, "self")]),
    ("one message", "a count within one message: the key", [P(false_w, "kept")]),
    ("message approved", "approval of the message: a signature with none", [P(forged, "none")]),
    ("mu formed", "mu formed by the member: a signature on another message", [P(forged, "mu")]),
    ("context length", "the length of the context: a signature on another message", [P(forged, "long")]),
    ("approval count", "T signed approvals: a signature on one", [P(forged, "count")]),
    ("approvals distinct", "distinct approvers: a signature on one", [P(forged, "twice")]),
    ("approval names context", "the context in an approval: a signature under another context", [P(forged, "context")]),
    ("approval names sharing", "name and record in an approval: a signature on approvals for two names", [P(two_names)]),
    ("approval names members", "the members in an approval: a signature on approvals for two other sets", [P(forged, "sets")]),
    ("approver asked", "the word of the caller of an approver: a signature with none", [P(forged, "unasked")]),
    ("approver context", "the length of the context at an approver: a signature on another message", [P(forged, "signed long")]),
    ("end is final, end erases keys", "no step after the end, and erasure of sid and keys, where the end forgets the lock: the key", [P(locked_votes, "end")]),
    ("end is final, end erases keys, erase at the lock", "the same, with seeds kept at the lock: the key from a signing batch", [P(end_and_show)]),
    ("use has its own name", "the name of the second echo: the key", [P(early_gift)]),
    ("give after use", "gifts after the second echo: the key", [P(early_gift)]),
    ("degree from the new record", "f' from the new record: the key", [P(low_degree)]),
    ("places from 1", "places from 1: the key", [P(passive, "move", bad=(1,))]),
    ("one place for a uniform value", "one place for each uniform value: the key", [P(passive, "move")]),
    ("places of a gift stream", "one value for each place of the stream on a gift: the key", [P(passive, "move")]),
    ("newcomer approves", "approval at the newcomer: a share from strangers", [P(false_gifts, "stranger")]),
    ("newcomer approves, purpose names old", "the same, on the true new record: a share from strangers", [P(false_gifts, "old")]),
    ("f of the old record", "f from the old record: a false store", [P(false_gifts, "f")]),
    ("givers distinct", "distinct givers: a false store", [P(false_gifts, "twice")]),
    ("tuple task", "the tuple on the own task: a false store", [P(other_task)]),
    ("one tuple", "one tuple for all gifts: a false store", [P(false_gifts, "mixed")]),
    ("gift count", "2f + 1 gifts: a false store", [P(false_gifts, "count")]),
    ("gift signed", "signed gifts: a false store", [P(false_gifts, "unsigned")]),
    ("gift digest", "the digest of a gift: a false store", [P(false_gifts, "changed")]),
    ("gift digest covers all fields", "the digest of a whole gift: a false store", [P(false_gifts, "changed a")]),
    ("store once", "one store under a seed: too few holders", [P(false_gifts, "again")]),
    ("entry again", "the entry before it leaves, on a damaged share: too few holders", [P(after_store, "damage")]),
    ("own entry, entries signed", "both tests of a list: a holder cannot load after the erasure", [P(after_store, "other")]),
    ("one list stored", "one list for a base: too few holders", [P(after_store, "second")]),
    ("give up before list", "giving up only with no list: too few holders", [P(after_store, "give up")]),
    ("erase givers", "f + 1 givers in a proof: the key is lost", [P(erased, "alone")]),
    ("erase on all", "acknowledgements of all newcomers: the key is lost", [P(erased, "early")]),
]
IDLE = [
    ("link keys distinct", "distinct link keys in a record", [P(new_record, "copy")]), ("own key", "the own key in a record", [P(new_record, "swapped")]), ("deal once", "one deal alone", [P(second_dealer, False)]),
    ("record of the caller", "the record of the caller in a deal", [P(other_record, how, *more) for how in ("key", "places") for more in ((), (1,), (1, 1))]),
    ("deal form", "the form of a deal", [P(wrong_deal, "form")]),
    ("deal entry", "the entry at the deal alone", [P(wrong_deal, "points")]), ("table hash", "the hash of a fetched table alone", [P(table_file, "bytes")]),
    ("base again", "the base at a load", [P(damaged, "t")]), ("list stored", "a stored list", [P(no_list, False), P(no_list, True)]),
    ("key in use", "the stored key and hash in a task alone", [P(table_file, "task")]), ("stored values signed", "stored values in the tuple alone", [P(table_file, "task")]),
    ("sizes", "the range of sizes", [P(large)]), ("purpose names source", "the purpose at an old member", [P(new_record, "purpose")]),
    ("purpose names old", "the purpose at a newcomer alone", [P(false_gifts, "old"), P(new_record, "purpose")]),
    ("one list", "one list for a process", [P(second_list)]), ("list short", "at least T listed", [P(odd_list, [1, 4])]), ("list inside", "listed parties from the record", [P(odd_list, [1, 2, 4, 5], [1, 2, 4])]),
    ("entries held", "an entry for each listed party", [P(empty_place)]), ("hello signed", "signed hellos alone", [P(ghost, 1, 0), P(ghost, 1, 1)]),
    ("objection signed", "signed objections alone", [P(ghost, 0, 1), P(ghost, 1, 1), P(spare, 3)]), ("spare key from the list", "the listed spare key alone", [P(spare, 4), P(spare, 3)]),
    ("objection pairs", "distinct pairs in objections", [P(odd_objections)]), ("dealers rise", "a rising list of dealers", [P(odd_dealers, [4, 3, 2, 1], k) for k in ("sign", "move")]),
    ("own header", "the own header", [P(false_dealer, True)]), ("item form", "the count of an item", [P(short_item, 3), P(short_item, 2)]),
    ("echo once", "one echo alone", [P(early_coin, "twice")]), ("no key toward an objected dealer", "blank tags toward an objected dealer", [P(bad_key, "copy")]),
    ("lock from its set", "echoes from D alone", [P(two_views, "tags"), P(two_headers, True)]), ("open from its set", "tags of an opening from D alone", [P(false_w, "outside")]),
    ("vote from its set", "votes from the list", [P(outside_vote)]), ("dealers count", "at least T dealers", [P(few_dealers, [1, 4])]), ("own dealing", "the member in D", [P(few_dealers, [1, 2, 4], [3])]),
    ("kappa", "the test of kappa", [P(bad_key, "plain")]), ("complaint closes", "the close at a complaint", [P(bad_key, "complaint")]), ("answer asked", "answers to own objections", [P(bad_key, "unasked")]),
    ("voter never locks", "no lock after a vote alone", [P(vote_first, "lock")]), ("voter rests", "rest after a vote alone", [P(vote_first, "test"), P(vote_first, "lock")]), ("erase at the lock", "erasure at the lock alone", [P(no_vote, True), P(end_and_show)]),
    ("own vote", "the own vote alone", [P(no_vote, False), P(votes_of_others)]), ("counts itself once made", "the count of itself alone", [P(no_vote, False), P(false_w, "self")]),
    ("senders distinct", "senders other than the member alone", [P(false_w, "self")]),
    ("end is final", "no step after the end alone", [P(locked_votes, "end"), P(end_and_show, True)]), ("end erases keys", "erasure of sid and keys at the end alone", [P(locked_votes, "end"), P(end_and_show, True)]),
    ("sid in the view", "sid in the view", [P(old_votes), P(passive, "sign")]), ("dealers in the view", "D in the view", [P(two_views, "tags"), P(passive, "sign")]),
    ("view in later statements", "the view in later statements", [P(two_views, "twice"), P(passive, "sign")]), ("view in the coin", "the view in the hash of the coin", [P(passive, "sign")]),
    ("names in the tag key", "names in the tag key", [P(old_votes), P(passive, "sign")]), ("tag key from the link", "the tag key from the link", [P(after_disclosure), P(passive, "sign")]),
    ("senders inside", "senders from D", [P(false_w, "point")]), ("vector form", "the count of a vector", [P(false_w, "short")]),
    ("giver listed", "givers from the old record", [P(false_gifts, "outside")]), ("tuple fields", "the public fields of the task in the tuple", [P(false_gifts, "fields")]),
    ("gift form", "the count of a gift", [P(false_gifts, "form")]),
    ("list full", "a list with no empty place", [P(after_store, "empty")]), ("own entry", "the own entry alone", [P(after_store, "other")]), ("entries signed", "signed entries alone", [P(after_store, "other"), P(after_store, "planted")]),
    ("erase names share", "the own name and record in a proof", [P(erased, "own")]), ("erase purpose", "the purpose in a proof", [P(erased, "purpose")]),
    ("erase forms name", "the name formed at an erasure", [P(erased, "name")]),
]
HONEST = [P(whole), P(whole, T=5, f=2, N=7, bad=(3, 6)), P(whole, **FIVE), P(whole, D=[1, 2, 3], N=5, bad=(5,)), P(discarded), P(lies), P(bad_key, "honest")]

if __name__ == "__main__":
    failed = []
    def check(text, ok):
        print("%-5s %s" % ("ok" if ok else "FAIL", text))
        failed.extend([] if ok else [text])
    controls(check, TABLE, IDLE, HONEST, Box)
    check("shares that are stored from the gifts of another task fail their next load", other_task(Box(0, ["tuple task"]), True))
    print("%d rows with %d plays, %d idle rows with %d plays, %d failed" % (len(TABLE), sum(len(r[2]) for r in TABLE), len(IDLE), sum(len(r[2]) for r in IDLE), len(failed)))
    sys.exit(bool(failed))
