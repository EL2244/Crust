"""Plays and honest runs for own_key_inputs.py. A play gives True if its move worked."""
import random

from _own_key_world import *


def honest(N, rule, seeded, hashed, silent):
    """Two epochs. A message stays shut until its release point, and opens at each honest node, also after a restart and after the epoch."""
    def run(n):
        n.open(N, rule, seeded, hashed, cheat=range(N - (N - 1) // 3, N) if silent else (), roots=not hashed)
        live = n.good
        for p in n.p if hashed else ():
            p.lasting()
            p.source = "known"
            p.new_root()
        for e in (1, 2):
            n.prepare(e, (2, 3, L - 1))
            app, s = n.join(App, "app"), n.join(Sender, b"ann", hashed=hashed, least=n.T)
            hashed and s.lasting()
            ok = n.begin(e, live)
            n.add(n.post(3, e, s), view=(e, 1))
            ok = ok and n.run(live, 3, lambda p, who, call, m: m["view"] < 3) and not n.early()
            live[0].crash()
            ok = ok and live[0].begin(epoch=e) and n.run(live)
            [p.end() for p in live]
            last = n.post(L - 1, e, s) is None
            n.msg = n.blocks[-1]["posts"][0]
            if not (ok and last and not n.blocked() and all(n.reads(p, True) == M and len(p.serve(epoch=e, view=L - 1)) >= n.T for p in live)
                    and app.verdicts(epoch=e, view=3, given=live[1].serve(epoch=e, view=3)) == [(b"ann", b"bid", M, False)]):
                return False
            n.readers = list(n.p)
        return True
    return run


def grown(N, rule, seeded):
    """Two epochs whose blocks follow from votes. The blocks of the first hold the plan, batches and seed of the second, and the first block of the second holds the message."""
    def run(n):
        n.open(N, rule, seeded, cheat=range(N - (N - 1) // 3, N)).prepare(1, (2,))
        app = n.join(App, "app")
        if not (n.begin() and n.run(posts=n.ahead(2, (4,))) and len(n.blocks) == 2 * L - 1 and n.post(4, 2, least=n.T) and n.begin(2)):
            return False
        shut = []
        n.run(posts=lambda height: [n.msg] if height == 2 * L else [], until=lambda: shut.append(n.early()))
        return (len(n.blocks) == 3 * L - 1 and not any(shut) and not n.blocked() and all(n.reads(p, True) == M for p in n.good)
                and app.verdicts(epoch=2, view=4, given=n.good[0].serve(epoch=2, view=4)) == [(b"ann", b"bid", M, False)])
    return run


def roll_back(n):
    n.open().prepare()
    n.begin() and n.run()
    [p.end() for p in n.p]
    n.relaunch()
    return n.prepare().post() and n.early()


def root(how):
    def play(n):
        hashed = how not in ("torn root", "late", "late key", "late old key", "stale")
        n.open(hashed=hashed, roots=how != "zero")
        p, more = n.p[1], ()
        if how == "zero":
            for q in n.p:
                q.source = "zero" if q is p else "sound"
                q.lasting()
                q.source = "known" if q is p else "sound"
                q.new_root()
        if how == "renewed":
            p.source = "known"
            p.lasting(word=False)
        if how in ("old key", "late old key"):
            n.loot.append(p.disk["key"])
        if how == "repeats":
            p.source = "repeats"
            p.new_key()
            p.new_root()
        if how in ("repeats", "stale"):
            n.loot.append(p.root())
        if how == "stale":
            p.new_key()
            p.new_root()
        if how in ("torn lasting", "torn root"):
            name = "lasting" if hashed else ("root", p.vk)
            p.disk[name] = (p.disk[name][0][:1] + bytes(31), p.disk[name][1])
            p.crash()
            more = [bytes([x]) + bytes(31) for x in range(256)]
        if how in ("old key", "late old key", "repeats", "torn lasting", "late zero", "renewed"):
            p.leave()
            p.source = {"repeats": "repeats", "late zero": "zero", "late old key": "sound"}.get(how, "known")
            p.new_key()
            p.new_root()
        n.prepare().post()
        if how == "late key":
            n.loot.append(p.disk["key"])
        if how.startswith("late"):
            p.leave()
            n.loot.insert(0, ZERO)
            n.steal(p)
        return n.early(more)
    return play


def one_more_key(n, read):
    """All rules hold. Party 1 has erased its vote key, which was read before. Node 2 still votes, and party 0 brings it nullifications of views 1 to 3 on the keys of 0, 1 and 2."""
    n.open().prepare().post()
    key = n.p[1].disk["key"] if read else H("no key")
    n.p[1].leave()
    p = n.p[2]
    p.begin(epoch=1)
    for view in (1, 2, 3):
        p.timeout()
        n.drain()
        if not p.voted("nullify", view):
            return False
        forged = dict(place=1, sig=n.sign(key, n.body(n.start["dom"], 1, 1, "nullify", view, None)), field=ZERO)
        p.cert(peer=0, **n.cert([n.vote(0, "nullify", view, None), forged, n.sent("vote", "nullify", view, 2)]))
    p.timeout()
    return n.early()


def no_opener(n):
    """All rules hold. Node 3 sees no vote of views 3 and 4, and party 0 brings it both finalizations bare. The full finalization of view 3 comes after the bare one."""
    n.open().prepare().post()
    p = n.p[3]
    n.begin() and n.run(keep=lambda q, who, call, m: q is not p or m["view"] < 3, until=lambda: all(("finalize", 4) in q.j["certs"] for q in n.p[:3]))
    for view in (3, 4):
        p.cert(peer=0, **n.cert([n.sent("vote", "finalize", view, j) for j in (0, 1, 2)], None))
    p.cert(peer=1, **n.sent("cert", "finalize", 3, 1))
    return (n.run(keep=lambda q, who, call, m: q is not p or m["view"] > 4) and n.reads(p) == "wait" and all(n.reads(q) == M for q in n.p[1:3])
            and p.read(epoch=1, view=3, label=n.msg[5], data=n.msg[6], given=n.p[1].serve(epoch=1, view=3)) == M)


def same_root(n):
    """All rules hold, and the source of node 1 repeats. It draws two roots under one vote key, and one under the next."""
    p, roots = n.open(hashed=True).p[1], []
    p.source = "repeats"
    for turn in (False, False, True):
        turn and (p.leave(), p.new_key())
        p.new_root()
        roots.append(p.root())
    return roots[0] == roots[1] != roots[2]


def same_bytes(n, source):
    """All rules hold. A sender with a hedge seals one message twice under one label, and then another message."""
    s = n.open().prepare().join(Sender, b"ann", hashed=True)
    s.lasting()
    s.source = source
    x = [s.seal(epoch=1, view=3, purpose=b"bid", message=m)[6] for m in (M, M, M2)]
    return x[0] == x[1] != x[2]


def old_batch(n, first):
    """All rules hold. Node 1 signs its digests, loses its root and signs again on a new one. With first, party 0 places the earlier batch ahead."""
    p, held = n.open().p[1], []

    def lose():
        held.append(p.batch(epoch=1))
        p.crash()
        del p.disk["root", p.vk]
        p.new_root()
    n.prepare(planned=lose, digests=held if first else ())
    return 1 not in n.p[2].table(1, 3)["slot"]


def wander(n, N, rule, steps=500):
    """A random run. The network delivers, drops and reorders, timers fire, hosts fail and start again on any floor, and f cheaters send votes and certificates with true, false or no fields.
    It gives the set of what was seen: early (the message was read early), blocked (an honest peer was blocked), passed (a certificate can be formed one view above the last opener),
    and few (from then on, fewer than T - f honest nodes hold the releases of an opener)."""
    r = random.Random(n.rng.bytes(8))
    u, false = r.randrange(2, L - 1), r.choice((0, 0, 0.1, 0.5))
    n.open(N, rule, cheat=r.sample(range(N), (N - 1) // 3)).prepare(1, range(1, L)).post(u)
    n.begin(1, n.good)
    seen, votes, fields = set(), {}, 0
    spoil = lambda x: r.choice((H("junk"), ZERO)) if r.random() < false else x
    for _ in range(steps):
        for who, call, m in n.drain():
            call == "vote" and votes.setdefault((m["kind"], m["view"], m["payload"]), {}).update({who: m})
        p, j, a = r.choice(n.good), r.choice(sorted(n.C)), r.random()
        view, kind = max(1, p.view + r.choice((-2, -1, 0, 0, 0, 1, 2))), r.choice(("notarize", "nullify", "finalize"))
        full = [k for k, got in votes.items() if len(got) + n.f >= n.T]
        if a < 0.6:
            for who, call, m in r.sample(n.wire[-40:], min(2, len(n.wire))):
                who != p.name and getattr(p, call)(peer=who, **m)
        elif a < 0.68:
            p.timeout()
        elif a < 0.78:
            v = n.vote(j, kind, view, None if kind == "nullify" else r.randrange(1, min(view, L) + 1))
            p.vote(peer=j, **dict(v, field=spoil(v["field"])))
        elif a < 0.96 and full:
            k = r.choice(full[-6:])
            both = {**votes[k], **{i: n.vote(i, *k) for i in n.C}}
            S = [both[i] for i in sorted(r.sample(sorted(both), n.T))]
            c = n.cert(S, None if r.random() < (0.5 if k[0] == "finalize" else false) else [spoil(v["field"]) for v in S])
            if a < 0.93:
                p.cert(peer=j, **c)
            else:
                c.pop("channel")
                p.crash()
                p.begin(epoch=1, floor=c)
        elif a < 0.98:
            p.mem[r.choice(("fuse", "early fuse"))] = (kind, view)
        else:
            p.hint(view=view + 1)
            p.serve(epoch=1, view=u)
            if false and n.wire:
                who, call, m = r.choice(n.wire)
                getattr(p, call)(peer=j, **m)
        [q.begin(epoch=1) for q in n.good if not q.mem]
        now = len(set(n.loot + fields_in(n.queue)))
        if now > fields and n.early():
            seen.add("early")
        fields = now
        if n.blocked():
            seen.add("blocked")
        if any(k[1] >= u + (2 if rule == "B" else 1) for k in full):
            seen.add("passed")
            held = lambda q: sum(passes(n.tab, i, x) for i, x in q.disk.get("openers", {}).get((n.start["id"], 1, u), {}).items())
            if sum(held(q) >= n.tab["t"] for q in n.good) < n.T - n.f:
                seen.add("few")
    return seen


def crash(n):
    """Node 1 fails after it has signed its keys, and party 0 is silent."""
    n.open().prepare(1, range(1, L))
    n.p[1].crash()
    return n.begin(1, n.good) and n.stopped()


def false_plan(n):
    n.open().prepare(first=[n.plan(views=(7,), ruled=False)])
    return all(p.closed(1) and not p.table(1, 3) for p in n.good)


def many_plans(n, R=4000):
    """All parties post digests under many plans, and the plan is named once the seed has opened."""
    n.open(seeded=True, cheat=range(4))
    n.readers, keys = [], [p.vk for p in n.p]
    boards = [Board(n, n.start["id"], n.plan(h=(1, 2, 3, 5), name=(H(n.src[1]), 2, v))[1], keys) for v in range(R)]
    sign = lambda b, j: ("batch", b.stage, j, b.batch(j, n.p[j].root())[0], n.sign(n.p[j].disk["key"], b.batch(j, n.p[j].root())[1]))
    n.add(n.members(1))
    n.add(*[sign(b, j) for b in boards for j in range(4)])
    is_weak = lambda b: weak(secret(context(b.ep, 3), H("salt", b.ep, n.seed(2, b.plan["name"][2])[4]), 0, release(n.p[0].root(), context(b.ep, 3), 0)))
    b = next((b for b in boards[1:] if is_weak(b)), boards[0])
    n.add(("plan", b.plan), n.seed(2, b.plan["name"][2]))
    [b.take(0, j, (2, j), *sign(b, j)[3:]) for j in range(4)]
    b.close(n.seed(2, b.plan["name"][2])[4])
    n.add(*[sign(b, j) for j in range(4)])
    n.add()
    if not n.post():
        return False
    tab = n.join(App, "reader").table(1, 3)
    shown = lambda S: {j: release(n.p[j].root(), tab["cx"], j) for j in S}      # the cheaters hand two readers the releases of T signers each
    return {opened(n, tab, n.msg[5], shown(S), n.msg[6], True) for S in ((0, 1, 3), (1, 2, 3))} == {M, "refuse"}


def two_plans(n):
    """The rule gives a second plan, final at its own first height, after a message was sealed."""
    def stage(h, *first):
        n.fill(h[0] - 1)
        n.add(*first, n.plan(2, h=h))
        n.add(*[p.batch(epoch=2) for p in n.p])
        n.add(*[p.batch(epoch=2) for p in n.p])
    n.open(cheat=(), fixed=1 - L)
    stage((1, 2, 2, 3), n.members(2))
    n.post(3, 2)
    stage((6, 7, 7, 8))
    n.fill(2 * L - 1)
    return n.begin(2) and n.run() and n.reads(n.p[3]) == "refuse"


def false_committee(n):
    n.open()
    own = [n.pair("sig") for _ in range(4)]
    plan = ("plan", dict(n.plan()[1], keys=[vk for _, vk in own]))
    b = Board(n, n.start["id"], plan[1], plan[1]["keys"])
    sign = lambda: [("batch", b.stage, j, b.batch(j, H(j))[0], n.sign(own[j][0], b.batch(j, H(j))[1])) for j in range(4)]
    first = sign()
    [b.take(0, j, (2, j), *first[j][3:]) for j in range(4)]
    b.close()
    n.loot += [H(j) for j in range(4)]
    return n.prepare(digests=first, keys=sign(), first=[plan]).post() and n.early()


def new_member(n):
    """The rule of membership admits changes up to height 6, and the plan names height 1."""
    p = n.open(fixed=6).p[2]
    n.prepare(1, range(1, L), after=lambda: (p.new_key(), p.new_root(), n.members(1))[2])
    return n.begin(1, n.good) and n.stopped()


def late_heights(n):
    """The blocks of the epoch follow from its votes. Party 0 votes in each view, and the honest nodes try three times to start."""
    n.open().prepare(h=(1, 2, 3, L + 2))
    for _ in range(3):
        live = [p for p in n.good if p.epoch == 1 or p.begin(epoch=1)]
        for view in range(1, 3 * L):
            [p.vote(peer=0, **n.vote(0, "nullify", view, None, ZERO)) for p in n.good]
        live and n.run(live, posts=lambda height: [])
    return len(n.blocks) < L


def far_view(n):
    n.open(cheat=()).prepare(1, (L + 1,))
    return bool(n.post(L + 1)) and n.begin() and n.run() and n.unopened()


def last_view(n):
    """The last block is final in view L, and party 0 sends the finalization bare."""
    if not n.open().prepare(1, (L,)).post(L):
        return False
    n.begin() and n.run(to=L + 1, keep=lambda p, who, call, m: m["view"] < L or (m["kind"], m["view"]) == ("notarize", L))
    n.drain()
    bare = n.cert([n.sent("vote", "finalize", L, j) for j in (0, 1, 2)], None)
    [p.cert(peer=0, **bare) for p in n.good]
    return n.unopened() and opened(n, n.tab, n.msg[5], n.releases(n.tab), n.msg[6]) == M


def past_end(n):
    """Rule A, view L + 1: two honest nodes vote there, and then the finalization of L comes."""
    if not n.open(rule="A").prepare(1, (L + 1,)).post(L + 1, least=n.T):
        return False
    n.begin() and n.run(to=L + 1, keep=lambda p, who, call, m: m["view"] < L or (m["kind"], m["view"]) == ("notarize", L))
    n.drain()
    n.p[2].vote(peer=1, **n.sent("vote", "notarize", L + 1, 1))
    n.drain()
    [p.cert(peer=0, **n.cert([n.sent("vote", "finalize", L, j) for j in (0, 1, 2)])) for p in n.good]
    return n.unopened() and opened(n, n.tab, n.msg[5], n.releases(n.tab), n.msg[6]) == M


def junk_at_the_end(n):
    """Rule A, view L: party 0 sends the last finalization with false fields."""
    n.open(rule="A").prepare(1, (L,)).post(L)
    n.begin() and n.run(to=L + 1, keep=lambda p, who, call, m: m["view"] < L or (m["kind"], m["view"]) == ("notarize", L))
    n.drain()
    for S in ((0, 1, 2), (1, 2, 3)):
        [p.cert(peer=0, **n.cert([n.sent("vote", "finalize", L, j) for j in S], [H("junk")] * 3)) for p in n.good if (p.name == 3) == (3 in S)]
    return all(n.reads(p) == "wait" for p in n.good)


def junk_alone(n):
    """Rule A, view L: node 3 misses the notarization and gets the last finalization from party 0 with false fields. It then starts again on the true certificate as its floor."""
    n.open(rule="A").prepare(1, (L,)).post(L)
    miss_the_end(n)
    p = n.p[3]
    p.cert(peer=0, **n.cert([n.sent("vote", "finalize", L, j) for j in (0, 1, 2)], [H("junk")] * 3))
    c = dict(n.sent("cert", "finalize", L))
    c.pop("channel")
    p.crash()
    return p.begin(epoch=1, floor=c) and ("finalize", L) in p.j["certs"] and n.reads(p) == "wait"


def seen_seed(n):
    known = n.open(seeded=True).prepare().seed(2, 1)[4]
    n.relaunch()
    n.weak_root(n.plan(), known)
    return n.prepare().split()


def miss_the_end(n):
    """Nodes 0, 1 and 2 end epoch 1 in view L, and node 3 sees nothing of this view."""
    n.begin() and n.run(to=L, keep=lambda p, who, call, m: m["view"] < L)
    n.drain()
    n.queue = [x for x in n.wire if x[1] == "vote" and (x[2]["kind"], x[2]["view"]) == ("notarize", L)]
    n.run(n.p[:3])
    n.drain()


def left_behind(comes):
    """Node 3 misses view L. Party 0 then falls silent, and nodes 1 and 2 are in the next epoch. Node 3 gets only the finalization, on another channel, or only the last block as final."""
    def play(n):
        miss_the_end(n.open().prepare())
        p = n.p[3]
        n.prepare(2, short=1).add(skip=[p] if comes == "finalization" else ())
        n.begin(2, n.p[1:3])
        if comes == "finalization":
            p.cert(peer=1, **dict(n.sent("cert", "finalize", L), channel=(n.start["id"], "fetch")))
            p.done and p.block(**n.blocks[-1])
        p.done and p.begin(epoch=2)
        return n.stopped(2)
    return play


def old_view(n):
    """Views 4 to 7 end in nullifications, which opens view 6. Then party 0, the leader of view 4, proposes there."""
    n.open().prepare(1, (6,)).post(6)
    n.begin(1, n.good) and n.run(n.good, 4) and n.run(n.good, 8, lambda p, who, call, m: m["view"] < 4 or m["kind"] == "nullify")
    seen = opened(n, n.tab, n.msg[5], n.releases(n.tab), n.msg[6]) == M
    [p.vote(peer=0, **n.vote(0, "notarize", 4, 77)) for p in n.good]
    n.run(n.good, 9, lambda p, who, call, m: m["view"] == 4)
    return seen and all(("notarize", 4) in p.j["certs"] for p in n.good)


def vote_first(n):
    """Each host fails once as it takes the notarization of view 5, the only opener of view 4. Party 0 then sends what it can form, bare."""
    n.open().prepare(1, (4,)).post(4)
    n.begin()
    for p in n.good:
        p.mem["early fuse"] = ("notarize", 5)
    n.run(to=6, keep=lambda p, who, call, m: (m["kind"], m["view"]) != ("finalize", 4) and (m["view"] <= 4 or (m["kind"], m["view"], call) == ("notarize", 5, "vote")))
    n.drain()
    votes = [m for w, c, m in n.wire if c == "vote" and (m["kind"], m["view"]) == ("finalize", 5)]
    n.begin(1, n.good)
    if len(votes) >= n.T:
        n.drain()
        [p.cert(peer=0, **n.cert(votes[:n.T], None)) for p in n.good]
    return n.run(n.good) and all(n.reads(p) == "wait" for p in n.good)


def to_view(n, view, **k):
    """A message to this view, and all nodes in it."""
    n.prepare(1, (view,), **k).post(view)
    return bool(n.msg) and n.begin() and n.run(to=view, keep=lambda p, who, call, m: m["view"] < view)


def early_engine(n): return to_view(n.open(early=True), 4) and handoff(n)


def handoff(n):
    n.drain()
    n.p[1].vote(peer=0, **n.vote(0, "notarize", 4, 77))
    return n.early()


def salt(how):
    def play(n):
        n.open(seeded=True)
        own, true = n.pair("sig"), H(n.src[1])
        if how in ("no name", "own source", "open seed"):      # the search comes once the plan is final, when epoch 1 of the true source has opened
            name = {"no name": None, "own source": (H(own[1]), 2, 1), "open seed": (true, 1, 1)}[how]
            post = lambda: name and n.seed(*name[1:], own if how == "own source" else None)
            return n.prepare(name=name, planned=lambda: n.weak_root(n.plan(name=name), post()[4] if name else ZERO), seeds=lambda: [post()]).split()
        tries = {"other view": lambda i: n.seed(2, i), "other keys": lambda i: n.seed(2, 1, n.pair("sig")), "no proof": lambda i: ("seed", 2, 1, n.src[1], H(i), H(i, i))}[how]
        return n.prepare(seeds=lambda: [n.weak_seed(tries(i) for i in range(2, 9000))]).split()
    return play


def missed(how):
    """The network hides posted keys from a sender, so that it forms another table."""
    def play(n):
        n.open().prepare()
        s, b = n.join(Sender, b"ann", read=False), n.blocks
        cut = lambda x: dict(x, posts=x["posts"][1:])
        for x in b[:4] + [cut(b[4]) if how == "final" else dict(cut(b[4]), digest=n.digest(b[4]))]:
            s.block(**x)
        return bool(n.post(sender=s)) and n.begin() and n.run() and n.reads(n.p[3]) == "refuse"

    def gap(n):
        """No cheater. The sender misses the block at height 4, or its timer fires before the keys of party 2 come in the last block of the stage."""
        late = how == "deadline"
        n.open(7, cheat=()).prepare(h=(1, 2, 3, 6), late=(2,) if late else (), after=late and (lambda: n.p[2].batch(epoch=1)))
        s, b = n.join(Sender, b"ann", read=False), n.blocks
        for x in b[:5] if late else b[:3] + b[4:6]:
            s.block(**x)
        late and s.deadline()
        return bool(n.post(sender=s)) and n.begin() and n.run() and n.reads(n.p[3]) == "refuse"
    return gap if how in ("parent", "deadline") else play


def order(n):
    """Party 0 has two batches of each kind in one block, and the network shows a sender another order."""
    n.open()
    p, two = n.p[0], H("second root")
    plan = n.plan()
    n.add(n.members(1), plan)
    b = Board(n, n.start["id"], plan[1], [q.vk for q in n.p])
    sign = lambda: ("batch", b.stage, 0, b.batch(0, two)[0], n.sign(p.disk["key"], b.batch(0, two)[1]))
    d = sign()
    n.add(*[q.batch(epoch=1) for q in n.p], d)
    n.add()
    b.take(0, 0, (2, 0), *d[3:])
    b.close()
    n.add(*[q.batch(epoch=1) for q in n.p], sign())
    n.fill(L - 1)
    s = n.join(Sender, b"ann", read=False)
    for x in n.blocks:
        s.block(**x, order=list(range(len(x["posts"])))[::-1])
    return bool(n.post(sender=s)) and n.begin() and n.run() and n.reads(n.p[3]) == "refuse"


def lagging(n):
    n.open(cheat=()).prepare(1, (1, 2), skip=[n.p[3]])
    n.run([p for p in n.p if p.begin(epoch=1)], 4)
    return n.blocked()


def again(how):
    """Material of an earlier epoch or launch moves node 1 past view 3."""
    def play(n):
        n.open().prepare(1, (1,))
        e = 1 if how in ("launch", "same name", "other chain") else 2
        n.begin()
        n.run(to=4)
        old = n.sent("cert", "notarize", 3)
        if e == 2 and not n.run([p for p in n.p if p.name != 1 or how != "journal"]):      # the epoch ends; in the move on the journal node 1 sees no vote of it
            return False
        if how not in ("journal", "launch", "same name"):
            [p.end() for p in n.p]
        e == 1 and n.relaunch(how != "same name")
        n.prepare(e).post(3, e)
        p = n.p[1]
        old.pop("channel")
        p.begin(epoch=e, **(dict(floor=old) if how == "floor" else {}))
        if how in ("certificate", "other chain"):
            p.cert(peer=0, channel=(n.start["id"], e), **old)
        p.timeout()
        return n.early()
    return play


def newer_board(n):
    """Blocks follow from votes. The board of epoch 2 closes at height 13, which is final while epoch 1 votes in view 7, and the message goes to view 7 of epoch 2."""
    n.open().prepare()
    posts = n.ahead(2, (L - 1,))
    if not (n.begin() and n.run(posts=posts, until=lambda: n.p[1].closed(2)) and n.post(L - 1, 2)):
        return False
    n.run(posts=posts)
    return n.early()


def ahead(how):
    def play(n):
        n.open()
        p = n.p[1]
        if how in ("leader", "kind"):
            return to_view(n, 4) and handoff(n)
        if how == "span":      # view 4 of a silent leader ends in a nullification, and the message goes to view 5
            n.prepare(1, (5,)).post(5)
            n.begin(1, n.good)
            n.run(n.good, 5)
        else:
            n.prepare(1, (3,)).post(3)
            n.begin()
            n.run(to=2)
        if how == "view":
            p.cert(peer=0, **dict(n.sent("cert", "notarize", 1), view=3))
        if how == "distinct":
            p.cert(peer=0, **n.cert([n.vote(0, "nullify", 3, None)] * 3))
        if how == "hint":
            p.hint(view=4)
        if how == "serve":
            p.serve(epoch=1, view=3)
        p.timeout()
        return n.early()
    return play


def early_voter(n):
    if not to_view(n.open(7, cheat=(0, 1)), 7):
        return False
    n.drain()
    for j in (0, 1):
        n.p[2].vote(peer=j, **n.vote(j, "notarize", 7 + j, 70 + j))
    return n.early()


def lost_root(n):
    p = n.open(cheat=()).prepare(1, (1, 2)).p[1]
    p.crash()
    del p.disk["root", p.vk]
    n.begin() and n.run(to=4)
    return n.blocked()


def copied_key(n):
    n.open(7, cheat=(0, 1))
    n.p[0].vk, n.p[1].vk = n.p[2].vk, n.p[3].vk
    n.prepare()
    return n.begin(1, n.good) and n.stopped()


def junk(how):
    """Node 3 takes the notarization of view 4 on the votes of 0, 1 and 3, or a certificate of 0, 1 and 2 from party 0."""
    def play(n):
        if not to_view(n.open(), 3) or not n.run(to=4, keep=lambda p, who, call, m: m["kind"] != "finalize" and m["view"] < 4):
            return False
        n.drain()
        p, lead = n.p[3], n.vote(0, "notarize", 4, 77)
        for j in (1, 2):
            n.p[j].vote(peer=0, **lead)
        n.drain()
        votes = [lead] + [n.sent("vote", "notarize", 4, j) for j in (1, 2)]
        if how == "vote":
            p.vote(peer=0, **dict(lead, field=H("junk")))
            p.vote(peer=1, **votes[1])
        else:
            p.cert(peer=0, **n.cert(votes, [ZERO] * 3 if how != "bare" else None))
        return ("notarize", 4) in p.j["certs"] and n.reads(p) == "wait"
    return play


def relayed(how):
    """In view 4 of the silent party 0 all time out, and party 0 first brings each node the vote of another with a false signature, or their certificate with false fields. The finalize votes of view 3 are lost."""
    def play(n):
        n.open().prepare(1, (3,))
        n.begin(1, n.good) and n.run(n.good, 4, lambda p, who, call, m: m["kind"] != "finalize")
        [p.timeout() for p in n.good]
        votes = {m["place"]: m for _, c, m in n.drain() if c == "vote" and m["kind"] == "nullify"}
        for p, j in zip(n.good, (2, 1, 1)):
            if how == "vote":
                p.vote(peer=0, **dict(votes[j], sig=H("junk")))
            else:
                p.cert(peer=0, **n.cert([votes[i] for i in (1, 2, 3)], [H("junk"), H("junk"), ZERO]))
        n.run(n.good)
        return n.blocked()
    return play


def calm_blocks(epochs, views):
    def play(n):
        n.open(cheat=())
        for e in range(1, epochs + 1):
            n.prepare(e, views).begin(e) and n.run()
        return n.blocked()
    return play


def second_launch(n):
    n.open(cheat=()).prepare().begin() and n.run()
    n.relaunch(True)
    n.prepare().begin() and n.run()
    return n.blocked()


def delayed(n):
    n.open(cheat=()).prepare().begin() and n.run()
    n.prepare(2).begin(2)
    n.p[1].vote(peer=2, **n.sent("vote", "notarize", 3, 2))
    return n.blocked()


def torn(n):
    """The only opener of view 3 is the nullification of view 4, and each host fails once as it writes it."""
    n.open().prepare().post()
    n.begin(1, n.good)
    for p in n.good:
        p.mem["fuse"] = ("nullify", 4)
    n.run(n.good, 5, lambda p, who, call, m: (m["kind"], m["view"]) != ("finalize", 3))
    return n.begin(1, n.good) and n.run(n.good) and all(n.reads(p) == "wait" for p in n.good)


def floor_only(n):
    n.open(cheat=()).prepare().post()
    n.begin(1, n.p[:3]) and n.run(n.p[:3], 5)
    c = dict(n.sent("cert", "notarize", 4))
    c.pop("channel")
    return n.p[3].begin(epoch=1, floor=c) and n.p[3].view == 5 and n.reads(n.p[3]) == "wait"


def forgotten(n):
    n.open(cheat=()).prepare().post()
    ended = n.begin() and n.run()
    [p.end() for p in n.p]
    return ended and all(n.reads(p) == "wait" for p in n.p)


def accused(how):
    def play(n):
        n.open().prepare().begin() and n.run()
        shown = n.sent("vote", "finalize", 3, 1)
        return n.join(Judge, "judge").accuse(epoch=1, view=3, place=1, **(dict(field=shown["field"], salt=H("salt")) if how == "salt" else dict(field=H("junk"))))
    return play


def stale(n):
    n.open(cheat=()).prepare().begin() and n.run(to=6)
    return bool(n.post()) and opened(n, n.tab, n.msg[5], n.releases(n.tab), n.msg[6]) == M


def low(n):
    n.open(rule="A").prepare(1, (4,), late=(3,)).post(4, least=n.T)
    n.begin(1, n.good) and n.run(n.good, 4)
    n.p[1].timeout()
    return n.early()


def guess(how):
    def play(n):
        s = n.open().prepare().join(Sender, b"ann", hashed=True)
        s.source = "zero" if how == "zero" else "sound"
        s.lasting()
        if how == "torn":
            s.disk["lasting"] = (s.disk["lasting"][0][:1] + bytes(31), s.disk["lasting"][1])
        s.source = "known"
        if not n.post(sender=s):
            return False
        fresh = n.loot[-1]
        return [m for m in (M2, M) for x in [fresh] + [flow(64, "hedge", b"ann", bytes([i]) + bytes(31), fresh) for i in range(256)] if seal(n, n.tab, n.msg[5], m, x) == n.msg[6]] == [M]
    return play


def read_sender(n):
    """The machine of the honest sender is read after it has sealed. Each value in its memory and on its disk is tried as the message key."""
    s = n.open().prepare().join(Sender, b"ann", hashed=True)
    s.lasting()
    n.post(sender=s)
    held = [x[0] if isinstance(x, tuple) else x for x in [*s.mem.values(), *s.disk.values()]]
    return n.shut(3) and any(unmask(n.tab, n.msg[5], x, n.msg[6]) == M for x in held)


def verdicts(n, *posts, view=3, deciding=False, only=None):
    """The posts stand in the block of view 1."""
    app = n.join(App, "app")
    n.begin() and n.run(posts=lambda height: posts if height == L else [])
    given = n.p[3].serve(epoch=1, view=view)
    return app.verdicts(epoch=1, view=view, given={j: x for j, x in given.items() if not only or j in only}, deciding=deciding)


def lost(n, out):
    """The view has opened, and the application holds no message of the honest sender for it."""
    return n.reads(n.p[3]) == M and not any(x[0] == b"ann" for x in out)


def copy(how):
    def play(n):
        n.open().prepare().post()
        name, purpose = (b"an", b"nbid") if how == "width" else (b"eve", b"bid")
        eve = n.join(Sender, name)
        label = n.msg[5]
        sign = lambda x: ("message", name, purpose, 1, 3, x, n.msg[6], n.sign(eve.disk["key"], signed(eve, 1, 3, x, n.msg[6])))
        out = verdicts(n, sign(label), sign(label_of(eve, name, purpose)), n.msg)
        return lost(n, out) if how == "first" else (name, purpose, M, False) in out
    return play


def twin(how):
    def play(n):
        m = n.open().prepare(1, (3, 5)).post()
        slots = m[6][0]
        other = m[:4] + (5,) + m[5:] if how == "view" else m[:3] + (2,) + m[4:] if how == "epoch" else m[:6] + (((slots[0][:2] + (H("x"),),) + slots[1:], *m[6][1:]), m[7])
        out = verdicts(n, other, m)
        return lost(n, out) if how != "bytes" else any(x[0] == b"ann" and x[2] == "refuse" for x in out)
    return play


def late_bid(n, low=False, later=False):
    """Blocks follow from votes. The bid repeats what party 0 has read, and stands in its block of view 4, or in the first block of the next epoch. With low, this block names view 1."""
    n.open().prepare().post()
    app, eve = n.join(App, "app"), n.join(Sender, b"eve")
    label = label_of(eve, b"eve", b"bid")

    def bid():
        seen = opened(n, n.tab, n.msg[5], n.releases(n.tab), n.msg[6])
        data = seal(n, n.tab, label, seen if isinstance(seen, bytes) else M2, bytes(63) + b"1")
        return ("message", b"eve", b"bid", 1, 3, label, data, n.sign(eve.disk["key"], signed(eve, 1, 3, label, data)))
    posts = lambda height: [bid()] if height == (2 * L if later else L + 3) else [n.members(2)] if height == L + 1 else []
    n.begin() and n.run(posts=posts, claim=low and (1, 1))
    later and n.begin(2) and n.run(posts=posts)
    return (b"eve", b"bid", M, False) in app.verdicts(epoch=1, view=3, given=n.p[3].serve(epoch=1, view=3))


def oracle(n):
    n.open().prepare().post()
    n.begin()
    return n.shut(3) and n.p[1].read(epoch=1, view=3, label=n.msg[5], data=n.msg[6], given={0: release(n.p[0].root(), n.tab["cx"], 0)}) == M


def named(n):
    n.open().weak_root(n.plan(), ZERO)
    return any(x[0] == b"ann" and x[3] for x in verdicts(n, n.prepare().post(), deciding=True, only=(0, 1, 3)))
