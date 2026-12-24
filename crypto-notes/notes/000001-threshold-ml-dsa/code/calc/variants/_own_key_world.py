"""The chain before an epoch, the network, the source of seeds and the adversary's tools, for own_key_inputs.py."""
from _own_key_parties import *

M, M2 = H("bid", 1), H("bid", 2)
def fields_in(sent): return [x for _, call, m in sent for x in ([m["field"]] if call == "vote" else m.get("fields") or ())]


class World(Net):
    def open(n, N=4, rule="B", seeded=False, hashed=False, early=False, cheat=(0,), roots=True, fixed=1):
        n.N, n.f, n.form, n.C, n.launches = N, (N - 1) // 3, rule, set(cheat), 0
        n.T, n.loot, n.queue, n.voters, n.senders, n.ruled, n.final, n.wire = N - n.f, [], [], {}, {}, set(), set(), []
        n.src, n.bodies, n.msg = n.pair("sig"), {}, None
        n.start = dict(id=H("chain", 0), dom=H("turn", 0), begun=[0], fixed=fixed, sources=[H(n.src[1])] if seeded else None, early=early)
        n.p = [Node(n, j, n.start, hashed) for j in range(N)]
        n.good, n.operator, n.blocks = [p for p in n.p if p.name not in n.C], Party(n, "operator"), []
        n.readers = list(n.p)
        for p in n.p:
            p.new_key()
            if roots:
                hashed and p.lasting()
                p.new_root()
        return n

    def keeps(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def body(n, dom, epoch, place, kind, view, payload):
        return ("vote", dom if n.keeps("domain signed") else None, epoch if n.keeps("epoch signed") else None, place, kind, view if n.keeps("view signed") else None, payload)

    def relaunch(n, new=False):
        n.launches += 1
        n.start = dict(n.start, id=H("chain", n.launches) if new or n.operator.keeps("new identifier") else n.start["id"],
                       dom=H("turn", n.launches) if n.operator.keeps("new domain") else n.start["dom"], begun=list(range(len(n.blocks) + 1)))
        n.blocks, n.voters = [], {}
        for r in n.readers:
            r.launch(n.start)
        if n.operator.keeps("first keys new"):
            [p.first_key() for p in n.p]

    def join(n, kind, name, read=True, **k):
        r = kind(n, name, n.start, **k)
        for b in n.blocks if read else ():
            r.block(**b)
        if read:
            n.readers.append(r)
        return r

    def passed(n, height, view, posts):
        """The posts, if enough honest nodes pass the block, and else none."""
        posts = [x for x in posts if x]
        return posts if sum(bool(p.test_block(height=height, view=view, posts=posts)) for p in n.good) + max(n.f, len(n.C)) >= n.T else []

    def add(n, *posts, view=(0, 0), skip=(), tested=False):
        """The next final block."""
        height = len(n.blocks) + 1
        posts = list(posts) if tested else n.passed(height, view, posts)
        b = dict(height=height, parent=n.digest(n.blocks[-1]) if n.blocks else ZERO, view=view, posts=posts)
        n.blocks.append(b)
        n.final.add((n.start["id"], n.digest(b)))
        for r in n.readers:
            if r not in skip:
                r.block(**b)
        return b

    def digest(n, b): return H(b["height"], b["parent"], b["view"], b["posts"])
    def fill(n, to, skip=()): return [n.add(skip=skip) for _ in range(to - len(n.blocks))]

    def rule_on(n, post):
        n.ruled.add(H(post))
        return post

    def members(n, epoch): return n.rule_on(("committee", epoch, [p.vk for p in n.p]))

    def plan(n, epoch=1, views=(3,), ruled=True, **k):
        b = L * (epoch - 1)
        p = dict(dict(epoch=epoch, rule=n.form, views=list(views), h=(b + 1, b + 2, b + 3, b + 5), name=(H(n.src[1]), b + 2, 1) if n.start["sources"] else None), **k)
        return n.rule_on(("plan", p)) if ruled else ("plan", p)

    def seed(n, e, v, src=None):
        """A post of the source, which opens an epoch e once the height e is final."""
        sk, vk = src or n.src
        if src or len(n.blocks) >= e:
            return ("seed", e, v, vk, H("source", sk, e, v), n.sign(sk, "seed", e, v, H("source", sk, e, v)))

    def prepare(n, epoch=1, views=(3,), late=(), first=(), digests=(), seeds=None, keys=(), skip=(), planned=None, after=None, short=0, **k):
        """The blocks of a plan. late: parties whose keys are held back. short: blocks that are still to come before the epoch. planned: a move once the plan is final. Other arguments put posts of the adversary first."""
        plan = n.plan(epoch, views, **k)
        n.fill(L * (epoch - 1))
        n.add(n.members(epoch), *first, plan)
        planned and planned()
        n.add(*digests, *[p.batch(epoch=epoch) for p in n.p])
        name = plan[1]["name"]
        n.add(*(seeds() if seeds else ()), name and n.seed(*name[1:]))
        ks = [p.batch(epoch=epoch) for p in n.p if p.name not in late]
        n.add(*keys, *ks[:2], skip=skip)
        n.add(*ks[2:], skip=skip)
        after and n.add(after())
        n.fill(L * epoch - 1 - short, skip=skip)
        return n

    def ahead(n, epoch, views=(3,)):
        """The posts for a plan whose blocks follow from votes. A batch or seed that waits for a final block fits two heights above it."""
        b, seeded = L * (epoch - 1), bool(n.start["sources"])
        h = (b + 1, b + 3, b + 5, b + 7) if seeded else (b + 1, b + 3, b + 3, b + 5)
        plan = n.plan(epoch, views, h=h, name=(H(n.src[1]), h[1], 1) if seeded else None)
        return lambda height: [n.members(epoch), plan] if height == h[0] else [seeded and n.seed(h[1], 1), *[p.batch(epoch=epoch) for p in n.p]]

    def begin(n, epoch=1, who=None): return all([p.begin(epoch=epoch) for p in who or n.p])

    def drain(n):
        """Takes what was sent, shows it to the adversary and delivers nothing."""
        out, n.queue = n.queue, []
        n.loot.extend(fields_in(out))
        n.wire += out
        return out

    def propose(n, who, call, m, posts, claim):
        """The posts of a block are fixed, and tested, when its leader proposes it. The payload is the number of the height in the epoch."""
        at = (m["channel"], m["view"])
        if call == "vote" and m["kind"] == "notarize" and who == m["view"] % n.N and at not in n.bodies:
            e = m["channel"][1]
            height = L * e + m["payload"] - 1
            view = claim and who in n.C and claim or (e, m["view"])
            n.bodies[at] = (view, n.passed(height, view, posts(height)) if height > len(n.blocks) else [])

    def settle(n, live):
        """Blocks are final up to the highest finalization that an honest node holds."""
        certs = [(p.epoch, k, v, c["payload"]) for p in live if p in n.good for (k, v), c in p.j["certs"].items()]
        for e, k, v, top in certs:
            while k == "finalize" and L * e - 1 <= len(n.blocks) < L * e + top - 1:
                at = len(n.blocks) + 2 - L * e
                w = [y for x, kind, y, pay in certs if x == e and kind != "nullify" and y <= v and pay == at]
                view, posts = n.bodies[(n.start["id"], e), min(w) if at == L else max(w)]      # a repeat of the last block keeps the first
                n.add(*posts, view=view, tested=True)

    def run(n, live=None, to=99, keep=lambda p, who, call, m: True, posts=None, claim=None, until=None):
        """Delivers all among live nodes, with timeouts when nothing moves. True once all are done or in view to, or once until holds.
        With posts, a function of the height, blocks follow from the votes. claim is the view that a cheating leader writes into its blocks."""
        live = live or n.p
        for _ in range(60):
            while n.queue:
                for who, call, m in n.drain():
                    posts and n.propose(who, call, m, posts, claim)
                    for p in live:
                        if p.name != who and p.view < to and keep(p, who, call, m):
                            getattr(p, call)(peer=who, **m)
                posts and n.settle(live)
                if until and until():
                    return True
            if all(p.done or p.view >= to for p in live):
                return True
            for p in live:
                if p.view < to:
                    p.timeout()
        return False

    def vote(n, j, kind, view, payload, field=None, epoch=1):
        """A vote of a cheater."""
        p = n.p[j]
        b = p.board(epoch)
        return dict(channel=(n.start["id"], epoch), place=j, kind=kind, view=view, payload=payload, sig=n.sign(p.disk["key"], n.body(n.start["dom"], epoch, j, kind, view, payload)),
                    field=b.field(b.ridden(kind, view), j, p.root()) if field is None else field)

    def sent(n, call, kind, view, who=None): return next(m for w, c, m in n.wire if (c, m["kind"], m["view"]) == (call, kind, view) and who in (None, w))

    def cert(n, votes, fields=True):
        """The adversary forms a certificate, with the true fields, other fields or none."""
        c = {k: votes[0][k] for k in ("channel", "kind", "view", "payload")}
        c.update(places=[v["place"] for v in votes], sigs=[v["sig"] for v in votes])
        return dict(c, fields=[v["field"] for v in votes] if fields is True else fields) if fields else c

    def blocked(n): return any(q.name in p.mem.get("blocked", ()) for p in n.good for q in n.good)

    def stopped(n, epoch=1):
        """The honest nodes run alone. None ends this epoch, and a second run brings no new certificate."""
        certs = lambda: [(p.epoch, sorted(p.j["certs"])) for p in n.good]
        n.run(n.good)
        before = certs()
        n.run(n.good)
        return certs() == before and not any(p.done and p.epoch == epoch for p in n.good)

    def post(n, view=3, epoch=1, sender=None, **k):
        s = sender or n.join(Sender, b"ann", **k)
        n.msg, n.tab = s.seal(epoch=epoch, view=view, purpose=b"bid", message=M), s.table(epoch, view)
        return n.msg

    def steal(n, p): n.loot.extend(x[0] if isinstance(x, tuple) else x for x in p.disk.values() if isinstance(x, (tuple, bytes)))

    def releases(n, tab, more=()):
        """All releases that the adversary can form from what it has seen, read or guessed. It sees a message as soon as it is sent."""
        loot = list(dict.fromkeys(x for x in n.loot + fields_in(n.queue) + [ZERO] + list(more) if len(x) == 32))
        loot += [H("lasting", x) for x in loot[:40]]
        roots = loot + [H("root", x) for x in loot] + [n.p[j].root() for j in n.C]
        roots += [H("root", a, k, b) for a in loot for b in n.loot[:8] for k in [None] + [p.vk for p in n.p]] if n.p[0].hashed else []
        return {j: r for j in tab["slot"] for r in loot + [release(x, tab["cx"], j) for x in roots] if meets(tab, j, r)}

    def shut(n, view, epoch=1): return len(n.voters.get((n.start["id"], epoch, view), set()) - n.C) < n.N - 2 * n.f

    def early(n, more=()):
        """The adversary reads the message while fewer than N - 2f honest parties have voted on its view."""
        return bool(n.msg) and n.shut(n.msg[4], n.msg[3]) and opened(n, n.tab, n.msg[5], n.releases(n.tab, more), n.msg[6]) == M

    def reads(n, p, deciding=False):
        """The verdict of an honest reader on what node p serves."""
        e, v = n.msg[3:5]
        return opened(n, p.table(e, v), n.msg[5], p.serve(epoch=e, view=v), n.msg[6], deciding)

    def unopened(n):
        """The network delivers all that honest nodes have sent. Still each honest node waits, on its own release, the fields that it has taken and all that its peers serve."""
        e, v = n.msg[3:5]
        n.drain()
        for who, call, m in list(n.wire):
            [getattr(p, call)(peer=who, **m) for p in n.good if who not in n.C and who != p.name]
        served = {j: x for p in n.good for j, x in p.serve(epoch=e, view=v).items()}
        taken = lambda p: {at[3]: x for at, (x, _) in p.kept.items() if at[1:3] == (e, v)}
        return all(p.read(epoch=e, view=v, label=n.msg[5], data=n.msg[6], given={**served, **taken(p)}) == "wait" for p in n.good)

    def split(n):
        """Nodes 2 and 3 take two finalizations of view 3, on the votes of 1, 2, 3 and of 0, 1, 3. As deciding readers they give two verdicts on an honest message."""
        if not n.post():
            return False
        n.begin() and n.run(to=4, keep=lambda p, who, call, m: m["view"] < 3 or (m["kind"], m["view"]) == ("notarize", 3))
        n.drain()
        for p, S in ((n.p[2], (1, 3)), (n.p[3], (0, 1))):
            [p.vote(peer=j, **n.sent("vote", "finalize", 3, j)) for j in S]
        return {n.reads(p, True) for p in n.p[2:]} == {M, "refuse"}

    def weak_root(n, plan, salt, tries=8000):
        """Party 0 searches a root whose key for the first view is weak under this salt."""
        ep = name_of(n.start["id"], plan[1], [p.vk for p in n.p])
        cx, salt = context(ep, plan[1]["views"][0]), salt if salt == ZERO else H("salt", ep, salt)
        root = next((r for r in (H("try", i) for i in range(tries)) if weak(secret(cx, salt, 0, release(r, cx, 0)))), n.p[0].root())
        n.p[0].mem["root"] = root
        n.p[0].store(("root", n.p[0].vk), root)

    def weak_seed(n, seeds):
        """The first of these posts under which the key of party 0 is weak."""
        b = n.p[0].board(1)
        cx = context(b.ep, b.plan["views"][0])
        rel = release(n.p[0].root(), cx, 0)
        return next((x for x in seeds if weak(secret(cx, H("salt", b.ep, x[4]), 0, rel))), None)
