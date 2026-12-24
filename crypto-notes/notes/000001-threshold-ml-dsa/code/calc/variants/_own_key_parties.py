"""Readers, nodes, senders, applications and judges of the own-key timelock, for own_key_inputs.py. They read messages, their own stores and the ideal parts of the net only."""
from _inputs_kit import Net, Party, Refused, step, wire
from _own_key_core import *

L = 8      # heights in an epoch


class Reader(Party):
    """Table A from the plan on."""

    def __init__(s, net, name, start):
        super().__init__(net, name)
        s.launch(start)

    def launch(s, start): s.start, s.last, s.posts, s.plans, s.forced, s.memo = start, (0, ZERO), [], {}, False, {}

    def ok(s, **tests):
        try:
            s.need(**tests)
            return True
        except Refused as e:
            s.net.refused.append((s.name, "post", e.args[0]))

    @step("height", "parent", "view", "posts", "digest?", "order?")
    def block(s, height, parent, view, posts, digest=None, order=None):
        d = H(height, parent, view, posts) if s.keeps("body hashed") or not digest else digest
        s.need(final=(s.start["id"], d) in s.net.final, parent=parent == s.last[1], no_height_skipped=height - 1 == s.last[0])
        s.last = (height, d)
        for i, post in enumerate(posts):
            s.posts.append(((height, i if s.keeps("place of a post") or not order else order[i]), view, post))
            if post[0] == "plan":
                s.take_plan(height, post)
        return True

    def take_plan(s, height, post):
        p, src = post[1], s.start["sources"]
        h, name, old = p["h"], p["name"], s.plans.get(p["epoch"])
        bare = ("plan", {k: v for k, v in p.items() if k != "keys"})      # a copy of the committee in the post lies outside the rule for plans
        if h[0] < h[1] <= h[2] < h[3] and s.ok(
                plan_ruled=H(bare) in s.net.ruled, plan_final=height <= h[0], first_plan=not old or h[0] < old["h"][0], heights_ahead=h[3] < L * p["epoch"],
                committee_fixed=h[0] >= L * (p["epoch"] - 1) + s.start["fixed"],
                views_reached=max(p["views"]) <= L - (p["rule"] == "B"), rule_allowed=p["rule"] == "A" or not s.start["early"],
                name_needed=bool(name) == bool(src), source_listed=not name or not src or name[0] in src, seed_later=not name or name[1] >= h[1],
                source_anew=not name or name[1] not in s.start["begun"]):
            s.plans[p["epoch"]] = p

    def committee(s, epoch, top):
        return [p[2] for at, _, p in s.posts if p[0] == "committee" and p[1] == epoch and at[0] <= top and H(p) in s.net.ruled][-1]

    @step()
    def deadline(s):
        s.need(close_late=False)
        s.forced = True

    def seed(s, plan):
        for at, _, p in s.posts:
            if p[0] == "seed" and plan["h"][1] < at[0] <= plan["h"][2]:
                e, v = plan["name"][1:] if s.keeps("seed named") else p[1:3]
                if s.ok(source_keys=H(p[3]) == plan["name"][0], seed_proof=lambda: s.net.valid(p[3], p[5], "seed", e, v, p[4])):
                    return p[4]

    def board(s, epoch):
        """The board so far. None stands for no plan."""
        at, plan = (epoch, s.last, s.forced), s.plans.get(epoch)
        if at not in s.memo and plan:
            keys = s.committee(epoch, plan["h"][0]) if s.keeps("committee formed") or "keys" not in plan else plan["keys"]
            b = s.memo[at] = Board(s.net, s.start["id"], plan, keys)
            for kind in (0, 1):
                for place, _, p in s.posts:
                    if p[0] == "batch":
                        b.take(p[1], p[2], place, p[3], p[4])
                if s.last[0] < plan["h"][2 + kind] and not s.forced:
                    break
                b.close(s.seed(plan) if plan["name"] and kind == 0 else None)
        return s.memo.get(at)

    def closed(s, epoch):
        b = s.board(epoch)
        return b.stage == 2 if b else s.last[0] >= L * epoch - 1

    def table(s, epoch, view):
        b = s.board(epoch)
        return b.tables.get(view) if b and b.stage == 2 else None


class Host(Reader):
    """A party with a source of bytes and a disk."""

    def __init__(s, net, name, start, hashed=False):
        super().__init__(net, name, start)
        s.disk, s.mem, s.hashed, s.source, s.same = {}, {}, hashed, "sound", net.rng.bytes(64)

    def draw(s, size):
        x = bytes(size) if s.source == "zero" else s.same[:size] if s.source == "repeats" else s.net.rng.bytes(size)
        if s.source == "known":
            s.net.loot.append(x)
        return x

    def store(s, name, x): s.disk[name] = (x, H("check", x))

    def load(s, name, rule):
        x, c = s.disk[name]
        s.need(**{rule: H("check", x) == c})
        return x

    @step("word?")
    def lasting(s, word=True):
        s.need(sound_draw=word)
        s.store("lasting", s.draw(32) if s.keeps("lasting apart") else H("lasting", s.disk["key"]))


class Node(Host):
    epoch, done = None, False

    def over(s): return s.epoch is not None and s.last[0] >= L * (s.epoch + 1) - 1 and s.keeps("last block ends")

    def block(s, **b):
        out = super().block(**b)
        s.done = s.done or s.over()
        return out

    @step()
    def new_key(s):
        s.disk["key"], s.vk = s.net.pair("sig")
        return s.vk

    @step()
    def new_root(s):
        fresh = root = s.draw(32)
        if s.hashed:
            last = s.load("lasting", "lasting_check")
            s.need(fresh_not_zero=any(fresh), lasting_not_zero=any(last))
            root = H("root", last, s.vk if s.keeps("key in the root") else None, fresh)
        root = root if s.keeps("root apart") else H("root", s.disk["key"])
        if s.keeps("root of the key") or "root" not in s.mem:
            s.mem["root"] = root
        if s.keeps("stored first"):
            s.store(("root", s.vk), root)
        if not s.keeps("fresh bytes erased"):
            s.disk["log"] = fresh

    def root(s):
        if "root" not in s.mem:
            if ("root", s.vk) not in s.disk:
                raise Refused("no root")
            s.mem["root"] = s.load(("root", s.vk), "root_check")
        return s.mem["root"]

    def root_or_none(s):
        try:
            return s.root()
        except Refused as e:
            s.net.refused.append((s.name, "load", e.args[0]))

    def crash(s): s.mem = {}

    @step()
    def leave(s):
        s.crash()
        del s.disk["key"]
        if s.keeps("root erased"):
            s.disk.pop(("root", s.vk), None)

    @step()
    def first_key(s):
        """At a launch the vote key ends with its root, and a new key with a new root takes its place. The process goes on."""
        rest = {k: v for k, v in s.mem.items() if k != "root"}
        s.leave()
        s.mem.update(rest)
        s.new_key()
        s.new_root()

    @step("epoch")
    def batch(s, epoch):
        b = s.board(epoch)
        out = b and b.stage < 2 and s.last[0] >= b.plan["h"][0] and b.batch(s.name, s.root())
        return out and ("batch", b.stage, s.name, out[0], s.net.sign(s.disk["key"], out[1]))

    @step("height", "view", "posts")
    def test_block(s, height, view, posts):
        if any(p[0] == "committee" and height > L * (p[1] - 1) + s.start["fixed"] for p in posts):
            raise Refused("base")
        s.need(view_in_the_block=view == s.mem.get("now", (0, 0)) or not any(p[0] == "message" for p in posts))
        return True

    # Table B

    @step("epoch", "floor?")
    def begin(s, epoch, floor=None):
        s.need(board_first=s.closed(epoch))
        if not s.keeps("stored first") and "root" in s.mem:      # the root comes to the disk only now
            s.store(("root", s.vk), s.mem["root"])
        s.epoch, s.keys, s.b = epoch, s.committee(epoch, 10 ** 9), s.board(epoch) if s.closed(epoch) else None
        s.N, s.T, s.filed, s.seen, s.extra, s.done = len(s.keys), len(s.keys) - (len(s.keys) - 1) // 3, {}, set(), {1}, s.over()
        s.blocked, s.kept = s.mem.setdefault("blocked", set()), s.mem.setdefault("kept", {})
        s.j = s.disk.setdefault(("journal", s.start["id"] if s.keeps("journal of the chain") else None, epoch if s.keeps("journal of the epoch") else None), dict(certs={}, votes={}, openers={}))
        if floor and s.ok(floor_tested=lambda: s.sound(**floor) and len(set(floor["places"])) == s.T and s.fields_pass(**floor)):
            s.keeps("floor kept") and s.keep(floor)
            s.j["certs"][floor["kind"], floor["view"]] = floor
        s.done = s.done or any(k == "finalize" and c["payload"] == L for (k, _), c in s.j["certs"].items())
        s.view = 1 + max((v for _, v in s.j["certs"]), default=0)
        s.enter()
        return True

    def send(s, call, **msg): s.net.queue.append((s.name, call, wire(dict(msg, channel=(s.start["id"], s.epoch)))))
    def entered(s, v): return v in s.extra or any(w in (v - 1, v) for _, w in s.j["certs"])
    def voted(s, kind, v): return (kind, v) in s.j["votes"]
    def body(s, place, kind, view, payload): return s.net.body(s.start["dom"], s.epoch, place, kind, view, payload)

    def cast(s, kind, view, payload):
        if not s.voted(kind, view):
            b = s.b if s.keeps("epoch of the vote") else s.board(max(e for e in s.plans if s.closed(e)))
            field = b.field(b.ridden(kind if s.keeps("kind of the vote") else "finalize", view), s.name, s.root_or_none()) if b else ZERO
            if not s.ok(own_check=field is not None):
                return
            s.j["votes"][kind, view] = dict(place=s.name, kind=kind, view=view, payload=payload, sig=s.net.sign(s.disk["key"], s.body(s.name, kind, view, payload)), field=field or ZERO)
            s.net.voters.setdefault((s.start["id"], s.epoch, view), set()).add(s.name)
        v = s.j["votes"][kind, view]
        s.send("vote", **v)
        s.file(**v)
        if kind == "notarize" and (view + 1) % s.N == s.name and (s.start["early"] or not s.keeps("leader waits")):
            s.cast("notarize", view + 1, min(payload + 1, L))

    def enter(s):
        v = s.view
        s.mem["now"] = (s.epoch, v)
        if s.done or s.voted("notarize", v) or s.voted("nullify", v):
            return
        if v % s.N == s.name:
            s.cast("notarize", v, min(L, 1 + max((c["payload"] for (k, _), c in s.j["certs"].items() if k != "nullify"), default=0)))
        for (k, w, p), votes in list(s.filed.items()):
            if (k, w) == ("notarize", v) and v % s.N in votes and not s.voted(k, w):
                s.cast(k, w, p)

    def field_passes(s, place, kind, view, field):
        tab = s.b and s.b.ridden(kind, view)
        if not tab or place not in tab["slot"]:
            return field == ZERO
        at = (s.start["id"] if s.keeps("kept by identifier") else None, s.epoch if s.keeps("kept by epoch") else None, carried(s.b.plan["rule"], kind, view) if s.keeps("kept by carried view") else view, place)
        if at in s.kept:
            return s.kept[at] == (field, True)
        if meets(tab, place, field) or not s.keeps("meets first"):
            s.kept[at] = (field, passes(tab, place, field))
        return passes(tab, place, field)

    def gate(s, peer, channel):
        s.need(own_channel=channel == (s.start["id"], s.epoch))
        if peer in s.blocked or s.done:
            raise Refused("blocked or done")

    def block_on(s, who, **test):
        try:
            s.need(**test)
        except Refused:
            s.blocked.update(who)
            raise

    @step("peer", "channel", "place", "kind", "view", "payload", "sig", "field")
    def vote(s, peer, channel, **v):
        s.gate(peer, channel)
        if not 0 <= v["place"] < s.N:
            raise Refused("base")
        if not s.keeps("place from the vote"):
            v["place"] = s.keys.index(s.keys[v["place"]])
        place, kind, view = v["place"], v["kind"], v["view"]
        s.block_on([peer], sender_is_signer=peer == place)
        if (place, kind, view) in s.seen:
            raise Refused("base")
        if not s.net.valid(s.keys[place], v["sig"], s.body(place, kind, view, v["payload"])):
            s.blocked.add(place)
            raise Refused("base")
        s.block_on([peer], field_of_a_vote=lambda: s.field_passes(place, kind, view, v["field"]))
        if not s.keeps("own votes only"):
            s.send("vote", **v)
        s.file(**v)
        if kind == "notarize" and place == view % s.N and not s.voted(kind, view) and not (s.keeps("no vote after nullify") and s.voted("nullify", view)):
            if s.entered(view) or not s.keeps("voter waits") and s.voted(kind, view - 1):
                s.cast(kind, view, v["payload"])

    def file(s, place, kind, view, payload, sig, field):
        s.seen.add((place, kind, view))
        votes = s.filed.setdefault((kind, view, payload), {})
        votes[place] = (sig, field)
        if len(votes) >= s.T:
            S = sorted(votes)[:s.T]
            s.accept(dict(kind=kind, view=view, payload=payload, places=S, sigs=[votes[j][0] for j in S], fields=[votes[j][1] for j in S]))

    def sound(s, kind, view, payload, places, sigs, fields=None):
        return len(places) == len(sigs) == s.T and all(0 <= j < s.N and s.net.valid(s.keys[j], g, s.body(j, kind, view, payload)) for j, g in zip(places, sigs))

    def fields_pass(s, kind, view, payload, places, sigs, fields=None):
        if fields is None:
            return kind == "finalize"
        return len(fields) == s.T and all([s.field_passes(j, kind, view, x) for j, x in zip(places, fields)])

    @step("peer", "channel", "kind", "view", "payload", "places", "sigs", "fields?")
    def cert(s, peer, channel, **c):
        s.gate(peer, (s.start["id"], s.epoch) if (c["kind"], c["payload"]) == ("finalize", L) and s.keeps("any channel at the end") and s.sound(**c) else channel)
        if not s.sound(**c):
            s.blocked.add(peer)
            raise Refused("base")
        s.block_on([peer], distinct=len(set(c["places"])) == s.T)
        if not s.keeps("forward after the check") and (c["kind"], c["view"]) not in s.j["certs"]:
            s.send("cert", **c)
        if (c["kind"], c["payload"]) != ("finalize", L) or s.keeps("fields at the end"):
            s.block_on([peer] if s.keeps("the peer is blocked") else set(c["places"]) - {s.name}, fields_of_a_certificate=lambda: s.fields_pass(**c))
        s.accept(c)

    def keep(s, c):
        if s.b and s.b.ridden(c["kind"], c["view"]) and c.get("fields"):
            kept = s.disk.setdefault("openers", {}) if s.keeps("openers kept") else s.j["openers"]
            kept = kept.setdefault((s.start["id"], s.epoch, carried(s.b.plan["rule"], c["kind"], c["view"])), {})
            kept.update({j: x for j, x in zip(c["places"], c["fields"]) if j not in kept or not s.keeps("never replaced")})

    def accept(s, c):
        kind, view = c["kind"], c["view"]
        if (kind, view) in s.j["certs"] or s.done:
            return
        if kind == "notarize" and not s.voted("nullify", view) and not s.keeps("opener before the vote"):
            s.cast("finalize", view, c["payload"])
        if s.mem.get("early fuse") == (kind, view):      # the host fails before both writes
            s.crash()
            s.done = True
            return
        writes = [lambda: s.keep(c), lambda: s.j["certs"].update({(kind, view): c})]
        for write in writes if s.keeps("opener first") else writes[::-1]:
            write()
            if s.mem.get("fuse") == (kind, view):      # the host fails between the two writes
                s.crash()
                s.done = True
                return
        s.send("cert", **c)
        s.done = kind == "finalize" and c["payload"] == L
        if kind == "notarize" and not s.voted("nullify", view):
            s.cast("finalize", view, c["payload"])
        to = view + (1 if kind != "nullify" or s.keeps("own view only") else 2)
        if to > s.view:
            s.view = to
            s.extra.add(to)
            s.enter()

    @step("view")
    def hint(s, view):
        s.need(entry=False)
        s.view = view
        s.extra.add(view)

    @step()
    def timeout(s):
        if not s.done and not s.voted("finalize", s.view):
            s.cast("nullify", s.view, None)

    @step()
    def end(s):
        for k in [k for k in s.disk if k[0] == "journal"]:
            del s.disk[k]
        s.j = dict(certs={}, votes={}, openers={})

    @step("epoch", "view")
    def serve(s, epoch, view):
        at = (s.start["id"], epoch, view)
        out = {**s.j["openers"].get(at, {}), **s.disk.get("openers", {}).get(at, {})}
        if not s.keeps("kept fields only") and s.table(epoch, view):
            out[s.name] = release(s.root(), s.table(epoch, view)["cx"], s.name)
        s.net.loot.extend(out.values())
        return out

    @step("epoch", "view", "label", "data", "given")
    def read(s, epoch, view, label, data, given):
        """The reader inside a node. Its verdict is public."""
        tab = s.table(epoch, view)
        own = release(s.root(), tab["cx"], s.name)
        if s.epoch == epoch and any(v["field"] == own for v in s.j["votes"].values()) or not s.keeps("own release waits"):
            given[s.name] = own
        return opened(s.net, tab, label, given, data)


class Judge(Reader):
    @step("epoch", "view", "place", "field", "salt?")
    def accuse(s, epoch, view, place, field, salt=None):
        tab = s.table(epoch, view)
        if not tab or place not in tab["slot"]:
            raise Refused("base")
        tab = tab if s.keeps("board of the judge") or not salt else dict(tab, salt=salt)
        s.need(meets_at_the_judge=meets(tab, place, field))
        return not passes(tab, place, field)


def label_of(p, sender, purpose): return len(sender).to_bytes(1, "big") + sender + purpose if p.keeps("width of a label") else sender + purpose


def signed(p, epoch, view, label, data):
    return ("sealed", p.start["id"], (epoch, view) if p.keeps("target signed") else None, label, data if p.keeps("all bytes signed") else data[1:])


class Sender(Host):
    def __init__(s, net, name, start, hashed=False, least=0):
        super().__init__(net, name, start, hashed)
        s.least, (s.disk["key"], s.vk) = least, net.pair("sig")
        net.senders[name] = s.vk

    @step("epoch", "view", "purpose", "message")
    def seal(s, epoch, view, purpose, message):
        tab, label, fresh = s.table(epoch, view), label_of(s, s.name, purpose), s.draw(64)
        if not tab or not any(fresh):
            raise Refused("base")
        s.need(closed_view=lambda: not any(k[:2] == (s.start["id"], epoch) and k[2] >= view and who - s.net.C for k, who in s.net.voters.items()),
               threshold=s.board(epoch).plan["rule"] == "B" or tab["t"] >= s.least)
        if s.hashed and s.keeps("hedge"):
            last = s.load("lasting", "lasting_check")
            s.need(hedge_not_zero=any(last))
            fresh = flow(64, "hedge", s.name, last, fresh)
        if not s.keeps("sender erases"):
            s.mem["kappa"] = kappa_of(tab, label, message, fresh)
        data = seal(s.net, tab, label, message, fresh)
        return ("message", s.name, purpose, epoch, view, label, data, s.net.sign(s.disk["key"], signed(s, epoch, view, label, data)))


class App(Reader):
    """Takes messages from final blocks, opens them and names nobody."""

    def messages(s, margin=1):
        out = {}
        for place, at, p in s.posts:
            if p[0] == "message":
                _, sender, purpose, epoch, view, label, data, sig = p
                label = label_of(s, sender, purpose) if s.keeps("label from the signer") else label
                m = signed(s, epoch, view, label, data)
                if s.net.valid(s.net.senders.get(sender), sig, m) and s.ok(cut_off=place[0] // L < epoch or place[0] // L == epoch and at[1] < view - margin):
                    out.setdefault(H(m if s.keeps("filed whole") else data), (sender, purpose, epoch, view, label, data))
        return list(out.values())

    @step("epoch", "view", "given", "deciding?")
    def verdicts(s, epoch, view, given, deciding=False):
        """For each message to this view: sender, purpose, verdict, and whether the sender is named."""
        out = [(x[0], x[1], opened(s.net, s.table(epoch, view), x[4], dict(given), x[5], deciding)) for x in s.messages() if x[2:4] == (epoch, view)]
        return [(*x, x[2] == "refuse" and not s.keeps("a refusal names nobody")) for x in out]
