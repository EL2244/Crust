"""The network of split_callers_inputs.py: a safe chain, honest delivery, and the tools of f cheaters. It calls steps with messages, and reads a disk only to copy it, to damage it, to judge or to take public values."""
import copy

from _split_callers_node import *

L0, BLK, OTHER = (0, 0, 0), H("block"), H("other block")


class Chain:
    def __init__(c, net, name="a", pair=None):
        c.net, c.name, c.blocks, c.win, c.tok, c.key, c.root, c.proof, c.files, c.cast_votes = net, name, [], {}, {}, {}, {}, {}, {}, {}
        c.sec, c.pub = pair or net.listing()
        (c.operator, key), c.op, c.answers = net.pair("sig"), Operator(net), []
        c.forged = False      # set when the vote keys of an ended era finalize blocks
        c.p, c.epoch, c.epochs, c.began, c.view, c.seen = {i: Node(net, i, {}, (name, key)) for i in net.good}, 0, [], -1, 0, {}
        c.enlist(c.sec, c.pub)

    def enlist(c, sec, pub):
        c.sec, c.pub = sec, pub
        [p.ids.update({pub["keys"][i]: sec["sk"][i], pub["votes"][i]: sec["vs"][i]}) for i, p in c.p.items()]

    def child(c, b, of=None):
        up = of or (c.blocks[-1] if c.blocks else None)
        return b if b["parent"] else b | dict(parent=up and H(up), height=b["height"] if b["height"] is not None else up["height"] + 1 if up else 0)

    def honest(c, b, data={}, who=None): return sum(bool(c.p[i].vote_block(block=b, data=data)) for i in (c.p if who is None else who))
    def passes(c, b, data={}, who=None): return c.forged or c.honest(b, data, who) + c.net.f >= c.net.T

    def commit(c, b, to=None, more={}):
        c.blocks.append(b), c.epochs.append(c.epoch)
        c.view += 1
        [c.p[i].see(at=len(c.blocks) - 1, epoch=c.epoch, block=b, kind="final", view=c.view, **more.get(i, {})) for i in (c.p if to is None else to)]
        if b["height"] == c.began + LEN:
            c.epoch, c.began = c.epoch + 1, b["height"]
        return True

    def final(c, b, to=None, data={}, more={}): return c.passes(b := c.child(b), data) and c.commit(b, to, more)
    def pad(c, to=None): return all([c.final(block(), to) for _ in range(c.began + LEN - 1 - c.blocks[-1]["height"])])      # up to the place of the last block
    def ends(c, k=LEAD, to=None): return all([c.pad(to) and c.final(block(), to) for _ in range(k)])
    def catch(c, p): [p.see(at=k, epoch=c.epochs[k], block=b, kind="final") for k, b in enumerate(c.blocks) if k >= p.disk["at"]]
    def order(c, epoch, b=None): return dict(block=b or c.blocks[-1], epoch=epoch, sig=c.net.sign(c.operator, "resume", H(b or c.blocks[-1]), epoch))

    def halt(c, epoch): return dict(epoch=epoch, sig=c.net.sign(c.operator, "stop", epoch))

    def pairs(c, p):
        """A node that was down gets the pairs from its operator, each with the blocks up to the named one."""
        while out := c.op.hand(stands=p.disk["epoch"]):
            if not p.resume(**c.order(out[1], out[0]), below=c.blocks[p.disk["at"]:out[0]["height"] + 1]):
                return False
        return True

    def fetched(c, x):
        """The operators ask all places for the block of a notarization."""
        if x["best"] and not x["best"]["block"]:
            x["best"]["block"] = next((b for p in c.p.values() for b in [p.serve_block(digest=x["best"]["digest"])] if b), None)
        return x

    def note(c, b, who=None, to=None):
        """A block gets T votes in a new view, and its notarization reaches all, or those in to."""
        if not c.passes(b, who=who):
            return False
        c.view, c.seen[H(b)] = c.view + 1, b
        [c.p[i].noted(epoch=c.epoch, digest=H(b), view=c.view) for i in (c.p if to is None else to)]
        return True

    def above(c, low, high):
        """The blocks above low, up to high, as far as parents lead down."""
        path, have = [high], c.seen | {H(x): x for x in c.blocks}
        while path[0]["height"] > low["height"] and path[0]["parent"] in have:
            path = [have[path[0]["parent"]]] + path
        return path[H(path[0]) == H(low):]

    def start(c, epoch, stop=None, between=lambda: True, to=None, shown=None, after=lambda: True, stands=None, other=()):
        """The operators stop places, which the cheaters join with what they show, name a block and start the chain again. stands is epoch, first height and last block of operators that lag, and other holds answers that come from elsewhere."""
        (at, began, b), more = stands or (c.epoch, c.began, c.blocks[-1]), True
        named = [b]      # the last final block of the operators, and each block that they name
        while more:
            c.answers = [c.p[i].stop(**c.halt(at)) for i in (c.p if stop is None else stop)]
            got = [*c.answers, *other] + [dict(place=i, epoch=at, best=shown and shown | dict(digest=H(shown["block"]))) for i in c.net.C]
            if not between() or not (out := c.op.pair(journals=[c.fetched(x) for x in got], epoch=at, began=began, tip=b, T=c.net.T)):
                return False
            (b, more), between = out, lambda: True
            at, began, named = at + 1, b["height"], named + [b]
        if not c.op.named(block=b, epoch=epoch, stands=at - 1, tip=H(named[0]), below=[x for low, high in zip(named, named[1:]) for x in c.above(low, high)]) or not after():
            return False
        below = [b]
        while H(below[0]) not in {H(x) for x in c.blocks}:
            below = [c.seen.get(below[0]["parent"]) or c.blocks[-1]] + below
        ok = all([c.p[i].resume(**c.order(epoch, b), below=below[1:]) for i in (c.p if to is None else to)])
        c.blocks, c.epochs, c.epoch, c.began = c.blocks + below[1:], c.epochs + [c.epoch] * len(below[1:]), epoch, b["height"]
        return ok

    def plan(c, first=None, **k):
        """The list that the rule of the chain gives, and the fields of a block that fixes it."""
        [p.told(plan=(c.pub["keys"], c.pub["votes"], 1)) for p in c.p.values()]
        return c.pub | dict(chain=c.name, first=(c.epoch + LEAD) * bool(c.blocks) if first is None else first, version=1) | k

    def era(c, first=None, to=None, more={}, **k):
        d = c.plan(first, **k)
        if not c.final(block(era=d), to, more=more):
            return None
        c.dsc = d
        return era_name(c.net, d)

    def session(c, era, attempt=0, late=(), who=None):
        """An attempt that ends. The f cheaters and f + 1 honest members sign the root."""
        n, sid = c.net, H("sid", era, attempt, c.pub["keys"])
        record, points, files = n.session(sid, late)
        root = H("root", record)
        [p.join(era=era, points=points[i]) for i, p in c.p.items()]
        sigs = {i: c.p[i].sign_root(era=era, attempt=attempt, record=record) for i in who or c.p}
        c.proof[root] = {i: sigs[i] for i in sorted(sigs)[:n.T - n.f]} | {i: n.sign(c.sec["sk"][i], "root", sid, root) for i in n.C}
        c.files[root], c.points = files, {i: points[i] for i in n.C}
        return root, record

    def name_root(c, era, attempt, root, record, to=None):
        if not c.final(block(roots=[(era, attempt, root, c.proof[root])]), to, {root: (record,)}):
            return False
        [c.p[i].fetch(era=era, record=record) for i in (c.p if to is None else to)]
        c.root[era], c.key[era] = root, c.net.runs[root]["key"]
        return True

    def reg(c, era, i, salt=None, root=None):
        return c.p[i].register(era=era, files={}) if i in c.p else c.net.register(era, root or c.root[era], i, c.sec["sk"][i], salt=salt)[1]

    def keys(c, era, attempt=0, late=(), skip=(), to=None):
        assert c.name_root(era, attempt, *c.session(era, attempt, late, to), to)
        assert c.final(block(regs=[(era, c.reg(era, i)) for i in range(c.net.N) if i not in (*late, *skip) and (to is None or i in (*to, *c.net.C))]), to)

    def share(c, era, i): return c.net.runs[c.root[era]]["shares"][i]      # for cheaters, and for parties that have fallen

    def cheat(c, era, i, label=L0, how="up", share=None, kd=None, named=None):
        """A signed window of a cheater. named is the key in the digest."""
        share = share or c.share(era, i)
        kd = kd or c.net.vk(era, i, share)
        w, tok = c.net.make(era, i, share, label, kd, how)
        c.tok[H(w)] = tok
        return dict(era=era, sender=i, label=label, window=w, kd=kd, sig=c.net.sign(c.sec["sk"][i], context(c.net, "window"), window_digest(era, i, label, named or kd, w)))

    def says(c, i, kind, slot, g): return dict(kind=kind, slot=slot, digest=g, place=i, sig=c.net.sign(c.sec["sk"][i], *word(c.net, kind, slot, g, i)))
    def stored(c, slot, who=None): return [w for i in (c.p if who is None else who) for w in c.p[i].words(slot=slot)]
    def slot(c, m, named=None): return (m["era"], m["sender"], m["label"]), window_digest(m["era"], m["sender"], m["label"], named or m["kd"], m["window"])

    def spread(c, words, to):
        """Words go to these parties, and so do their answers. Gives all words."""
        seen, out = set(), []
        while words:
            new, words = [w for w in words if w and H(w) not in seen], []
            seen |= {H(w) for w in new}
            out += new
            words = [c.p[i].hear(**w) for w in new for i in to]
            words = [w for w in words if w and H(w) not in seen]
        return out

    def cast(c, m, to=None, helped=("echo", "ready"), named=None, hear=None):
        """The window goes to some parties, cheaters add their words, and all words go to hear."""
        to = list(c.p) if to is None else to
        c.win[m["era"], m["sender"], m["label"]] = m["window"]
        return c.spread([c.p[i].echo(**m) for i in to] + [c.says(i, k, *c.slot(m, named)) for i in c.net.C for k in helped], to if hear is None else hear)

    def settle(c):
        """All that honest parties serve or send again arrives, and cheaters are silent."""
        [c.catch(p) for p in c.p.values()]
        for _ in range(3):
            [p.echo(**m) for p in c.p.values() for era, i, x in p.ask_sender() if i in c.p for m in [c.p[i].send(era=era, label=x)] if m]
            [c.spread(c.stored(slot), [i]) for i, p in c.p.items() for slot in p.ask()]
            [p.take(slot=slot, **x) for p in c.p.values() for slot, g in p.lacks() for q in c.p.values() for x in [q.serve(digest=g)] if x]

    def windows(c, era, label=L0, cheat="up", skip=(), to=None):
        for i in range(c.net.N):
            if i not in skip and (m := c.p[i].send(era=era, label=label) if i in c.p else c.cheat(era, i, label, cheat)):
                c.cast(m, to)

    def open(c, late=(), skip=(), **k):
        era = c.era(**k)
        c.keys(era, late=late)
        c.windows(era, skip=(*late, *skip))
        return era

    def false_vote(c, era, i, kind, epoch, view, blk, token, sec=None): return dict(kind=kind, epoch=epoch, view=view, block=blk, place=i, token=token, sig=c.net.sign((sec or c.sec)["vs"][i], string(c.net, "vote", kind, era, epoch, view, blk, i, token)))
    def token(c, era, i, epoch, view, w=None): return c.tok[H(w or c.win[era, i, locate(epoch, view)[0]])][locate(epoch, view)[1]]

    def votes(c, era, view=0, kind=0, blk=BLK, epoch=0, who=None, cheat=True):
        out = {i: v for i in (c.p if who is None else who) for v in [c.p[i].vote(kind=kind, epoch=epoch, view=view, block=blk)] if v}
        c.cast_votes.setdefault((epoch, view), set()).update(out)
        return out | {i: c.false_vote(era, i, kind, epoch, view, blk, c.token(era, i, epoch, view)) for i in c.net.C if cheat and (era, i, locate(epoch, view)[0]) in c.win}

    def cert(c, votes, S): return certificate(*(votes[S[0]][k] for k in ("kind", "epoch", "view", "block")), [votes[i] for i in S])
    def with_cheaters(c, but=()): return sorted({*c.net.C, *[i for i in c.net.good if i not in but][:c.net.T - c.net.f]})
    def truth(c, era, epoch=0, view=0): return c.net.truth(c.key[era], era, epoch, view)
    def wrong(c, era, out, epoch=0, view=0): return isinstance(out, bytes) and out != c.truth(era, epoch, view)
    def named(c): return any(i in p.named for p in c.p.values() for i in c.net.good)

    def split(c, cert):
        """After all honest messages, one honest node takes the certificate and another does not."""
        c.settle()
        return len({isinstance(p.read(**cert), bytes) for p in c.p.values()}) == 2

    def silenced(c, era, i):
        """After all honest messages, no other node takes the vote of honest i."""
        c.settle()
        v = c.p[i].vote(kind=1, epoch=0, view=0, block=b"")
        return bool(v) and not any(p.check(**v) is True for j, p in c.p.items() if j != i)

    def ahead(c, era, tokens, epoch=0, view=0):
        """Tokens of T places and public rows give the true seed, while fewer than T - f honest parties have voted on the view."""
        n, label = c.net, locate(epoch, view)[0]
        tokens = {i: c.token(era, i, epoch, view) for i in n.C} | tokens
        S = sorted(tokens)[:n.T]
        return len(S) == n.T and len(c.cast_votes.get((epoch, view), ())) < n.T - n.f and n.value(era, n.N, epoch, view, S, [tokens[i] for i in S], [c.win[era, i, label]["low"] for i in S]) == c.truth(era, epoch, view)

    def from_share(c, era, i, share, epoch=0, view=0): return c.net.make(era, i, share, locate(epoch, view)[0])[1][locate(epoch, view)[1]]


def twin(p, build=None):
    """A copy that starts from the disk of p."""
    q = Node(p.net, p.name, p.ids, p.chain, build or p.build)
    q.disk = copy.deepcopy(p.disk)
    return q


def equations(net, ms, p):
    """For each window its MAC key and its check value at position p. All are public."""
    return [(*net.mac(H("statement", m["era"], m["sender"], m["label"], m["kd"], m["window"]["low"], m["window"]["seals"]), m["window"]["c1"]), m["window"]["checks"][p]) for m in ms]


def eliminate(net, ms, p):
    """The token at position p from three windows on one mask."""
    if len(ms) < 3 or not all(ms):
        return None
    Q, ((a, b, x), (c, d, y), (e, f, z)) = net.Q, equations(net, ms, p)
    det = ((a - c) * (b - f) - (a - e) * (b - d)) % Q
    return (((x - y) * (b - f) - (x - z) * (b - d)) * pow(det, -1, Q) % Q, ((a - c) * (x - z) - (a - e) * (x - y)) * pow(det, -1, Q) % Q) if det else None


def reduce_two(net, ms, p):
    """The token at position p from two windows on one mask: the point of [0, P)^2 on one equation modulo Q, by reduction in the plane and rounding, in integers."""
    if len(ms) < 2 or not all(ms):
        return None
    Q, ((a, b, x), (c, d, y)) = net.Q, equations(net, ms, p)
    if (a - c) % Q == 0:
        return None
    inv, dot, nearest = pow(a - c, -1, Q), lambda u, v: u[0] * v[0] + u[1] * v[1], lambda n, m: (2 * n + m) // (2 * m)
    u, v = (Q, 0), ((d - b) * inv % Q, 1)
    while True:
        k = nearest(dot(u, v), dot(v, v))
        u = (u[0] - k * v[0], u[1] - k * v[1])
        if dot(u, u) >= dot(v, v):
            break
        u, v = v, u
    t = ((x - y) * inv % Q, 0)
    w, det = (t[0] - P // 2, t[1] - P // 2), u[0] * v[1] - u[1] * v[0]
    i, j = (nearest(n * (1 if det > 0 else -1), abs(det)) for n in (w[0] * v[1] - w[1] * v[0], u[0] * w[1] - u[1] * w[0]))
    return t[0] - i * u[0] - j * v[0], t[1] - i * u[1] - j * v[1]
