"""Members of the two variants (Table A) and ends of a link (Table B) of proofs/adaptive-gyre.md. Used by adaptive_log_inputs.py."""
import functools
from itertools import product

from _adaptive_log_dealing import *


def ring(order, h, d, chords=False):
    """Edges up to distance d. With chords, for even f: distance f/2, and an edge from place k to place k + f + 1 for k = 0 to f."""
    i, n = order.index(h), len(order)
    more = {order[b if a == i else a] for a in range(n // 2 + 1) for b in [(a + n // 2 + 1) % n] if i in (a, b)} if chords else set()
    return ({order[(i + k) % n] for k in range(chords - d, d + 1 - chords)} | more) - {h}


class Member(Party):
    """A member of a batch with a coordinator. Dealing and extraction are ideal: it holds points of uniform values and pad keys."""

    def __init__(s, net, j, sk, rec, key, P, pts, pads, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.sk, s.rec, s.key, s.P, s.pts, s.pads = j, sk, rec, key, P, pts, pads
        s.rules = {}      # hosts that lay the ring on another order of places
        s.words = set()

    def text(s, rec, key, m): return ("approval", H(rec) if "record approved" not in s.net.drop else None, key if "key approved" not in s.net.drop else None, m if "message approved" not in s.net.drop else None)

    @step("m")
    def approve(s, m):
        [s.net.met.add(r) for r in ("record approved", "key approved", "message approved")]
        s.corrupt or s.net.approved.add((s.rec["keys"][s.j], H(s.rec), s.key, m))
        return s.net.sign(s.sk, s.text(s.rec, s.key, m))

    @step("m")
    def word(s, m):
        """The word of its caller to echo m, as in B.6. It is not signed, so it is no approval."""
        s.words.add(m)

    @step("m", "approvals", "keys?", "T?")
    def echo(s, m, approvals, keys=None, T=None):
        if approvals is None:
            s.need(approvals_only=False)
            if m not in s.words:
                raise Refused("B.6")
            return True
        keys, T = s.rec["keys"] if s.keeps("listed keys") or not keys else keys, s.rec["T"] if s.keeps("count formed") or T is None else T
        s.need(distinct=rising([p for p, _ in approvals]), signed=lambda: all(p in keys and s.net.valid(keys[p], g, s.text(s.rec, s.key, m)) for p, g in approvals if p != s.j or s.keeps("own tested")))
        if len(approvals) != T or not approvals:
            raise Refused("B.6")
        return True

    def edges(s, h, active, group):
        f, keep = s.rec["f"], lambda r: s.net.met.add(r) or r not in s.net.drop
        order = (sorted(group) if keep("rising order") else list(group)) if keep("graph on group") else sorted(s.P)
        order = [order[k] for k in s.rules.get(h, range(len(order)))]
        return ring(order, h, f // 2 + 1 if keep("connected") else f // 2, s.rec.get("chords", False)) & set(group)

    def pad(s, h, l, group, block):
        """The pad that member h adds for its edge to l. This member is one of the two."""
        s.net.met.add("rule in label")
        return nums(len(s.pts), s.pads[h + l - s.j], sorted(group), block, s.rules.get(h) if "rule in label" not in s.net.drop else None)

    @step("active", "block")
    def parts(s, active, block):
        f = s.rec["f"]
        group = [active[(block + k) % len(active)] for k in range(2 * f + 1)]
        s.need(rising_list=rising(active), group=len(set(group)) == 2 * f + 1 and set(group) <= set(s.P))
        if s.j not in group:
            raise Refused("B.3")
        return [(x * x * lag(set(group), 0, s.j) + sum((1 if s.j < l else -1) * s.pad(s.j, l, group, block)[v] for l in s.edges(s.j, active, group))) % PRIME for v, x in enumerate(s.pts)]


def roots(seen, bad, opened):
    """seen holds rows (pads, points, number): a sum of hidden pads, and of squares of points (value, position) under weights. bad holds the points of the cheaters.
    Gives the values at 0 that the rows fix, among the roots of the opened squares, or None."""
    piv, left = {}, []
    for pads, sq, c in seen:
        r = {("p", k): v % PRIME for k, v in pads.items()} | {("s", k): v % PRIME for k, v in sq.items()} | {("c", 0): c}
        while ps := [k for k, v in r.items() if k[0] == "p" and v]:
            k = min(ps, key=repr)
            if k not in piv:
                piv[k] = {x: v * pow(r[k], -1, PRIME) % PRIME for x, v in r.items()}
                break
            r = {x: (r.get(x, 0) - r[k] * piv[k].get(x, 0)) % PRIME for x in r.keys() | piv[k].keys()}
        else:
            left.append(r)
    root = {v: pow(y, (PRIME + 1) // 4, PRIME) for v, y in opened.items()}
    fit = [g for signs in product((1, -1), repeat=len(root)) for g in [{v: t * root[v] % PRIME for v, t in zip(root, signs)}]
           if all(sum(w * read({0: g[k[1][0]], **bad[k[1][0]]}, k[1][1]) ** 2 for k, w in r.items() if k[0] == "s") % PRIME == r["c", 0] for r in left)]
    return fit[0] if len(fit) == 1 else None


class Wire(Log):
    """The pad of a frame is an oracle. A simulator sends uniform bodies, one for each exported secret, name and true body, and sets the oracle when an end falls."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.table, n.sent, n.simulate, n.capsules, n.drawn = {}, [], False, [], {}

    def oracle(n, size, *x): return n.table.setdefault((repr(plain(x)), size), n.rng.bytes(size))
    def box(n, key, count, head, body): return dict(head=head, tag=(t := flow(32, "tag", key, count, head, body)), text=xor(body, flow(len(body), "cipher", key, t)))

    def unbox(n, key, count, rec):
        body = xor(rec["text"], flow(len(rec["text"]), "cipher", key, rec["tag"]))
        return body if rec["tag"] == flow(32, "tag", key, count, rec["head"], body) else None


def ends(f):
    """A refusal ends the dial or link. The keys of the link stay in memory, where a fall shows them. A message with other fields ends nothing here."""
    @functools.wraps(f)
    def run(s, **msg):
        try:
            return f(s, **msg)
        except Refused:
            s.live, s.over = s.live and not s.keeps("end at refusal"), True
            raise
    return run


class End(Party):
    """One end of one link, in a process of the party at this position."""

    def __init__(s, net, disk, j, com, corrupt=False):
        super().__init__(net, j, corrupt)
        s.disk, s.j, s.com, s.link, s.live, s.over, s.spent, s.taken = disk, j, com, None, False, False, set(), {}

    def once(s, *x):
        """The first message spends the nonce or key, also if it is refused, and the mark outlives the link."""
        new = x not in s.spent
        s.spent.add(x)
        return new

    def held(s):
        if not s.live:
            raise Refused("no link")
        return s.link

    def forms(s, rule): return s.net.met.add(rule) or rule not in s.net.drop
    def coin(s, role, *seen): return s.net.F(s.net.F(s.disk["secret"], s.fresh() if s.forms("fresh coins") else b""), role, s.com[s.j], s.peer, seen)
    def text(s, kind, holder, other, nonce, *x): return (kind, (holder, other) if s.forms("names signed") else None, nonce if s.forms("nonce signed") else None, x)

    def meet(s, peer, key):
        if peer not in s.com or peer == s.j:
            raise Refused("peer")
        s.at, s.over, s.peer = peer, False, s.com[peer] if s.keeps("peer key") or key is None else key

    def derive(s, ss, ek, ct):
        use, holder = lambda *u: s.net.F(ss, u if s.forms("two keys") else u[:1]), getattr(s, "ek", None) == ek
        x = use("export") if s.forms("export secret") else H("export", (ek, ct, s.nonce))
        s.link = dict(x=x if s.forms("export size") else x[:1], out=use("key", holder), inn=use("key", not holder), sent=0, got=0, names={})
        s.live = True

    @step("peer", "key?")
    def hello(s, peer, key=None):
        s.meet(peer, key)
        s.nonce = s.coin("nonce")
        return dict(nonce=s.nonce)

    @step("peer", "nonce", "key?")
    def offer(s, peer, nonce, key=None):
        s.meet(peer, key)
        s.nonce, s.dk = nonce, s.coin("key", nonce)
        s.ek = flow(32, "kem", s.dk)
        s.net.sks[s.ek] = s.dk
        return dict(ek=s.ek, sig=s.net.sign(s.disk["sk"], s.text("key", s.com[s.j], s.peer, nonce, s.ek)))

    @step("ek", "sig")
    @ends
    def take_key(s, ek, sig):
        s.need(key_signed=lambda: s.net.valid(s.peer, sig, s.text("key", s.peer, s.com[s.j], s.nonce, ek)), one_capsule=s.once("nonce", s.nonce), end_at_refusal=not s.over)
        ct, ss = s.net.encaps(ek, s.coin("coin", s.nonce, ek))
        s.corrupt or s.net.capsules.append((ek, ct))
        s.derive(ss, ek, ct)
        return dict(ct=ct, sig=s.net.sign(s.disk["sk"], s.text("capsule", s.peer, s.com[s.j], s.nonce, ct, ek if s.forms("key in capsule") else None)))

    @step("ct", "sig")
    @ends
    def take_capsule(s, ct, sig):
        s.need(capsule_signed=lambda: s.net.valid(s.peer, sig, s.text("capsule", s.com[s.j], s.peer, s.nonce, ct, s.ek if s.forms("key in capsule") else None)), one_decapsulation=s.once("key", s.ek), end_at_refusal=not s.over, key_goes=s.dk is not None)
        s.derive(s.net.decaps(s.dk, ct), s.ek, ct)
        s.dk = None if s.keeps("key goes") else s.dk      # the key of the KEM goes in the act that opens the link
        return True

    def pad(s, x, name, size): return s.net.oracle(size, x, name if s.forms("name in pad") else None) if s.forms("inner pad") else bytes(size)

    @step("name", "body")
    @ends
    def send(s, name, body):
        L = s.held()
        s.need(one_body=L["names"].setdefault(name, body) == body)
        inner = s.net.drawn.setdefault((L["x"], name, body), s.net.rng.bytes(len(body))) if s.net.simulate else xor(body, s.pad(L["x"], name, len(body)))
        L["names"][name], L["sent"] = body, L["sent"] + 1
        s.net.sent.append((s.j, name, body, inner))
        return s.net.box(L["out"], L["sent"] - 1, name, inner)

    @step("head", "tag", "text")
    @ends
    def take(s, head, tag, text):
        L = s.held()
        inner = s.net.unbox(L["inn"], L["got"], dict(head=head, tag=tag, text=text))
        if inner is None:
            raise Refused("items 2 and 5")
        L["got"] += 1
        s.need(sender=head[1] == s.at, receiver=head[2] == s.j)
        if not s.net.simulate:
            s.taken.setdefault(head, xor(inner, s.pad(L["x"], head, len(inner))))
        return True

    def fall(s):
        """The simulator sets the pad of each frame on this link, where the oracle is still free, and shows the keys."""
        for _, name, body, inner in s.net.sent:
            if s.forms("inner pad"):
                s.net.table.setdefault((repr(plain((s.link["x"], name if s.forms("name in pad") else None))), len(body)), xor(body, inner))
        return s.link
