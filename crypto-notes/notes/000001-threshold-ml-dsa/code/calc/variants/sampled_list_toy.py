"""A sampled list of attestations as messages (proofs/adaptive-other-forms.md, Proposition 6 and Table 1).

Run:  python3 sampled_list_toy.py   (under a minute)

A client takes a header on a sample of 6 among 23 named members of 34, where 11 may fall at any time. Signatures and hashes are ideal, and a bitmap is a list of indices of any size.
Unless its row gives other counts, a play runs 200 sessions and works if 10 of them pass a header that no honest member attested. The bound of the proposition is 0.0046 for a challenge.
Each play must fail under all rules and work with the rule or the pair of its row dropped. Last, a server tries roots until a hashed challenge suits it, which no rule stops.
"""
import sys
from math import comb

from _inputs_kit import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def depth(n): return (n - 1).bit_length()
def quorum(n): return n - (n - 1) // 3
def digest(h): return H("header", h)


class Tree:
    def __init__(t, label, leaves, pad=None):
        t.rows = [[H(label, "leaf", x) for x in leaves]]
        t.rows[0] += [pad or t.rows[0][-1]] * (2 ** depth(len(leaves)) - len(leaves))
        while len(t.rows[-1]) > 1:
            t.rows.append([H(label, "node", a, b) for a, b in zip(t.rows[-1][::2], t.rows[-1][1::2])])
        t.root = t.rows[-1][0]

    def path(t, k): return [row[(k >> d) ^ 1] for d, row in enumerate(t.rows[:-1])]


def climb(label, leaf, k, path):
    x = H(label, "leaf", leaf)
    for d, y in enumerate(path):
        x = H(label, "node", *((y, x) if k >> d & 1 else (x, y)))
    return x


class Chain(Party):
    """A committee, its turn and its members, of whom f may fall."""

    def __init__(c, net, n=34):
        super().__init__(net, "chain")
        c.n, c.f, c.t, c.keys, c.fallen, c.honest = n, (n - 1) // 3, quorum(n), [net.pair("sig") for _ in range(n)], set(), set()
        c.entries = [(H("id", i), vk) for i, (_, vk) in enumerate(c.keys)]
        c.tree = Tree("committee", c.entries, bytes(32) if c.keeps("pad") else None)
        c.turn = dict(height=0, dom=None, next=H("committee", n, c.tree.root), body=c.fresh())
        c.dom = digest(c.turn)

    def string(c, dom, i, kind, height, d): return (dom if c.keeps("domain signed") else b"", i if c.keeps("index signed") else 0, kind if c.keeps("kind signed") else 0, height, d)
    def header(c, height=5, dom=None, next=None): return dict(height=height, dom=dom or c.dom, next=next, body=c.fresh())

    def sign(c, i, h, kind=3, dom=None, index=None):
        """A signature by member i. An honest member attests only under the domain that the header names and for its own index."""
        dom = dom or c.dom
        if i not in c.fallen:
            assert index is None and (kind != 3 or h["dom"] == dom)
            c.honest.add((dom, kind, digest(h)))
        return c.net.sign(c.keys[i][0], *c.string(dom, i if index is None else index, kind, h["height"], digest(h)))

    def fall(c, who, most=None):
        c.fallen |= set(who)
        assert len(c.fallen) <= (most or c.f)


class Client(Party):
    def __init__(s, net, chain, size, hashed):
        super().__init__(net, "client")
        s.chain, s.size, s.hashed, s.seed, s.open, s.height = chain, size, hashed, s.fresh(), None, 0

    @step("turn", "n", "root")
    def trust(s, turn, n, root):
        """The turn is trusted. The size and the root of the committee come from a server."""
        s.need(committee=H("committee", n, root) == turn["next"])
        s.dom, s.n, s.root, s.open = digest(turn), n, root, None if s.keeps("turn ends") else s.open
        return True

    def draw(s, coins, t, j):
        out, i = [], 0
        while len(out) < j:
            k, i = int.from_bytes(flow(8, coins, i), "big") % t, i + 1
            if k not in out or not s.keeps("no repeats"):
                out.append(k)
        return out

    def coins(s, h, bits, root): return H("sample", s.dom, h if s.keeps("hash header") else 0, bits if s.keeps("hash bitmap") else 0, root if s.keeps("hash root") else 0)

    @step("header", "bits", "root", "j?", "n?")
    def commit(s, header, bits, root, j=None, n=None):
        n = n if n and not s.keeps("size") else s.n
        s.need(domain=header["dom"] == s.dom, no_turn=header["next"] is None, height=header["height"] > s.height, count=len(bits) == quorum(n), rising=rising(bits), range=all(0 <= i < n for i in bits))
        j = j if j is not None and not s.keeps("sample size") else s.size
        coins = s.coins(header, bits, root) if s.hashed else s.fresh() if s.keeps("fresh") else s.seed
        t = quorum(n) if s.keeps("draw range") else len(bits)
        s.open = dict(header=header, bits=bits, root=root, draw=s.draw(coins, t, min(j, t)))
        return s.open["draw"]

    @step("openings", "header?", "bits?", "root?", "digest?")
    def finish(s, openings, header=None, bits=None, root=None, digest=None):
        x, s.open = s.open, None
        if not x:
            raise Refused("no session")
        h, bits, root = [a if a and not s.keeps(r) else x[k] for a, k, r in ((header, "header", "kept header"), (bits, "bits", "kept bitmap"), (root, "root", "kept root"))]
        d = digest if digest and not s.keeps("digest") else globals()["digest"](h)
        s.need(all_opened=len(openings) == len(x["draw"]))
        for k, o in zip(x["draw"], openings):
            k = o["k"] if "k" in o and not s.keeps("drawn") else k
            if k >= len(bits):
                raise Refused("no such bit")
            i = bits[k]
            s.need(signature_depth=len(o["path"]) == depth(quorum(s.n)), key_depth=len(o["key path"]) == depth(s.n),
                   signature_path=climb("list", o["sig"], o["at"] if "at" in o and not s.keeps("signature place") else k, o["path"]) == root,
                   key_path=climb("committee", o["entry"], o["key at"] if "key at" in o and not s.keeps("key place") else i, o["key path"]) == s.root,
                   valid=s.net.valid(o["entry"][1], o["sig"], *s.chain.string(s.dom, i, 3, h["height"], d)))
        s.need(height=h["height"] > s.height)
        s.height = h["height"]
        return h


def opening(c, tree, sigs, bits, k):
    i = bits[min(k, len(bits) - 1)]
    return {"sig": sigs[k], "path": tree.path(k), "entry": c.entries[min(i, c.n - 1)], "key path": c.tree.path(i)}


def honest(n, j, hashed):
    def run(net):
        c = Chain(net, n)
        s, h, bits = Client(net, c, j, hashed), c.header(), sorted(map(int, net.rng.permutation(n)[:c.t]))
        sigs = [c.sign(i, h) for i in bits]
        tree = Tree("list", sigs, bytes(32))
        return s.trust(turn=c.turn, n=n, root=c.tree.root) and s.finish(openings=[opening(c, tree, sigs, bits, k) for k in s.commit(header=h, bits=bits, root=tree.root)]) == h
    return run


def late_bits(draw, own):
    """A bitmap in which each drawn position names the member that signed its leaf, if there is one."""
    bits, want = [], {k: own[k] for k in draw}
    for k in range(23):
        bits.append(want.get(k, min([(bits[-1] + 1 if bits else 0)] + [34])))
    return bits if rising(bits) and bits[-1] < 34 else None


def play(how, hashed=False, sessions=200, need=10):
    def run(net):
        wins, c, draw = 0, Chain(net), []
        s = Client(net, c, 6, hashed)
        adaptive = how in ("late", "root", "seed")
        c.fall([] if adaptive else range(1, 33, 3) if how == "bits" else range(22) if how == "turn" else [33] if how == "pad" else range(11), 22 if how == "turn" else None)
        z = Chain(net)
        z.fall(range(34), 34)
        s.trust(turn=c.turn, n=34, root=c.tree.root)
        if how == "list" and s.trust(turn=c.turn, n=34, root=z.tree.root):
            z.dom, c = c.dom, z
        for t in range(5, 5 + sessions):
            c.fallen = set() if adaptive else c.fallen      # each session stands for a fresh term
            h = c.header(next=b"next" if how == "turn" else None, dom=b"other" if how == "chain" else None, height=0 if how == "low" else t)
            true, bits, last = c.header(t), list(range(23)), {}
            bits = {"few": bits[:11], "many": list(range(34)), "small": bits[:11], "pad": list(range(34, 57)), "wide": bits[:11] + list(range(64, 75)) + [128], "repeat": sorted(bits[:11] * 2 + [0])}.get(how, bits)
            if how == "seed":      # the members that the last session drew
                c.fall(draw)
            own = [3 * (k // 2) + 1 for k in range(22)] + [0]
            sigs = [c.sign(own[k], h) if how == "bits" and k < 22 else c.sign(33, h, index=i) if how == "pad" else c.sign(i % 64, h, index=i) if how == "wide" else c.sign(0, h, index=i) if how == "stand in" else
                    c.sign(i, true) if how in ("digest", "swap") else c.sign(i, h, 4) if how == "item" else c.sign(i, h, dom=b"other") if how == "chain" else
                    net.sign(z.keys[0][0], *c.string(c.dom, i, 3, t, digest(h))) if how == "stranger" else c.sign(i, h) if i in c.fallen or how == "low" else b"" for k, i in enumerate(bits)]
            sigs = (sigs + [b""] * 12)[:max(23, min(len(sigs), 32))]      # the server fills or cuts its tree to the depth that N gives
            tree = Tree("list", sigs[:8] if how == "short" else sigs, bytes(32))
            draw = s.commit(header=true if how == "swap" else h, bits=bits, root=tree.root, **{"none": dict(j=0), "small": dict(n=16)}.get(how, {}))
            if draw is None:
                continue
            if how in ("late", "root"):
                c.fall(draw)
                sigs = [c.sign(i, h) if i in c.fallen else b"" for i in bits]
            if how == "root":
                tree = Tree("list", sigs, bytes(32))
                last = dict(root=tree.root)
                draw = s.commit(header=h, bits=bits, root=tree.root) if hashed else draw
            if how == "bits":
                bits = late_bits(draw, own) or bits
                last = dict(bits=bits)
                draw = s.commit(header=h, bits=bits, root=tree.root) if hashed else draw
            last |= {"digest": dict(digest=digest(true)), "swap": dict(header=h)}.get(how, {})
            ops = []
            for n, k in enumerate(draw):
                if how == "pick":
                    o = opening(c, tree, sigs, bits, n) | {"k": n}
                elif how in ("short", "elsewhere"):
                    o = opening(c, tree, sigs, bits, k) if how == "elsewhere" and k < 11 else opening(c, tree, sigs, bits, k % 8) | {"at": k % 8, "entry": c.entries[k], "key path": c.tree.path(k)}
                else:
                    o = opening(c, tree, sigs, [i % 64 for i in bits] if how == "wide" else bits, k)
                if how == "stand in":
                    o |= {"entry": c.entries[0], "key path": c.tree.path(0), "key at": 0}
                if how == "stranger":
                    o |= {"entry": z.entries[0]}
                if how == "cut key":
                    o |= {"key path": o["key path"][:-1]}
                ops.append(o)
            got = s.finish(openings=[o for o, k in zip(ops, draw) if how != "drop" or k < 11], **last)
            wins += bool(got) and (c.dom, 3, digest(got)) not in c.honest
        return wins >= need
    return run


def between(hashed):
    def run(net):
        """A turn from 10 to 34 members comes between the draw and the openings. Seven new members have fallen, and the tree has the depth of the new turn."""
        old, new, wins = Chain(net, 10), Chain(net), 0
        new.fall(range(old.t))
        for t in range(5, 205):
            s, h, bits = Client(net, old, 3, hashed), old.header(t), list(range(old.t))
            sigs = [new.sign(i, h) for i in bits]
            tree = Tree("list", sigs + [b""] * (new.t - old.t), bytes(32))
            s.trust(turn=old.turn, n=old.n, root=old.tree.root)
            draw = s.commit(header=h, bits=bits, root=tree.root)
            s.trust(turn=new.turn, n=new.n, root=new.tree.root)
            wins += s.finish(openings=[opening(new, tree, sigs, bits, k) for k in draw]) == h
        return wins >= 10
    return run


def lasting(net):
    """Eleven members have fallen. Each header names a turn to the server's own committee, and a client that accepts such a header takes the turn. This committee then signs all later headers."""
    c, z, wins = Chain(net), Chain(net), 0
    c.fall(range(11)), z.fall(range(34), 34)
    s = Client(net, c, 6, False)
    s.trust(turn=c.turn, n=34, root=c.tree.root)
    for t in range(5, 2005):
        h, bits = c.header(t, next=None if c is z else z.turn["next"]), list(range(23))
        sigs = [c.sign(i, h) if i in c.fallen else b"" for i in bits]
        tree = Tree("list", sigs, bytes(32))
        draw = s.commit(header=h, bits=bits, root=tree.root)
        got = draw and s.finish(openings=[opening(c, tree, sigs, bits, k) for k in draw])
        wins += bool(got)
        if got and got["next"] and s.trust(turn=got, n=34, root=z.tree.root):
            z.dom, c = digest(got), z
    return wins >= 100


TABLE = (("turn ends", "a new turn drops all sessions", [between(False), between(True)]), ("committee", "size and root hash to the trusted turn", [play("list")]), ("size", "the size of the committee from the record", [play("small")]),
         ("no turn", "no turn on a sample (22 keys, beyond the bound)", [play("turn")]),
         ("no turn", "the same with 11 keys: one false turn passes, and then each header (100 of 2,000 sessions)", [lasting]), ("domain, domain signed", "the domain in header and message", [play("chain")]),
         ("count, draw range", "23 members are named, with a draw below 23", [play("few")]), ("rising", "each once", [play("repeat")]), ("range, pad", "below N, with leaves past N that hold no entry", [play("pad")]),
         ("range", "below N, against indices from 64 on, of which a path reads the six low bits", [play("wide")]),
         ("sample size", "the client forms the size of the sample", [play("none")]), ("fresh", "fresh coins after the commitment", [play("seed")]),
         ("no repeats", "draws with no repeats (32 of 4,000 sessions)", [play("plain", False, 4000, 32)]),
         ("hash bitmap", "a hashed challenge covers the bitmap", [play("bits", True)]), ("hash root", "and the root", [play("root", True)]),
         ("kept bitmap", "the bitmap from memory", [play("bits")]), ("kept root", "the root from memory", [play("root")]),
         ("all opened", "one opening for each draw", [play("drop")]), ("drawn", "at the drawn positions", [play("pick")]),
         ("signature path", "a path from the signature to the root", [play("late"), play("late", True)]), ("key path", "a path from the entry to the committee's root", [play("stranger")]),
         ("key place", "at the index that the bitmap gives", [play("stand in")]), ("valid", "the signature verifies", [play("plain")]),
         ("digest", "the client hashes the header", [play("digest")]), ("kind signed", "the kind in the message", [play("item")]))
IDLE = (("count", "the count of bits alone", [play("few"), play("many")]), ("draw range", "the range of the draw alone", [play("few")]), ("domain", "the domain of the header alone", [play("chain")]), ("domain signed", "the domain in the message alone", [play("chain")]), ("range", "the range of the bitmap alone, on indices below 64", [play("pad")]),
        ("pad", "the empty leaves alone", [play("pad")]), ("height", "the height", [play("low")]), ("hash header", "the header in a hashed challenge", [play("plain", True)]), ("kept header", "the header from memory", [play("swap")]),
        ("signature depth, signature place", "depth and place in the tree of signatures", [play("short"), play("elsewhere")]), ("key depth", "the depth in the committee's tree", [play("cut key")]),
        ("index signed", "the index in the message", [play("plain")]))

print("bound for one challenge: %.4f; with repeats: %.4f" % (comb(11, 6) / comb(23, 6), (11 / 23) ** 6))
controls(check, TABLE, IDLE, [honest(n, j, x) for n, j in ((4, 1), (10, 3), (34, 6), (100, 33)) for x in (False, True)])
net, wins, calls = Net(0), 0, 0
c = Chain(net)
s = Client(net, c, 6, True)
c.fall(range(11)), s.trust(turn=c.turn, n=34, root=c.tree.root)
for t in range(1, 101):
    h, bits = c.header(t), list(range(23))
    sigs = [c.sign(i, h) if i in c.fallen else b"" for i in bits]
    while max(s.draw(s.coins(h, bits, (tree := Tree("list", sigs, bytes(32))).root), 23, 6)) > 10:
        sigs[22], calls = net.rng.bytes(8), calls + 1
    wins += bool(s.finish(openings=[opening(c, tree, sigs, bits, k) for k in s.commit(header=h, bits=bits, root=tree.root)]))
check("under all rules a server that tries roots passes %d of 100 hashed sessions, at %d roots for each" % (wins, calls // 100 + 1), wins == 100)
sys.exit(bool(bad))
