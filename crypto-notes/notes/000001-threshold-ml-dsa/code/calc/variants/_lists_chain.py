"""The list scheme on messages (specs/simplex-lists.md and specs/simplex-terms.md): headers, lists, nodes, clients and a network, over ideal signatures.

The tests in this file are those of the base, which has crates and controls in Lean, so no toy drops them. A refusal by one of them is named "base".
A signature signs mu, the hash of key, context string and message, as in FIPS 204. The adversary signs only under keys whose seed it knows.
"""
import copy

from _inputs_kit import *

L, NONE = 4, bytes(48)
def Hx(label, x): return hashlib.shake_256(b"simplex-lists/" + label + b"\0" + x).digest(48)
def u(n, w=8): return int(n).to_bytes(w, "big")
def num(b): return int.from_bytes(b, "big")
def faults(K): return (len(K) - 1) // 3
def quorum(K): return len(K) - faults(K)
def ident(name): return Hx(b"identity", name.encode())
def D(K): return Hx(b"committee", u(len(K), 2) + b"".join(ident(n) + pk for n, pk in K))
def height(h): return num(h[:8])
def parent(h): return h[8:56]
def domain(h): return h[56:104]
def names(h): return h[104:152]
def digest(h): return Hx(b"header", h)
def is_turn(h): return names(h) != NONE
def last(n): return n % L == L - 1
def follows(p, c): return height(c) == height(p) + 1 and parent(c) == digest(p) and domain(c) == (digest(p) if is_turn(p) else domain(p)) and (not is_turn(c) or last(height(c)))
def head(b): return u(b["height"]) + b["parent"] + b["dom"] + (D(b["next"]) if b["next"] else NONE) + Hx(b"data", H(b["items"], b["next"], b["payload"]))
def message(dom, i, body): return b"simplex-lists" + dom + u(i, 4) + body
def vote(kind, e, v, pv=0, p=b"", seed=b""): return bytes([kind]) + u(e) + u(v) + (b"" if kind == 1 else u(pv) + seed + p)
def attest(h): return b"\3" + h[:8] + digest(h)
def change_digest(number, entries): return Hx(b"data", b"\1" + u(number) + b"".join(ident(n) + (b"\1" + pk if pk else b"\0") for n, pk in entries))
def public(sk): return flow(32, "sig", sk)
def framed(ctx, m): return bytes([0, len(ctx)]) + ctx + m
def mu(pk, formatted): return H("mu", pk, formatted)
def sign(net, sk, m, ctx=b""): return net.sign(sk, mu(public(sk), framed(ctx, m)))
def verify(net, pk, m, sig, ctx=b""): return net.valid(pk, sig, mu(pk, framed(ctx, m)))
def forge(net, pk, m, ctx=b""): return sign(net, net.sks[pk], m, ctx) if net.sks.get(pk) in net.close() else None
def check(net, K, dom, body, count, lst):
    return lst is not None and len(lst) == count <= len(K) and rising([i for i, _ in lst]) and all(0 <= i < len(K) and verify(net, K[i][1], message(dom, i, body), s) for i, s in lst)
def base(ok):
    if not ok:
        raise Refused("base")


def apply(net, st, item):
    """ApplyItem of the rules of terms."""
    K, dom = st["K"], st["dom"]
    if item[0] == "post":
        _, i, pk, sig = item
        base(0 <= i < len(K) and i not in st["posts"] and verify(net, K[i][1], message(dom, i, b"\5" + pk), sig))
        st["posts"][i] = pk
    elif item[0] == "change":
        _, number, entries, lst = item
        c, old = change_digest(number, entries), {n for n, _ in K}
        base(len(entries) >= 4 and rising([n for n, _ in entries]) and all(pk or n in old for n, pk in entries) and (not st["change"] or number > st["change"][0]) and check(net, K, dom, b"\6" + c, quorum(K), lst))
        st["change"], st["marks"] = (number, entries, c), set()
    else:
        _, j, sig = item
        base(item[0] == "ready" and st["change"] and 0 <= j < len(st["change"][1]) and j not in st["marks"] and verify(net, st["change"][1][j][1], message(dom, j, b"\7" + st["change"][2]), sig))
        st["marks"].add(j)


def next_committee(st, e, R):
    K, ch = st["K"], st["change"]
    if ch and all(j in st["marks"] for j, (_, pk) in enumerate(ch[1]) if pk):
        rows = ch[1]
    elif R and e + 1 >= st["first"] + R:
        rows = [(n, None) for n, _ in K]
    else:
        return None
    at = {n: i for i, (n, _) in enumerate(K)}
    new = tuple((n, pk or st["posts"].get(at[n]) or K[at[n]][1]) for n, pk in rows)
    return None if len(set(new) & set(K)) > faults(K) else new


def opened(turn, K): return dict(K=K, dom=digest(turn), first=(height(turn) + 1) // L, posts={}, change=None, marks=set())


class Reader(Party):
    """What nodes and clients share: how a finalization or a list of attestations is read."""

    def finalized(s, K, dom, h, proof):
        _, v, pv, lst = proof
        return check(s.net, K, dom, vote(2, height(h) // L, v, pv, digest(h)), quorum(K), lst)

    def passes(s, K, dom, h, proof, least=None):
        base(len(h) == 200 and domain(h) == dom)
        return s.finalized(K, dom, h, proof) if proof[0] == "fin" else (least or faults(K) + 1) <= len(proof[1]) <= quorum(K) and check(s.net, K, dom, attest(h), len(proof[1]), proof[1])


class Client(Reader):
    def __init__(s, net, name, turn, K):
        super().__init__(net, name)
        assert D(K) == names(turn)
        s.h, s.K, s.dom, s.took = height(turn), K, digest(turn), [turn]

    @step("header", "proof")
    def take(s, header, proof):
        base(s.passes(s.K, s.dom, header, proof) and height(header) > s.h and not is_turn(header))
        s.h = height(header)
        s.took.append(header)
        return True

    @step("header", "proof", "K")
    def turn(s, header, proof, K):
        base(proof[0] == "att" and s.passes(s.K, s.dom, header, proof, quorum(s.K)) and D(K) == names(header))
        s.h, s.K, s.dom = height(header), K, digest(header)
        s.took.append(header)
        return True


class Node(Reader):
    """A validator or follower. keys is its key store and d its chain store. A node that is not strict passes a turn on any acceptance, as the game allows."""

    def __init__(s, net, name, corrupt=False, strict=True):
        super().__init__(net, name, corrupt)
        s.strict, s.keys, s.d = strict, {}, None

    def draw(s):
        sk, _ = s.net.pair("sig")
        if s.corrupt:
            s.net.tell(sk)
        return sk

    def launch(s, block, R):
        """It starts on the genesis or the turn that its operator gives."""
        z = head(block)
        s.d = dict(R=R, first=z, terms={}, taken={}, entered={z}, journal={}, state={}, blocks={digest(z): block}, dom=None, reached=-1)
        s.open(z, block["next"])

    def open(s, turn, K):
        dom = s.d["dom"] = digest(turn)
        s.d["terms"][dom], s.d["state"][dom] = (turn, K), opened(turn, K)
        s.d["taken"].setdefault(dom, set())
        s.settle(turn, K)

    def settle(s, turn, K):
        if height(turn) < s.d["reached"]:
            return
        s.d["reached"], k, mine = height(turn), s.keys, dict(K).get(s.name)
        held = [x for x in ("run", "next", "offer") if x in k and public(k[x]) == mine]
        keep = k[held[0]] if held else None
        for x in ["run", "next"] + held:
            if x in k and k[x] != keep:
                s.erased(k[x])
            k.pop(x, None)
        if keep:
            k["run"] = keep

    def erased(s, sk): pass

    def place(s, dom):
        base(dom == s.d["dom"] and "run" in s.keys)
        K = s.d["terms"][dom][1]
        base((s.name, public(s.keys["run"])) in K)
        return K, K.index((s.name, public(s.keys["run"])))

    def signs(s, dom, body):
        K, i = s.place(dom)
        return i, sign(s.net, s.keys["run"], message(dom, i, body))

    def cast(s, dom, kind, e, v, pv=0, p=b"", seed=b""):
        """The journal of Simplex: no two conflicting votes."""
        old = s.d["journal"].setdefault((dom, e, v), set())
        base(not any(s.clash(a, (kind, pv, p)) for a in old))
        out = s.signs(dom, vote(kind, e, v, pv, p, seed))
        old.add((kind, pv, p))
        return out

    def clash(s, a, b): return a[0] == b[0] != 1 and a != b or {a[0], b[0]} == {1, 2}

    def test(s, st, up, block):
        """Step of the rules of terms. It gives the state after the block."""
        h, st = head(block), copy.deepcopy(st)
        base(follows(up, h) and not (last(height(h)) and block["items"]))
        if last(height(h)):
            base(block["next"] == next_committee(st, height(h) // L, s.d["R"]))
            return opened(h, block["next"]) if block["next"] else st
        base(block["next"] is None)
        for item in block["items"]:
            apply(s.net, st, item)
        return st

    def holds(s, dom, h): return h == s.d["terms"][dom][0] or h in s.d["taken"][dom] and not is_turn(h)

    @step("dom", "view", "pview", "block", "up", "skips", "shown")
    def notarize(s, dom, view, pview, block, up, skips, shown):
        (K, _), h = s.place(dom), head(block)
        e, T = height(h) // L, quorum(K)
        base(0 <= pview < view and len(skips) == view - pview - 1 and all(check(s.net, K, dom, vote(1, e, pview + 1 + j), T, x) for j, x in enumerate(skips)))
        if pview == 0:
            base(s.holds(dom, up) and (height(up) == 0 or last(height(up))) and (height(up) + 1) // L == e)
        else:
            base(height(up) // L == e and (check(s.net, K, dom, vote(0, e, pview, shown[1], digest(up)), T, shown[2]) if shown[0] == "not" else s.finalized(K, dom, up, shown) and shown[1] == pview))
        if not (h == up and last(height(h)) and pview):
            base(digest(up) in s.d["state"])
            s.d["state"][digest(h)], s.d["blocks"][digest(h)] = s.test(s.d["state"][digest(up)], up, block), block
        return s.cast(dom, 0, e, view, pview, digest(h))

    def notarized(s, dom, e, view, pview, p, lst):
        K, _ = s.place(dom)
        base(check(s.net, K, dom, vote(0, e, view, pview, p), quorum(K), lst))

    @step("dom", "epoch", "view", "pview", "payload", "lst")
    def finalize(s, dom, epoch, view, pview, payload, lst):
        s.notarized(dom, epoch, view, pview, payload, lst)
        return s.cast(dom, 2, epoch, view, pview, payload)

    @step("dom", "epoch", "view")
    def nullify(s, dom, epoch, view): return s.cast(dom, 1, epoch, view)

    @step("dom", "block", "proof")
    def accept(s, dom, block, proof):
        """It takes one block at a height, on a finalization, on more than f attestations, or as the parent of a header that it has taken."""
        h = head(block)
        base(dom in s.d["terms"])
        K, mine = s.d["terms"][dom][1], s.d["taken"][dom]
        base(not is_turn(h) and any(parent(x) == digest(h) for x in mine) if proof[0] == "parent" else s.passes(K, dom, h, proof))
        base(all(height(x) != height(h) or x == h for x in mine))
        if digest(h) not in s.d["state"] and parent(h) in s.d["state"]:
            try:
                s.d["state"][digest(h)] = s.test(s.d["state"][parent(h)], s.d["terms"][dom][0] if parent(h) == dom else head(s.d["blocks"][parent(h)]), block)
            except Refused:
                base(not s.strict)      # the game asks for no test of the block here
        mine.add(h)
        s.d["blocks"][digest(h)] = block
        if proof[0] == "att" and len(proof[1]) == quorum(K):
            s.note(dom, h)
        return True

    def note(s, dom, h):
        if s.d["terms"][dom][0] in s.d["entered"]:
            s.d["entered"].add(h)

    @step("dom", "header")
    def attest(s, dom, header):
        base(header in s.d["taken"].get(dom, ()) and domain(header) == dom)
        return s.signs(dom, attest(header))

    @step("header", "K", "lst")
    def enter(s, header, K, lst):
        """Pass. A strict node needs T attestations under the domain that it leaves."""
        dom = s.d["dom"]
        old = s.d["terms"][dom][1]
        base(D(K) == names(header) and domain(header) == dom)
        if lst or s.strict:
            base(s.passes(old, dom, header, ("att", lst), quorum(old)))
            s.d["taken"][dom].add(header)
            s.note(dom, header)
        base(header in s.d["taken"][dom])
        s.open(header, K)
        return True

    def top(s):
        dom = s.d["dom"]
        return max(s.d["taken"][dom] | {s.d["terms"][dom][0]}, key=height)

    def newest(s): return s.d["state"][digest(s.top())]

    @step()
    def post(s):
        """Duty 1: one next key for the term, on fresh bytes."""
        s.place(s.d["dom"])
        s.keys.setdefault("next", None)
        s.keys["next"] = s.keys["next"] or s.draw()
        pk = public(s.keys["next"])
        i, sig = s.signs(s.d["dom"], b"\5" + pk)
        return "post", i, pk, sig

    @step()
    def ready(s):
        """Duty 2."""
        st = s.newest()
        base(st["change"] and "offer" in s.keys and (s.name, public(s.keys["offer"])) in st["change"][1])
        j = list(st["change"][1]).index((s.name, public(s.keys["offer"])))
        return "ready", j, sign(s.net, s.keys["offer"], message(st["dom"], j, b"\7" + st["change"][2]))


class World:
    """The network. It moves messages, keeps all blocks, and signs under the keys that the adversary knows."""

    def __init__(w, net, N=4, bad=(0,), make=Node, R=1, payload=(), nodes=None, **opts):
        w.net, w.R, w.heads = net, R, {}
        w.n = nodes or {"v%02d" % i: make(net, "v%02d" % i, corrupt=i in bad, **opts) for i in range(N)}
        for x in w.n.values():
            x.keys.setdefault("offer", None)
            x.keys["offer"] = x.keys["offer"] or x.draw()
        w.K = tuple((n, public(x.keys["offer"])) for n, x in w.n.items())
        w.genesis = w.block(None, nxt=w.K, payload=(net.rng.bytes(32), L, R) + tuple(payload))
        w.z = head(w.genesis)
        w.dom, w.path, w.fins, w.atts = digest(w.z), [w.genesis], {}, {}
        for x in w.n.values():
            x.launch(w.genesis, R)

    def block(w, up, items=(), nxt=None, payload=()):
        p = up and head(up)
        b = dict(height=height(p) + 1 if p else 0, parent=digest(p) if p else NONE, dom=(digest(p) if is_turn(p) else domain(p)) if p else NONE, items=tuple(items), next=nxt, payload=payload)
        w.heads[digest(head(b))] = head(b)
        return b

    def join(w, x):
        x.launch(w.genesis, w.R)
        w.n[x.name] = x
        return x

    def good(w, K=None): return [n for n, pk in K or w.K if w.net.sks.get(pk) not in w.net.close()]
    def exposed(w, K): return len(K) - len(w.good(K))

    def gather(w, K, dom, body, who, ask, count=None):
        """Signatures of the named nodes, and then of known keys, cut to count. It gives None if too few pass."""
        got = dict(r[:2] for n in who for r in [ask(w.n[n])] if r)
        for i, (_, pk) in enumerate(K):
            got.setdefault(i, forge(w.net, pk, message(dom, i, body)))
        got = sorted((i, x) for i, x in got.items() if x and verify(w.net, K[i][1], message(dom, i, body), x))[:count or quorum(K)]
        return tuple(got) if len(got) == (count or quorum(K)) else None

    def notar(w, K, b, up, v, pv, who, skips=(), shown=None):
        h = head(b)
        return w.gather(K, b["dom"], vote(0, height(h) // L, v, pv, digest(h)), who, lambda x: x.notarize(dom=b["dom"], view=v, pview=pv, block=b, up=head(up), skips=skips, shown=shown))

    def nul(w, K, dom, e, v, who): return w.gather(K, dom, vote(1, e, v), who, lambda x: x.nullify(dom=dom, epoch=e, view=v))

    def fin(w, K, b, v, pv, lst, who):
        h = head(b)
        e = height(h) // L
        out = w.gather(K, b["dom"], vote(2, e, v, pv, digest(h)), who, lambda x: x.finalize(dom=b["dom"], epoch=e, view=v, pview=pv, payload=digest(h), lst=lst))
        return out and ("fin", v, pv, out)

    def att(w, K, h, who, count=None): return w.gather(K, domain(h), attest(h), who, lambda x: x.attest(dom=domain(h), header=h), count)

    def grow(w, items=(), payload=(), who=None, take=None, nxt=0):
        """One calm view on top of the path. At a last height the block names what the rules give, and a turn is not yet passed."""
        up, who = w.path[-1], w.good() if who is None else who
        n = up["height"] + 1
        if nxt == 0:
            nxt = next_committee(w.n[who[0]].newest(), n // L, w.R) if last(n) else None
        b, pv = w.block(up, items, nxt, payload), 0 if n % L == 0 or n == 1 else w.v
        w.v = pv + 1
        lst = w.notar(w.K, b, up, w.v, pv, who, shown=w.fins.get(digest(head(up))) if pv else None)
        proof = lst and w.fin(w.K, b, w.v, pv, lst, who)
        if proof:
            w.path.append(b)
            w.fins[digest(head(b))] = proof
            for x in w.n.values() if take is None else map(w.n.get, take):
                x.corrupt or x.accept(dom=b["dom"], block=b, proof=proof)
        return proof and b

    def turn(w, who=None, enter=None):
        """The top of the path is a turn: attestations, and the pass."""
        b = w.path[-1]
        h = head(b)
        lst = w.atts[digest(h)] = w.att(w.K, h, w.good() if who is None else who)
        for x in w.n.values() if enter is None else map(w.n.get, enter):
            x.corrupt or x.enter(header=h, K=b["next"], lst=lst)
        w.K, w.dom = b["next"], digest(h)
        return lst

    def posts(w, who=None):
        """Posts of the named nodes, and a fresh known key at each known key."""
        out = [p for n in (w.good() if who is None else who) for p in [w.n[n].post()] if p]
        for i, (n, pk) in enumerate(w.K):
            if n not in w.good():
                sk, new = w.net.pair("sig")
                w.net.tell(sk)
                out.append(("post", i, new, forge(w.net, pk, message(w.dom, i, b"\5" + new))))
        return out

    def term(w):
        """A calm epoch with posts, up to a passed turn."""
        ok = w.grow(w.posts())
        while ok and not last(w.path[-1]["height"]):
            ok = w.grow()
        return bool(ok and w.path[-1]["next"] and w.turn())

    def above(w, x, y):
        while x and height(x) > height(y):
            x = w.heads.get(parent(x))
        return x == y

    def forked(w, *held):
        all_ = [h for hs in held for h in hs]
        return any(not w.above(x, y) and not w.above(y, x) for x in all_ for y in all_)
