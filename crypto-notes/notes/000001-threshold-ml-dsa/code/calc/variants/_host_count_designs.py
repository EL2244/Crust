"""The steps of Nilas, Flurry, mixed lots and Nilas on groups at a small size, with the calls of Table D. A host with bad = True is the adversary's own and keeps no count."""
from _host_count_host import *

B, WORST = 12, 3  # Nilas's budget and largest charge
def charge(c): return 1 + c % 3
def unpad(label, scope, S, F, ops, total):
    for j, f, op in zip(S, F, ops, strict=True):
        cm, pad = commit(label, scope, j, op)
        if cm != f:
            raise Refused("base: opening")
        total = (total - pad) % P
    return total


class Design(Host):
    def calls(s, st): return (None, None) if s.bad else s.table(st)
    def on(s, rule, op="raise"): return op if s.keeps(rule) else None
    def stage(s, r, was, now):
        s.base(r.get("stage") == was, "stage")
        r.update(stage=now, over=True)
    def fits(s, terms): s.base(terms <= s.lst["date"], "terms")
    def vouching(s, r):
        rnd = s.seed()  # a vouch is hedged
        return rnd, s.net.sign(s.sk, rnd, s.design, s.lid, r["S"], r["t"], r["dom"], r["terms"])


class Nilas(Design):
    design, starts = "nilas", ("offer",)
    def table(s, st):
        late = not s.keeps("nilas reveal")  # without the rule the count is raised at Answer in place of Reveal
        return None, dict(offer="make", open=s.on("nilas open"), reveal=None if late else "raise", answer="raise" if late else None).get(st)

    def draw(s): return H(s.seed(), s.w.pair("lasting", s.i, s.i), s.lid, s.i)

    def offer(s, r):
        st = s.draw()
        cm, pad = commit("share", s.lid, s.i, H(st, "op"))
        r.update(stage="offer", x=short(2, st), op=H(st, "op"), hedge=H(st, "h"), cm=cm, name=cm, dom=s.dom)
        return cm, (img(s.dom, r["x"]) + pad) % P

    def open(s, r, S, F, salt, total, terms):
        s.stage(r, "offer", "open"), s.fits(terms), s.base(F[S.index(s.i)] == r["cm"], "own digest")
        r.update(S=S, F=F, total=total, terms=terms, kid=H(s.lid, S, F, salt, terms), made=0, nonces={}, bound={}, over=False)
        return r["op"]

    def finish(s, r, ops):
        s.stage(r, "open", "key")
        r.update(t=unpad("share", s.lid, r["S"], r["F"], ops, r["total"]), revealed=0, answered=0, ledger=0, over=False)
        return s.vouching(r)

    def commit(s, r, n):
        s.base("kid" in r and n not in r["nonces"], "stage")
        st = H(s.seed(), r["hedge"], r["kid"], r["made"])
        cm, pad = commit("nonce", r["kid"], s.i, H(st, "op"))
        r["made"] += 1
        r["nonces"][n] = (short(2**12, st), H(st, "op"), cm)
        return cm, (img(r["dom"], s.lost(r["nonces"][n][0])) + pad) % P

    def bind(s, r, n, S, F, total, msg):
        s.base(r.get("stage") == "key" and n in r["nonces"], "nonce")
        y, op, cm = r["nonces"].pop(n)
        s.base(F[S.index(s.i)] == cm, "own digest"), s.spend(r["kid"], msg)
        r["bound"][n] = (y, S, F, total, H(r["t"], msg))
        return op

    def reveal(s, r, n, F, total, msg):
        op = s.bind(r, n, r["S"], F, total, msg)
        r["revealed"] += 1
        return op

    def take_bound(s, r, n, ops):
        s.base(n in r.get("bound", ()), "bound")
        y, S, F, total, mu = r["bound"].pop(n)
        w = unpad("nonce", r["kid"], S, F, ops, total)
        return y, S, chal(mu, w), H(r["kid"], mu, S, F, total)

    def answer_(s, r, n, ops):
        y, S, c, _ = s.take_bound(r, n, ops)
        s.base(r["ledger"] + WORST * (r["revealed"] - r["answered"] - 1) + charge(c) <= B, "budget")
        r["ledger"] += charge(c)
        r["answered"] += 1
        return y + c * s.lost(r["x"])


class Flurry(Nilas):
    """T = 2. A session costs one unit, with a reserve of two, and a first ledger holds FUND units."""
    design, starts, FUND = "flurry", ("offer", "enter"), 4
    def table(s, st):
        if st == "take" and not s.keeps("life follows take"):
            return None, "make"
        return None, dict(offer="make", enter=s.on("flurry enter", "make"), open=s.on("flurry open"), finish=s.on("flurry finish"), reveal=s.on("flurry reveal"), give=s.on("flurry give")).get(st)

    def renames(s, p): return (p["st"], p["op"]) == ("finish", "raise") and not s.keeps("life follows finish")  # the raise stays, and a make follows it

    def draw(s):
        s.m["count"] += 1
        return H(s.seed(), s.pairkey(s.i), s.lid, s.i, s.m["epoch"], s.m["count"])

    def cell(s, a, b, cm): return uniform(K + M, "deal", s.pairkey(a + b - s.i), s.lid, a, b, cm)

    def offer(s, r):
        cm, body = super().offer(r)
        pts = {0: r["x"] % P, s.i: s.cell(s.i, s.i, cm)}
        return cm, body, {j: (interpolate(j, pts) - s.cell(s.i, j, cm)) % P for j in s.lst["keys"] if j != s.i}

    def open(s, r, **q):
        op = super().open(r, **q)
        r["hedge"] = H(s.pairkey(s.i), r["cm"])
        return op, {j: H(s.pairkey(j), "agree", r["kid"], s.i, j, r["total"]) for j in r["S"] if j != s.i}

    def share(s, S, F, e): return (e + sum(s.cell(j, s.i, f) for j, f in zip(S, F))) % P

    def finish(s, r, ops, tags, e):
        vouch = super().finish(r, ops)
        r["over"] = True
        s.base(all(tags[j] == H(s.pairkey(j), "agree", r["kid"], j, s.i, r["total"]) for j in r["S"] if j != s.i), "tags")
        r.update(x=s.share(r["S"], r["F"], e), ledger=s.FUND, over=False)
        return vouch, H(s.pairkey(s.i), "keep", r["kid"], r["t"], r["F"], r["x"])

    def reveal(s, r, n, S, F, total):
        """The message comes from the application."""
        s.base(r.get("ledger", 0) >= 2, "budget")
        op = s.bind(r, n, S, F, total, s.m["app"])
        r["ledger"] -= 2
        return op

    def answer_(s, r, n, ops):
        y, S, c, rq = s.take_bound(r, n, ops)
        r["ledger"] += 1
        masks = sum((1 if j > s.i else -1) * uniform(K + M, "mask", s.pairkey(j), rq, c) for j in S if j != s.i)
        return (y + times(c * lagrange(0, S, s.i), s.lost(r["x"])) + masks) % P

    def enter(s, r, S, kid, t, terms, F, e, keep, salt):
        st, x = s.draw(), s.share(S, F, e)
        s.base(keep == H(s.pairkey(s.i), "keep", kid, t, F, x), "keep")
        inv = H(st, kid, salt)
        r.update(stage="key", S=S, kid=kid, t=t, terms=terms, x=x, inv=inv, hedge=H(s.pairkey(s.i), inv), made=0, ledger=0, nonces={}, bound={}, dom=s.dom)
        if s.keeps("flurry enter"):
            r["name"] = inv
        return inv

    def give(s, r, i, inv, amt):
        s.base(r.get("stage") == "key" and r["ledger"] >= amt, "budget"), s.spend("gift", i, amt)
        r["ledger"] -= amt
        return H(s.pairkey(i), "gift", r["kid"], s.i, i, inv, amt)

    def take(s, r, inv, amt, tag):
        """The own gift alone."""
        s.base(r.get("inv") == inv, "inv")
        del r["inv"]
        r["ledger"] += amt * (tag == H(s.pairkey(s.i), "gift", r["kid"], s.i, s.i, inv, amt))
        if not s.keeps("life follows take"):
            r["name"] = s.seed()
        return True


class Chain(Design):
    L = 4
    def link(s, top, j, i=None, at=None):
        """Link j from link at, by default from the top."""
        for n in range(s.L if at is None else at, j, -1):
            top = H("link", s.lid, i or s.i, n, top)
        return top
    def tag(s, label, a, b, *x, size=32): return H(s.pairkey(a + b - s.i), label, a, b, *x)[:size]
    def joined(s, label, frm, *x, size=32): return functools.reduce(xor, [s.tag(label, l, s.i, *x, size=size) for l in frm if l != s.i], bytes(size))


def shift(*a): return short(4, "shift", *a)


class Mixed(Chain):
    """Four makers, T = 3, f = 1. One lot of each maker makes the one nonce of a batch. Lots are as wide as the largest challenge. An echo has one byte."""
    design, starts = "mixed", ("offer",)
    def table(s, st):
        if st == "answer":
            return ("raise", None) if s.keeps("mixed answer first") else (None, "raise")
        return None, dict(offer="make", open=s.on("mixed open"), deal=s.on("mixed deal"), reveal=s.on("mixed reveal")).get(st)

    def cell(s, a, b, *x): return uniform(K + M, "cell", s.pairkey(a + b - s.i), a, b, *x)

    def split(s, x, D, *at):
        rest = [D[(D.index(s.i) + k) % 4] for k in (1, 2, 3)]
        pts = {0: x % P, **{l: s.cell(s.i, l, *at) for l in rest[:2]}}
        return interpolate(s.i, pts), {rest[2]: (interpolate(rest[2], pts) - s.cell(s.i, rest[2], *at)) % P}

    def offer(s, r, dealer):
        st = H(s.seed(), s.pairkey(s.i), s.lid, s.i)
        cm, pad = commit("share", s.lid, s.i, H(st, "op"))
        r.update(stage="offer", top=H(st, "top"), hedge=H(st, "h"), dom=s.dom, anchor=s.link(H(st, "top"), 0))
        r["name"] = r["anchor"] if s.keeps("mixed anchor") or not dealer else cm
        if dealer:
            r.update(x=short(2, st), op=H(st, "op"), cm=cm)
        return (r["anchor"], cm, (img(s.dom, r["x"]) + pad) % P) if dealer else (r["anchor"],)

    def open(s, r, S, D0, anchors, F, total, terms):
        s.stage(r, "offer", "open"), s.fits(terms), s.base(anchors[s.i] == r["anchor"] and (s.i not in D0 or F[D0.index(s.i)] == r.get("cm")), "own")
        r.update(S=S, D0=D0, anchors=anchors, F=F, total=total, terms=terms, kid=H(s.lid, S, D0, anchors, F, total, terms), over=False)
        tags = {l: s.tag("agree", s.i, l, r["kid"]) for l in S if l != s.i}
        if s.i not in D0:
            return tags, None, {}
        r["own"], pts = s.split(r.pop("x"), S, "key", r["kid"])
        return tags, r["op"], pts

    def finish(s, r, ops, tag, pts):
        s.stage(r, "open", "key"), s.base(tag == s.joined("agree", r["S"], r["kid"]), "tags")
        key = (pts + sum(r["own"] if l == s.i else s.cell(l, s.i, "key", r["kid"]) for l in r["D0"])) % P
        r.update(t=unpad("share", s.lid, r["D0"], r["F"], ops, r["total"]), key=key, last=0, lots=[], bound={}, over=False)
        return True

    def vouch(s, r):
        s.base(r.get("stage") == "key", "stage")
        return s.vouching(r)

    def deal(s, r, b):
        s.base(r.get("stage") == "key" and b == len(r["lots"]) < s.L, "batch")
        x = short(2**10, s.seed(), r["hedge"], r["kid"], b)
        own, pts = s.split(x, r["S"], "lot", r["kid"], b)
        r["lots"].append(own)
        return img(r["dom"], x), pts

    def reveal(s, r, j, S, w, pts, msg):
        s.base(r.get("stage") == "key" and r["last"] < j <= len(r["lots"]) and s.i in S, "number"), s.spend(r["kid"], msg)
        rd = H(r["kid"], j, S, H(r["t"], msg), w)
        y = (pts + sum(r["lots"][j - 1] if l == s.i else s.cell(l, s.i, "lot", r["kid"], j - 1) for l in r["S"])) % P
        r["last"], r["bound"][j] = j, (rd, S, H(r["t"], msg), w, y)
        return s.link(r["top"], j), {l: s.tag("echo", s.i, l, rd, size=1) for l in S if l != s.i}

    def answer_first(s, r, j, links, tag):
        s.base(j in r.get("bound", ()), "bound")
        r["taken"] = r["bound"].pop(j)

    def answer_(s, r, j, links, tag):
        if "taken" not in r:
            s.answer_first(r, j, links, tag)
        rd, S, mu, w, y = r.pop("taken")
        r["over"] = True
        s.base(tag == s.joined("echo", S, rd, size=1), "echo")
        r["over"] = False
        s.base(all(s.link(links[l], 0, l, j) == r["anchors"][l] for l in S if l != s.i), "links")
        c = chal(mu, w + img(r["dom"], shift(rd, {**links, s.i: s.link(r["top"], j)})))
        return (y + times(c, s.lost(r["key"]))) % P


class Groups(Chain):
    """The form by request. Three holders, each with a group of its own for which it speaks. The first two are the witnesses, T = 2, f = 1."""
    design, starts = "groups", ("invite",)
    def table(s, st):
        return (s.on("groups compare", "compare") if st == "answer" else None), dict(invite="make", **{k: s.on("groups " + k) for k in ("share", "open", "commit", "reveal", "answer")}).get(st)

    def piece(s, r, j): return short(2**12 if j else 2, r["seed"], r["kid"], j)

    def lock(s, r, j, S, v):
        X = r["S"][:2]
        parts = {x: s.tag("part", s.i, x, r["kid"], j, v) for x in X if x != s.i and s.i in S}
        return parts, (xor(s.link(r["top"], j), H("lock", r["kid"], j, s.i, s.joined("part", S, r["kid"], j, v))) if s.i in X else None)

    def links(s, r, j, links): s.base(all(s.link(links[x], -1, x, j) == r["anchors"][x] for x in r["S"][:2]), "links")

    def invite(s, r, S, terms):
        st = H(s.seed(), s.pairkey(s.i), s.lid, s.i)
        s.fits(terms)
        r.update(stage="invite", S=S, terms=terms, top=H(st, "top"), op=H(st, "op"), seed=H(st, "seed"), dom=s.dom)
        r["u"] = s.link(r["top"], -1) if s.i in S[:2] else r["top"]
        r["name"] = s.link(r["top"], -1) if s.keeps("groups link") else r["u"]
        return r["u"]

    def share(s, r, anchors):
        s.stage(r, "invite", "share"), s.base(anchors[s.i] == r["u"], "own")
        r.update(anchors=anchors, kid=H(s.lid, r["S"], r["terms"], anchors), over=False)
        r["cm"], pad = commit("share", r["kid"], s.i, r["op"])
        return r["cm"], (img(r["dom"], s.lost(s.piece(r, 0))) + pad) % P

    def open(s, r, F, total):
        s.stage(r, "share", "open"), s.base(F[r["S"].index(s.i)] == r["cm"], "own")
        r.update(F=F, total=total, made=0, over=False)
        return r["op"], s.lock(r, 0, [], H(r["kid"], F, total))[1]

    def finish(s, r, ops, links):
        s.stage(r, "open", "key"), s.links(r, 0, links)
        r.update(t=unpad("share", r["kid"], r["S"], r["F"], ops, r["total"]), last=0, over=False)
        return True

    vouch = Mixed.vouch

    def commit(s, r, j):
        s.base(r.get("stage") in ("open", "key") and r["made"] < j <= s.L, "number")
        r["made"] = j
        return img(r["dom"], s.lost(s.piece(r, j)))

    def reveal(s, r, j, S, w, msg=None, mu=None):
        s.base(r.get("stage") == "key" and r["last"] < j <= s.L and len(set(S)) == 2 and (msg is None) != (s.i in S), "number")
        if s.i in S:
            s.spend(r["kid"], msg)
            mu = H(r["t"], msg)
        r["last"], r["req"] = j, (j, mu, w, H(r["kid"], j, S, mu, w))
        return s.lock(r, j, S, r["req"][3])

    def answer_first(s, r, j, links): s.base(r.get("req", [0])[0] == j, "bound")

    def answer_(s, r, j, links):
        s.answer_first(r, j, links)
        _, mu, w, v = r.pop("req")
        s.links(r, j, links)
        return s.piece(r, j) + chal(mu, w + img(r["dom"], shift(r["kid"], j, v, links))) * s.lost(s.piece(r, 0))
