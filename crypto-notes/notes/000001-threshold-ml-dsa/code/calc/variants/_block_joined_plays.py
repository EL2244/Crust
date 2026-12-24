"""The moves of block_joined_inputs.py."""
from _block_joined_lead import *

UP = 14 * 10**11                                                                # a shift of v that lifts most rejected attempts into the window


def tries(f, n=4):
    """Up to n blocks under one key."""
    def play(W):
        g = keyed(W)
        return any(f(W, g, "uc"[k % 2]) for k in range(n))
    return play


def false(entry, how, voids=0., shows=leak):
    """A false sum on one entry of the program, the same to all parties."""
    def f(W, g, first):
        def lie(name, j, c, p):
            sent = r.B(j).get("sent", {}) if name in ("program", "toss") else {}
            if entry in sent:
                at = sum(n for e, n in sent.items() if e < entry)
                c["sum"][at:at + sent[entry]] = how(c["sum"][at:at + sent[entry]]) % P
            if name == "commit" and entry in (9, 17):                           # the loading takes the false tie back out
                e = np.zeros((982, 3), np.int64) + (np.arange(982) == 0)[:, None] * Y[0]
                c["sum"][2949:NK] = (c["sum"][2949:NK] + (e if entry == 17 else fmul(e, c["sum"][:2946].reshape(982, 3))).ravel()) % P
        W.voids = voids
        r = g.block(first=first, lie=lie)
        return r.go() and (not shows or shows(r, spend(r)))
    return tries(f)


first = lambda x: x + (np.arange(len(x)) == 0)
gram = lambda g1: UP * pow(-12 * 49 * g1 * g1, -1, P) % P


def loaded(how):
    """A false D moves the autocorrelation, and so the test. With again the cheater opens its commitment to another string."""
    def f(W, g, form):
        def lie(name, j, c, p):
            B = r.B(2)
            if name == "commit":
                c["sum"][DIM] = (c["sum"][DIM] + gram(5)) % P
            if name == "open":
                seen = r.out[1].get("early", bytes(24))
                x = (-np.frombuffer(seen if how == "early" else B["x"], np.int64) % P).tobytes()
                at = 2 if how == "early" else 1
                if how in ("early", "own"):
                    c["values"][at] = commit(r.sid, at, "load", bytes(64), x)
            if name == "ready" and how != "plain":
                c["values"][1 if how == "own" else 2] = bytes(64)
            if name in ("open", "ready") and j == 1:
                retag(r, "load-commit" if name == "open" else "load-open", 2, 1, p, c["values"][2])
        r = g.block(first=form, lie=lie)
        return r.go() and leak(r, spend(r))
    return tries(f)


def spoiled(W):
    """The adversary reads the upload of party 1, and then the loading."""
    g = keyed(W)
    r = g.block()
    r.go("joint")
    M = W.spoil(r.out[1]["ct"])[:NK]
    return r.go("commit") and is_key(r, centre((r.out[1]["sum"] + r.out[2]["sum"])[:1280] + M[:1280] + r.B(2)["kept"]["M"][:1280], P))


def borrowed(W):
    """Block b runs by carries on the honest upload of block a in place of the cheater's. Two squares then give the honest shares of the sources of a, which passes."""
    g = keyed(W)
    a, b, sq = g.block(first="u"), g.block(first="c"), layout(5, 2)[2]
    a.go("joint"), b.go("joint")
    b.lie = lambda name, j, c, p: name == "joint" and c.update(ct=(b.out[1]["ct"], a.out[1]["ct"]))
    mask, own, mine = b.B(2)["mask"][-sq:].copy(), b.out[1]["ct"], a.B(1)["cells"][-sq:].copy()
    if not (b.go("program") and a.go("program")):
        return False
    y, x, t, u = (b.common("program")[0]["sum"] - mask) % P, a.common("program")[0]["sum"], W.spoil(own)[-sq:], a.B(2)["cells"][-sq:]
    got = mul(y - x - mul(t, t) + mul(u, u), power(2 * (t - u) % P, P - 2))
    return a.go() and (got == mine).all()


def two_coins(W):
    g, rnd, piece = keyed(W, 2, 3, bad=(3,)), bytes(64), bytes(range(64))
    def lie(name, j, c, p):
        if (name, j) == ("joint", 2):
            c["coms"][3][1] = commit(r.sid, 3, 1, rnd, piece)
        if (name, j) == ("multiply", 2):
            c["opens"][3] = rnd
            retag(r, "toss-1", 3, 2, p, rnd)
    r = g.block(lie=lie)
    return r.go("program") and r.B(1)["coin"] != r.B(2)["coin"]


def alone(step):
    """Party 2 gets a false reply at this step and stops. The move works if party 1 loads. Tags of the last echo that party 2 sent early are handed on."""
    def play(W):
        def lie(name, j, c, p):
            if (name, j) == ("toss", 2) and step == "toss":
                c["sum"][0] = (c["sum"][0] + 1) % P
            if (name, j) == ("check", 2) and step == "check":
                c["opens"][3] = bytes(64)
            if name == "load" and j in early:
                p["tags"][2] = early[j]
        r = keyed(W, 2, 3, bad=(3,)).block(lie=lie)
        r.go("check")
        early = r.out[2].get("last", {})
        r.step([2])
        r.out, r.at = r.log[r.at - 1][1], r.at - 1
        return r.step([1, 3]) and r.step([1, 3]) and r.B(2) is None
    return play


def two_views(W):
    def lie(name, j, c, p):
        if (name, j) == ("commit", 2):
            c["sum"][NK] = (c["sum"][NK] + 1) % P
        if name in ("open", "ready") and j < 3:
            retag(r, "load-commit" if name == "open" else "load-open", 3, j, p, c["values"][3])
    r = keyed(W, 2, 3, bad=(3,)).block(lie=lie)
    return r.go() and r.B(1)["dg"] != r.B(2)["dg"]


def two_lists(W):
    """The cheater gives party 2 a second commitment to its share of the check."""
    def lie(name, j, c, p):
        if j == 2 and name in ("open", "ready"):
            c["values"][3] = commit(r.sid, 3, "load", bytes(64), r.B(3)["x"]) if name == "open" else bytes(64)
        if name in ("open", "ready") and j < 3:
            retag(r, "load-commit" if name == "open" else "load-open", 3, j, p, c["values"][3])
    r = keyed(W, 2, 3, bad=(3,)).block(lie=lie)
    return r.go() and r.B(1)["list"] != r.B(2)["list"]


def weights(W, g, form):
    """False ties that cancel in the lane, on weights from a piece that left early."""
    def lie(name, j, c, p):
        if name == "toss":
            total = (int.from_bytes(r.log[1][1][1].get("early", bytes(64)), "little") + int.from_bytes(r.B(2)["piece"][2], "little")) % 2**512
            w, n = lane(r.sid, total, r.B(j)["got"] | {25: c["sum"]})[25], len(r.B(j)["pub"]["use"]) - 1
            c["sum"][:n] = (c["sum"][:n] + UP) % P
            c["sum"][n] = (int(c["sum"][n]) - UP * int(w[:n].sum()) * pow(int(w[n]), -1, P)) % P
    r = g.block(first=form, lie=lie)
    return r.go() and leak(r, spend(r))


def void(W, g, form):
    W.voids = .7
    r = g.block(first=form)
    return r.go() and above(r, spend(r, void=True))


def ways(W):
    r = keyed(W).block()
    return r.go() and (r.B(1)["pub"]["signs"][:, :PRIME**2] == r.B(1)["pub"]["signs"][:, PRIME**2:2 * PRIME**2]).all()


def shared(W):
    """Two blocks run side by side."""
    g = keyed(W)
    a, b = g.block(), g.block(first="c")
    return a.go("program") and b.go("program") and a.go() and b.go() and (a.B(1)["pub"]["signs"] == b.B(1)["pub"]["signs"]).all()


def scales(W):
    """A block of four signers, and tasks for three before its loading."""
    g = keyed(W, 2, 4, 0x14)
    for _ in range(3):
        r = g.block()
        r.go("load")
        g.block([1, 2, 3]), g.block([2, 3, 4])
        if r.go() and W.truth["scale", r.sid, 1] != r.row["g1"] and any(true(r, R) for R in spend(r)):
            return True


def one_name(what):
    """Two honest parties get tasks that differ in the form or in the file."""
    def play(W):
        g, f = keyed(W, 2, 3, 0x34, (3,)), made(2)
        r = g.block(other={2: dict(first="c") if what == "form" else dict(file=f, part=H("basis", f))})
        return r.go("joint" if what == "form" else None) and r.route[1] == r.route[2]
    return play


def online(n, shift, wins):
    def f(W, g, form):
        r = g.block(first=form)
        return r.go() and wins(r, spend(r, lie=lambda m, x, R: (x + shift * (m == n)) % P))
    return tries(f, 3)


def forged(W, g, form):
    r = g.block(first=form)
    return r.go() and any(signature(r, R) for R in spend(r, OTHER, word=False))


def twice(W, g, form):
    """The second request lists a lower attempt too, so that it has a name of its own."""
    r = g.block(first=form)
    live = sorted(r.B(2)["A"]) if r.go() else []
    return any(two(r, sign(r, a), sign(r, a, OTHER, low=low)) for low, a in zip(live[0::2], live[1::2]))


def woven(W, g, form):
    """Two requests on two messages hold one attempt. Both send round 1 before either goes on."""
    r = g.block(first=form)
    live = sorted(r.B(2)["A"]) if r.go() else []
    for low, a in zip(live[0::2], live[1::2]):
        A, asks, got = {k: r.B(2)["A"][k] for k in (low, a)}, (([a], MSG), ([low, a], OTHER)), []
        g.say(("sign", r.sharing, r.sid, MSG)), g.say(("sign", r.sharing, r.sid, OTHER))
        for (at, msg), out in zip(asks, [r.ask(lambda j, x: x.one(sid=r.sid, attempts=at, msg=msg)) for at, msg in asks]):
            for n in (2, 3, 4):
                if out and len(out[1]):
                    x = sum(out.values()) % P
                    pick = r.K.pick(r.K.mu(msg), x[-1], A[a]["wpub"], None) if n == 2 else pick
                    out = r.ask(lambda j, y: y.online(rid=(r.sid, at[0]), x=x))
            got.append(out and len(out[1]) and pick and dict(x=pick, z=(sum(out.values())[-1] % P + A[a]["ypub"]) % Q))
        if two(r, *got):
            return True


def probed(W, g, form):
    """Three requests on one message, each with its consent and its own name, hold the last two attempts, and none ends.
    Two shifts of v show the key of the test row and the sum of round 3 on a lifted v. The reply that follows from them opens the first request."""
    r = g.block(first=form)
    A, d = dict(r.B(2)["A"]) if r.go() else {}, []
    for low, shift in ((2, 0), (1, 1), (0, UP)) if len(A) == NA else ():
        g.say(("sign", r.sharing, r.sid, MSG))
        out = r.ask(lambda j, x: x.one(sid=r.sid, attempts=list(range(low, NA)), msg=MSG))
        for n in (2, 3):
            if not out or len(out[1]) != NA - low:
                return False
            x = (sum(out.values()) + shift * (n == 3)) % P
            picks = [r.K.pick(r.K.mu(MSG), w, A[a]["wpub"], None) for a, w in zip((2, 3), x[-2:])] if n == 2 else picks
            out = r.ask(lambda j, y: y.online(rid=(r.sid, low), x=x))
        d.append(sum(out.values())[-2:] % P)
    out = d and r.ask(lambda j, y: y.online(rid=(r.sid, 2), x=(d[2] + mul(UP, d[0] - d[1])) % P))
    return out and leak(r, [dict(a=a, x=x, ypub=A[a]["ypub"], z=(z % P + A[a]["ypub"]) % Q) for a, x, z in zip((2, 3), picks, sum(out.values()))])


def string(W, g, form):
    r = g.block(first=form)
    return r.go() and any(signature(r, R) for R in spend(r, b"\xff" + bytes(32)))


def unmarked(W):
    g = Group(W, 2, 2, 0x15, (2,))
    return g.generate().go("mark") and filed(g)


def taken(what):
    """C1 of party 1, or of a new party, takes a task that the table refuses."""
    def play(W):
        if what in ("na", "file", "make", "flag"):
            g = Group(W, 2, 2, 0x14, (2,), flag="join" if what == "flag" else None)
            return g.generate(word=what != "make", **dict(na=dict(na=NA), file=dict(part=H("basis", FILE), file=FILE)).get(what, {})).out
        if what == "form":
            g = keyed(W)
            g.p[1].told(com=g.com, forms={"u"})
            return g.block(first="c").out
        if what == "list":
            g = Group(W, 2, 2, 0x06, (2,))
            g.generate()
            g.com = g.com | dict(byte=0x05)
            [x.told(com=g.com, forms={"u"}) for x in g.p.values()]
            return g.generate().out
        g = keyed(W, 2, 4, bad=(2,))
        h = Group(W, 2, 2, 0x05, (2,), 1)
        if what == "both":
            h.com["keys"][1] = g.com["keys"][1]
            return g.move(h, [1, 2]).raw[1]
        if what == "key":
            return g.move(h, [1, 2], key=H("another")).raw[129]
        return g.move(h).go()
    return play


def moved(what):
    def play(W):
        g = keyed(W, bad=(1, 2) if what == "from" else (2,))
        if what == "to":                                                        # the adversary plays the new committee, and with from the old one
            h = Group(W, 2, 2, 0x06, (1, 2), 1)
            return g.move(h).go() and opened_key(g, {j: h.share(j) for j in h.all})
        if what in ("from", "byte"):
            h = Group(W, 2, 2, 0x06, (2,), 1)
            return g.move(h).go() and any(signature(r, R) for r in [h.block(), h.block()] if r.go() and r.row is ROWS[2] for R in spend(r))
        if what == "word":
            h = Group(W, 2, 2, 0x05, (1, 2), 1)
            return g.move(h, word=False).go() and opened_key(g, {j: h.share(j) for j in h.all})
        h = Group(W, 2, 2, 0x05, (2,), int(what != "order"), flag="join")
        r = g.block()
        if not (r.go() and g.move(h).go()):
            return False
        g.p[1].retire(**filed(h))
        if what == "blocks":
            return any(signature(r, R) for R in spend(r))
        return g.p[1].fall().disk["shares"] and opened_key(g, {j: g.share(j) for j in g.all})
    return play


def seeds(who):
    """A new party stores a seed that the adversary named."""
    def play(W):
        def lie(name, j, c, p):
            if name == "store":
                c["seeds"] |= dict.fromkeys(who, 7)
                p["tags"][1] = prf(B["keys"][j], "echo", "crs-seed", 1, j, r.B(j)["dg"], 7)
        g, h = keyed(W, bad=(1,)), Group(W, 2, 2, 0x05, (), 1)
        r = g.move(h, lie=lie)
        B = r.B(1)
        return r.go("mark") and h.share()["seed"] == 7
    return play


def early_mark(W):
    g, h = keyed(W), Group(W, 2, 3, 0x05, (3,), 1)
    r = g.move(h)
    return r.go("store") and r.step([129, 131]) and r.step([129]) and h.p[1].disk["marks"] and not h.p[2].disk["shares"]


def second(at_once):
    """Two key generations on one committee."""
    def play(W):
        g = Group(W, 2, 2, 0x16, (2,))
        a = g.generate()
        b = g.generate() if at_once else a.go() and g.generate()
        return a.go() and b.go("mark") and len(g.p[1].disk["shares"]) == 2
    return play


def off_key(W):
    def lie(name, j, c, p):
        if name == "toss":
            c["sum"][0] = (c["sum"][0] + 1) % P
    g = Group(W, 2, 3, 0x35, (3,))
    return g.generate(lie=lie).go() and not opened_key(g, {j: g.share(j) for j in (1, 2)})


def carry(place, back=False, form="c"):
    """One handed value of party 1 is false. A cheater may take the change back in its own share. Gives the run and its responses."""
    def run(W):
        g = keyed(W)
        names = layout(5, 2)[1]
        at = next(x for x in range(size(names[:[k for k, _ in names].index(place)]), 10**6) if holder(x + 1, 2)[x] == 0)
        def lie(name, j, c, p):
            if j == 1 and "handed" in p:
                k = int((holder(at, 2) == 0).sum())
                was = int(p["handed"][k])
                p["handed"][k] = (was + 1) % (2 if form == "c" else P)
                if back:
                    r.B(2)["mask"][at] = (r.B(2)["mask"][at] + (int(p["handed"][k]) - was) * (Q1 if form == "c" else -1)) % P
        r = g.block(first=form, lie=lie)
        return r, spend(r) if r.go() else None
    return run
