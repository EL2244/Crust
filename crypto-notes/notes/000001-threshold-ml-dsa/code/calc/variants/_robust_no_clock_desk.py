"""The honest coordinator of Table C (proofs/frazil-robust.md, section 6). Its one timer is that of the fresh start. Links deliver in order, and a schedule picks who moves next."""
from _robust_no_clock import *


class Desk(Party):
    def __init__(c, land, prep=None, slow=(), ticks=False, last=None, early=0, roam=()):
        Party.__init__(c, land.net, "desk")
        c.land, c.W, c.prep, c.slow, c.ticks, c.slowest = land, land.W, prep or land.W.all, set(slow), ticks, last
        c.early, c.roam, c.listed, c.epoch, c.mixed, c.last, c.books = early, roam, set(), 0, False, None, {j: set() for j in land.W.all}
        c.still, c.forced = False, 0      # nothing could move at the end of the last wait; fresh starts after such a wait
        c.queue, c.named, c.owes, c.rec, c.stock, c.mute, c.log, c.refusals, c.late, c.debt = {j: [] for j in land.W.all}, set(), set(), {}, [[], [], []], set(), [], set(), {}, {}

    def free(c, j): return j not in c.named and (j not in c.owes or not c.keeps("free senders"))
    def blame(c, who, why): c.named.update(who), c.owes.difference_update(who), c.log.extend([why] * bool(who))

    def post(c, who, call, msg, back=None, L=None):
        """msg is a message, or a function of j that gives None while the message is held back. L is the list that it belongs to."""
        for j in who:
            if j not in c.named:
                c.queue[j].append((call, msg, back, {L["V"]["coin"], *(x for p in L["V"]["pos"] for x in p)} if L else set()))

    def due(c, j):
        """The first message to j that is not held back, and shares no list or item with one that is."""
        held = set()
        for n, (call, msg, back, names) in enumerate(c.queue[j]):
            m = None if held & names else msg(j) if callable(msg) else msg
            if m is not None:
                del c.queue[j][n]
                return (call, m, back) if m != "close" else ("close", dict(coin=next(x for x in names if x[1] == "coin")), None)
            if not c.keeps("others pass"):
                return None
            held |= names if c.keeps("hold on items") else {x for x in names if x[1] == "coin"}

    def move(c):
        """Delivers one message. Slow parties move only if nobody else can. False if nothing can move."""
        rng, live = c.net.rng, [j for j in c.W.all if c.queue[j] and j not in c.mute]
        for j in sorted(live, key=lambda j: (j == c.slowest, j in c.slow, rng.random())):
            x, p = c.due(j), c.land.p[j]
            if x:
                call, m, back = x
                if c.ticks and j in c.slow:
                    p.tick()
                p.stage(call)
                c.books[j] = c.books[j] | {m["coin"]} if call == "start" else c.books[j] - {m["coin"]} if call == "dismiss" else c.books[j]
                out = getattr(p, call)(**m)
                if j in c.late and call == "dispute":
                    c.late.pop(j)()
                if p.lies("silent " + call):
                    c.mute.add(j)
                elif call == "next" and type(out) is dict and out["body"] and p.lies("hold"):
                    p.lie["held out"], c.late[j] = out, lambda: back(j, out)
                elif call in ("start", "next") and out is None:
                    c.refusals.add((m["coin"], j))
                elif back and out is not None and j not in c.named:
                    back(j, out)
                return True
        return False

    def wait(c, test):
        while True:
            out = test()
            if out is not None and out is not False:
                return out
            L = c.last if c.last and not c.last.get("ended") else None
            left = L and sum(j not in c.named and (L["V"]["coin"], j) not in c.refusals for j in L["V"]["S"])
            if L and left < min(c.W.T, len(L["V"]["S"])) and c.keeps("end on refusals"):      # it takes a refusal or a name
                return "refused"
            early = L and c.early and c.net.rng.random() < c.early and c.timed()
            if early or not c.move():
                c.still = not early
                return None

    def timed(c):
        """True if the open list names a freed item, or runs while a showing on an ended list is held."""
        held = lambda: any(call in ("show", "sums", "places") and c.last["V"]["coin"] not in names and msg(j) is None for j in c.W.all if j not in c.named for call, msg, _, names in c.queue[j])
        return c.keeps("timer on freed items") and c.mixed or c.keeps("timer beside a held showing") and held()

    def fill(c, n):
        while min(len(c.stock[0]), len(c.stock[1])) < n or not c.stock[2]:
            got = c.land.batch(c.prep, n, n, 2)
            c.rec.update(got)
            for x, kind in zip(c.stock, ("attempt", "kit", "coin")):
                x.extend(a for a in got if a[1] == kind)

    def take(c, L, n):
        """Keeps the answer to message n of a list, if it has its form."""
        def back(j, out):
            V = L["V"]
            if out == "none":
                return
            want = {x: t[0] for x, t in c.W.terms(V, j, 0, n).items()}
            clear = out if n < 0 else out.get("clear") if type(out) is dict else None
            now = V["steps"][n]["now"] if n >= 0 else []
            size = 32 * len(V["S"]) + 8 * -(-1280 // len(c.W.lanes))
            ok = type(clear) is dict and clear.keys() == want.keys() and all(want[x].form(v) for x, v in clear.items())
            if ok and n >= 0:
                ok = sorted(out["body"]) == now and all(type(b) is bytes and len(b) == size for b in out["body"].values()) and set(out["tags"]) == set(now) | ({"ch"} if now else set())
            if not ok:
                return c.blame([j], "malformed")
            for x, v in clear.items():
                L["el"].setdefault(x, {})[j] = v
            L["got"][n, j] = out
            if L.get("ended") and not c.keeps("ended list") and c.misfit(L):
                L["ended"] = False
                c.dispute(L)
        return back

    def reply(c, L, names, R):
        """Values from the first 2f + 1 free senders, or "misfit" if points of free senders miss degree 2f."""
        if c.misfit(L):
            return "misfit"
        who = [j for j in L["el"].get(names[0], ()) if c.free(j)][:c.W.T]
        if len(who) < c.W.T:
            return None
        L["used"].update(who), L["read"].update((x, j) for x in names for j in who)
        return [R.at({j: L["el"][x][j] for j in who}, 0) for x in names]

    def misfit(c, L):
        for x, pts in L["el"].items() if c.keeps("misfit") else ():
            who = [j for j in pts if c.free(j) or (x, j) in L["read"] and c.keeps("read points stay")]
            if x[0] in ("coin", "mask") and len(who) > c.W.T and (x, tuple(who)) not in L["fits"]:
                R, base = RK if x[0] == "coin" else RP, {j: pts[j] for j in who[:c.W.T]}
                if any(R.at(base, j) != pts[j] for j in who[c.W.T:]):
                    L["used"].update(who)
                    return True
                L["fits"].add((x, tuple(who)))

    def sets(c, L, what, names):
        """Sets of 2f + 1 senders of all these elements that were not tried yet."""
        for B in combinations([j for j in L["el"].get(names[0], ()) if j not in c.named and all(j in L["el"].get(x, ()) for x in names)], c.W.T):
            if (what, B) not in L["tried"]:
                L["tried"].add((what, B))
                yield B

    def chain(c, L, n, l):
        """The chain value of l before the first body of step n, once it meets its tag."""
        V, W = L["V"], c.W
        st = V["steps"][n]
        i = st["now"][0]
        if (n, l) in L["ch"] or (n, l) not in L["got"]:
            return L["ch"].get((n, l))
        more = [("xp", n, l, t) for t in range(6)] if l in W.keepers(V) and (st["first"] or W.on("new xp")) else []
        before = None if st["first"] else c.under(L, i - 1, l, True)
        if before is None and not st["first"]:
            return None
        names = more + [("xi", l)] * st["first"]
        for B in c.sets(L, ("ch", n, l), names) if names else [()]:
            at = lambda R, x: R.at({j: L["el"][x][j] for j in B}, 0)
            ch = before or H("chain", V["d1"], l, at(RK, ("xi", l)) if W.on("xi in chain") else 0)
            ch = H(ch, [at(RP, x) for x in more]) if more else ch
            if tag(st["d"], i, l, "ch", ch) == L["got"][n, l]["tags"]["ch"]:
                L["ch"][n, l] = ch
                return ch

    def where(c, L, i): return next((n for n, st in enumerate(L["V"]["steps"]) if i in st["now"]), None)

    def under(c, L, i, l, after=False):
        """The chain value under which l sent body i, or the one after it."""
        n = c.where(L, i)
        ch = None if n is None else c.chain(L, n, l) if i == L["V"]["steps"][n]["now"][0] else c.under(L, i - 1, l, True)
        if ch is None or not after:
            return ch
        k = c.seed(L, i, l)
        return H(ch, k[1] if c.W.on("reject key in chain") else 0) if k and (k[0] == 0 or not c.W.on("reject key in chain")) else None

    def bodies(c, L, i):
        V, n = L["V"], c.where(L, i)
        for j in V["S"]:
            if (i, j) not in L["open"] and j not in c.named and n is not None:
                ch = c.under(L, i, j)
                if ch:
                    b = L["got"][n, j]["body"][i]
                    data, cut = xor(b, flow(len(b), "body", V["steps"][n]["d"], i, ch)), 32 * len(V["S"])
                    for l, v in zip(V["S"], unser(data[:cut], [0] * len(V["S"]))):
                        L["el"].setdefault(("seed", i, l), {})[j] = v
                    L["open"][i, j] = data[cut:]

    def seed(c, L, i, l):
        """(b, key) of l at position i, once a set of bodies gives a key that meets one of its tags."""
        V, n = L["V"], c.where(L, i)
        if (i, l) not in L["key"] and (n, l) in L["got"]:
            c.bodies(L, i)
            for B in c.sets(L, ("seed", i, l), [("seed", i, l)]):
                k = RK.at({j: L["el"]["seed", i, l][j] for j in B}, V["slot"][i])
                for b in (0, 1):
                    if tag(V["steps"][n]["d"], i, l, "k%d" % b, k) == L["got"][n, l]["tags"][i][b]:
                        L["key"][i, l] = b, k
                if (i, l) in L["key"]:
                    break
        return L["key"].get((i, l))

    def verdict(c, L, i):
        if c.misfit(L):
            return "misfit"
        shown = [c.seed(L, i, l) for l in L["V"]["S"] if l not in c.named]
        return next(([b] for b in (0, 1) if sum(k is not None and k[0] == b for k in shown) > (c.W.f if c.keeps("f + 1 owners") else 0)), None)

    def accept(c, L, i, l):
        """The accept key for a showing to l."""
        if not c.keeps("tested showing"):
            return RK.at(dict(list(L["el"]["seed", i, l].items())[:c.W.T]), L["V"]["slot"][i])
        k = c.seed(L, i, l)
        return k[1] if k and k[0] == 1 else None

    def showing(c, L, i, **more):
        """A message that shows j its accept key. It is held back until the key is there. Close takes its place after a refusal or a fresh start."""
        coin = L["V"]["coin"]

        def msg(j):
            if (coin, j) in c.refusals and c.keeps("refusal answered") or L["epoch"] < c.epoch:
                return "close"
            k = c.accept(L, i, j)
            return None if k is None else dict(coin=coin, i=i, key=k, **more)
        return msg

    def locked(c, L, i):
        """Z(j) of 2f + 1 free senders."""
        V, out = L["V"], {}
        if c.misfit(L):
            return "misfit"
        for j in V["S"]:
            k = c.seed(L, i, j) if c.free(j) else None
            if k and k[0] == 1 and (i, j) in L["open"]:
                z = L["open"][i, j]
                out[j] = np.frombuffer(xor(z, flow(len(z), "lock", V["steps"][c.where(L, i)]["d"], i, j, k[1])), np.int64) % Q
        return dict(list(out.items())[:c.W.T]) if len(out) >= c.W.T else None

    def finish(c, L, i, resp):
        V = L["V"]
        sig = c.W.K.finish(L["msg"], resp + c.rec[V["pos"][i][0]]["e"] + V["pick"][i][0], *V["pick"][i][1:4])
        return sig or (b"refused" if not c.keeps("Verify") else None)

    def lanes(c, zs):
        n = len(c.W.lanes)
        out = np.zeros(len(next(iter(zs.values()))) * n, np.int64)
        for t, at in enumerate(c.W.lanes):
            out[t::n] = sum(lagrange(j, tuple(zs), Q, at) * z % Q for j, z in zs.items()) % Q
        return out[:1280]

    def bare(c, L, i, call, size, **more):
        """(Z1) or (Z2): points of degree f, once 2f + 1 senders fit."""
        W, got, seen = c.W, {}, set()

        def back(j, out):
            if not (isinstance(out, np.ndarray) and out.shape == (size,) and 0 <= out.min() and out.max() < Q):
                return c.blame([j], "malformed")
            got[j] = out

        def test():
            if len(got) < W.f + 1 or len(got) in seen:
                return None
            seen.add(len(got))
            part, off = fit(got, W.f, W.T if c.keeps("fit of bare points") else W.f + 1)
            c.blame(off if part else [], call)
            return {j: got[j] for j in part} if part else None
        c.post(L["V"]["S"], call, c.showing(L, i, **more), back, L)
        c.post(L["V"]["S"] if not c.keeps("dismiss at the end") else (), "dismiss", dict(coin=L["V"]["coin"]), L=L)
        return c.wait(test)

    def release(c, L, i):
        """At b = 1: the signature, None after a miss, or a word."""
        W, V = c.W, L["V"]
        zs = c.wait(lambda: c.locked(L, i))
        if type(zs) is not dict:
            return zs or "stall"
        sig = c.finish(L, i, c.lanes(zs))
        if sig:
            L["show"] = lambda: c.post(V["S"], "show", c.showing(L, i), L=L)
            return sig
        seed, n = c.net.rng.bytes(32), len(W.lanes)
        pts = c.bare(L, i, "sums", 3 * n, seed=seed)
        if type(pts) is not dict:
            return pts or "stall"
        w, at = chi(V["steps"], i, seed), lambda j: sum(lagrange(l, tuple(pts), Q, j) * v % Q for l, v in pts.items()).reshape(3, n) % Q
        off = [j for j, z in zs.items() if any((w[t][:len(z)] * z % Q).sum() % Q != sum(int(at(j)[t][u]) * lagrange(W.lanes[u], W.lanes, Q, j) for u in range(n)) % Q for t in range(3))]
        c.blame(off, "response")
        if not off:
            return None
        pts = c.bare(L, i, "places", 1280)
        if type(pts) is not dict:
            return pts or "stall"
        out = np.zeros(1280, np.int64)
        for t, at in enumerate(W.lanes):
            out[t::n] = sum(lagrange(j, tuple(pts), Q, at) * v[t::n] % Q for j, v in pts.items()) % Q
        return c.finish(L, i, out)

    def dispute(c, L):
        """All senders of used points owe an account."""
        W, V = c.W, L["V"]
        who, dl = sorted(j for j in L["used"] if j not in c.named), H(sorted((x, sorted(p.items())) for x, p in L["el"].items()))
        c.owes.update(who), c.debt.update(dict.fromkeys(who, V["coin"]))
        c.log.append("dispute")
        c.post([j for j in V["S"] if j not in who], "close", dict(coin=V["coin"]), L=L)

        def back(j, out):
            try:
                sm = summary(W.kid, j, "dispute", W.statement(V, j, {x: p[j] for x, p in L["el"].items() if j in p}, dl), out["proof"])
            except (KeyError, TypeError, ValueError, IndexError):
                sm = None
            if sm is None or not c.net.valid(W.vk[j], out["sig"], H(sm)):
                return
            vals = {j: dict.fromkeys(sm[4], 0)}

            def value(l, v):
                vals[l] = v
                found = [decode(RINGS[x], {u: w[x] for u, w in vals.items()}, W.f) for x in sm[4]]
                if j in c.owes and (c.debt[j] == V["coin"] or not c.keeps("debt by list")) and all(p for p, _ in found):
                    false = any(RINGS[x].at(p, j) for x, (p, _) in zip(sm[4], found))
                    c.blame({u for _, off in found for u in off if u != j}, "value")
                    c.blame([j] * false, "account")
                    c.owes.discard(j)
            for l in W.all:
                if l != j and l not in c.named:
                    c.post([l], "values", dict(sm=sm, sig=out["sig"]), value)
        c.post(who, "dispute", dict(coin=V["coin"], dl=dl), back, L)

    def run(c, msg, width, size):
        """One list. Gives a signature, None if no position passes, or a word, which is "miss" after a miss."""
        W = c.W
        c.fill(size)
        owners = lambda: tuple(j for j in W.all if all(j in c.rec[x]["prep"] for x in c.stock[0][:size] + c.stock[1][:size] + c.stock[2][:1]))
        while len(set(owners()) - c.named) < W.T and c.keeps("size of S"):      # the items of the oldest batch are spent
            old = [x for y in c.stock for x in y if x[0] == min(z[0] for w in c.stock for z in w)]
            c.post(W.all, "spend", dict(names=old))
            c.stock = [[x for x in y if x not in old] for y in c.stock]
            c.fill(size)
        S_ = owners()
        c.slow = set(c.net.rng.choice(c.roam, W.f, False).tolist()) if c.roam else c.slow
        pos, coin = list(zip(c.stock[0][:size], c.stock[1][:size])), c.stock[2].pop(0)
        V = W.view(c.rec, S_, message_representative(W.K.pk, msg), coin, pos)
        c.mixed = any(x in c.listed for p in pos for x in p)
        c.listed.update(x for p in pos for x in p)
        L = c.last = dict(V=V, msg=msg, epoch=c.epoch, el={}, got={}, ch={}, key={}, open={}, used=set(), read=set(), fits=set(), tried=set())
        room = lambda j: len(c.books[j]) < W.cap or not c.keeps("List held at the cap")
        c.post(S_, "start", lambda j: dict(kid=W.kid, msg=msg, coin=coin, pos=pos) if room(j) else None, c.take(L, -1), L)
        i, out = 0, None
        while out is None and i < size:
            if c.where(L, i) is None:
                reply = c.wait(lambda: c.reply(L, [("mask", x) for x in V["last"]] or [("coin", 0), ("coin", 1)], RP if V["last"] else RK))
                count = min(width, size - V["at"])
                if type(reply) is not list:
                    out = reply or "stall"
                    break
                c.post(S_, "next", dict(coin=coin, count=count, reply=reply), c.take(L, len(V["steps"])), L)
                out = None if W.advance(V, reply, count) else "none"
                continue
            b = c.wait(lambda: c.verdict(L, i))
            out = (b or "stall") if type(b) is not list else c.release(L, i) or "miss" if b[0] else None
            i += out is None
        if out == "stall" and c.timed() and c.keeps("fresh start"):      # the timer has fired
            out, old = "fresh start", [x for x in c.stock[0] + c.stock[1] if x in c.listed]
            c.epoch, c.forced = c.epoch + c.keeps("close in place"), c.forced + c.still
            c.post(W.all, "spend", dict(names=old))
            c.stock[:2] = [[x for x in y if x not in old] for y in c.stock[:2]]
        c.mixed, kept = False, type(out) is bytes or out == "miss"
        if out in ("misfit", "none"):
            c.dispute(L)
        elif not kept:
            c.post(S_, "close", dict(coin=coin), L=L)
        gone = [[p[t] for n, p in enumerate(pos) if not kept or n <= i or t and n < V["at"]] for t in (0, 1)]
        show = L.get("show", lambda: None)
        show() if c.keeps("showing first") else None
        c.post(S_, "spend", dict(names=gone[0] + gone[1]), L=L)
        show() if not c.keeps("showing first") else None
        c.post(S_, "dismiss", dict(coin=coin), L=L)
        L["ended"] = True
        c.stock[:2] = [[x for x in c.stock[t] if x not in gone[t]] for t in (0, 1)]
        return out

    def sign(c, msg, who, width=2, size=5, tries=12):
        """Gives the signature, or None after a stall, an end on refusals or too many lists. The applications of who approve each list."""
        for _ in range(tries):
            c.land.approve(msg, who)
            out = c.run(msg, width, size)
            c.log.append(out if type(out) is str else "signed" if out else "no pass")
            if type(out) is bytes or out in ("stall", "refused"):
                return out if type(out) is bytes else None
