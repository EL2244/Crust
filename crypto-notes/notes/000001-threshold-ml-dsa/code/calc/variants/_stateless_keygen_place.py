"""Part B, repair, restarts and resharing for stateless_keygen_toy.py (Tables 2 and 3).

The check on products is ideal: it passes at a party on 2f tags if the replies are true and its seeds are those of the list. A proof has no body, only the tags and the signature of its prover.
Each request of part B carries the transcript of its view. A lying coordinator gets each signature on request, so its requests name no window W and draw no complaint.
"""
from _stateless_keygen import *


def start(n, kd0, x): return H("start", kd0, "key", x if n.has("view index") else None)


def shares(n, p, seeds, kd0, x, at, o1=None, o2=None):
    """The points at "at" of a, of the two products, and of what opens in step 9."""
    V, f, c = start(n, kd0, x), p["f"], n.count
    zero = lambda U: sum(pow(at, e, Q) * n.rand(p, seeds, at, c, "zero", U, e) % Q for e in range(1, f + 1))
    a, l = n.rand(p, seeds, at, c, "a", kd0, x if n.has("input index") else 0), n.rand(p, seeds, at, c, "mask", V)
    out = dict(a=a, l=l, one=(a * a - l + zero(V)) % Q, V=V)
    if o1 is not None:
        V = H(V, o1)
        m = n.rand(p, seeds, at, c, "mask", V)
        out.update(square=(l + o1) % Q, two=((l + o1) * a - m + zero(V)) % Q, V=V)
        if o2 is not None:
            out.update(open=np.concatenate([(m + o2) % Q, n.rand(p, seeds, at, 20, "v", kd0, x if n.has("rho index") else 0)]), V=H(V, o2))
    return out


def factors(n, o3, fill=False):
    """rho, the places of the trits and their two factors, or None at a void index."""
    c, k = o3[:n.count], 2 * sum(n.z)
    at = np.flatnonzero(c)[:k]
    if len(at) < k and not fill:
        return None
    at = at if len(at) == k else np.arange(k)
    u = power(power(c[at], 1862315) * 1898495 % Q, Q - 2)
    return (sum(int(v) * Q ** i for i, v in enumerate(o3[n.count:])) % 2 ** 256).to_bytes(32, "little"), at, u, -u * u % Q * 1898495 % Q


def secret(n, fac, w):
    tau = (fac[2] * w["a"][fac[1]] + fac[3] * w["square"][fac[1]]) % Q
    return (3 * tau[:sum(n.z)] + tau[sum(n.z):]) % Q


def ending(n, p, seeds, kd0, x, at, o, fill=False):
    """kd, rho and the share of s1, from the four replies."""
    fac, w = must(factors(n, o[2], fill), "void"), shares(n, p, seeds, kd0, x, at, o[0], o[1])
    return H("kd", kd0, H(H(w["V"], o[2]), o[3])), fac[0], secret(n, fac, w)[:n.z[0]]


def moved(kd0, delta, p): return H("kd", kd0, delta, p["rho"], p["t"])


class Place(Base):
    def x(s): return point(s.p, s.name)
    def cookie(s, kd0, x): return flow(32, "mac", s.F("cookie"), "void", kd0 if s.net.has("cookie list") else None, x if s.net.has("cookie index") else None)

    def enter(s, r):
        """The tests that steps 7, 9 and 10 share."""
        s.need(kind="old" not in s.p)
        L, kd0, held, seeds = s.holds(r["lst"], r["items"])
        x, v, c = r["x"], s.view, r.get("cookie")
        must(isinstance(x, int) and 0 <= x < 2 ** 32, "index")
        here = v and (v["L"] == L or not s.keeps("void list"))
        if not (x == 0 or here and (v["x"] == x or v["x"] == x - 1 and v["void"])):
            s.need(index=c is not None)
            s.need(cookie=c is None or c == s.cookie(kd0, x - 1))
        must(all(s.net.ranged(r[k], s.net.count) for k in ("o1", "o2") if k in r), "form")
        if not (v and (v["L"], v["x"]) == (L, x)):
            s.view = dict(L=L, x=x, void=False)
        return L, kd0, held, seeds, shares(s.net, s.p, seeds, kd0, x, s.x(), r.get("o1"), r.get("o2"))

    def passed(s, r):
        """Its own pass of the check, and Q commits, which it writes."""
        L, kd0, held, seeds, w = s.enter(r)
        n, true = s.net, s.net.truth(s.p, [h for h in r["lst"] if h["T"]])
        t = shares(n, s.p, true, kd0, r["x"], 0, r["o1"], r["o2"])
        s.need(check=sum(s.tagged(kd0, i, v, "ends", w["V"], r.get("W")) for i, v in r["ends"].items()) >= 2 * s.p["f"] and same(t["one"], r["o1"]) and same(t["two"], r["o2"]) and all(true[A] == k for A, k in seeds.items()))
        ok = s.counted(s.p, r["commits"], quorum(len(s.p["new"]), s.p["f"]), "commit", L)
        s.need(commits=ok)
        s.bind(L, r["lst"], held, r["commits"], ok)
        return kd0, seeds, w

    def take(s, kd0, own, o, on, rule=False):
        """A robust opening. With rule, the tests are those of Table 3 and have names. Vectors are kept by point, so one at the own point replaces the own vector."""
        n, p, f, who = s.net, s.p, s.p["f"], [i for i, _ in o["vectors"]]
        tests = dict(vectors_new=all(placed(p, i, ("new",)) for i in who), vectors_other=s.name not in who, vectors_distinct=len(set(who)) == len(who), vectors_count=len(who) == f)
        s.need(**tests) if rule else must(all(tests.values()), "vectors")
        must(all(placed(p, i, ("old", "new")) and n.ranged(v, len(own)) for i, v in o["vectors"]), "form")
        pts = list(({s.x(): own} | {point(p, i): v for i, v in o["vectors"]} | ({s.x(): own} if n.form == "own stays" else {})).items())
        good = [i for i, v in o["tags"] if placed(p, i, ("new",)) and s.tagged(kd0, i, v, *on, H(n.read(pts, point(p, i))))]
        enough = len(good if rule and not s.keeps("tags distinct") else set(good)) >= 2 * (p["fo"] if rule and not s.net.has("tags count") else f)
        s.need(tags=enough) if rule else must(enough, "tags")
        return n.read(pts, 0)

    def give(s, kd0, v, *on):
        v = s.lie.get(on[0], lambda v: v)(v)
        return dict(v=v, tags=s.tags(kd0, *on, H(v)))

    @step("r")
    def one(s, r): return s.lie.get("one", lambda v: v)(s.enter(r)[4]["one"])

    @step("r")
    def two(s, r): return s.lie.get("two", lambda v: v)(s.enter(r)[4]["two"])

    @step("r")
    def prove(s, r):
        _, kd0, _, _, w = s.enter(r)
        return s.lie.get("prove", lambda v: v)(s.tags(kd0, "proof", w["V"], r["W"]))

    @step("r")
    def vouch(s, r):
        _, kd0, _, _, w = s.enter(r)
        return s.lie.get("vouch", lambda v: v)(s.sign("proof", kd0, w["V"], r["W"]))

    @step("r")
    def ends(s, r):
        """Its tags, or a complaint on each other prover with neither a tag nor a signature."""
        _, kd0, _, _, w = s.enter(r)
        W = r.get("W")
        miss = [i for i in W or () if i != s.name and (s.lie.get("complains") or not s.tagged(kd0, i, r["proofs"].get(i), "proof", w["V"], W)) and not s.net.signed(s.p, i, r["signed"].get(i), "proof", kd0, w["V"], W)]
        return dict(complain=miss) if miss else s.tags(kd0, "ends", w["V"], W)

    @step("r")
    def cubes(s, r):
        kd0, _, w = s.passed(r)
        return s.give(kd0, w["open"], "cubes", w["V"])

    def cubed(s, r):
        kd0, seeds, w = s.passed(r)
        o3 = s.take(kd0, w["open"], r["o3"], ("cubes", w["V"]))
        void = factors(s.net, o3) is None if s.keeps("void formed") or "void" not in r else r["void"]
        return kd0, seeds, w, o3, void, factors(s.net, o3, True)

    @step("r")
    def key(s, r):
        kd0, _, w, o3, void, fac = s.cubed(r)
        out = {}
        if void:
            s.view["void"], out = True, dict(cookie=s.cookie(kd0, r["x"]))
        if void and s.keeps("void stops"):
            return out
        v = secret(s.net, fac, w)
        return out | s.give(kd0, (s.net.matrix(fac[0], v[:s.net.z[0]]) + v[s.net.z[0]:]) % Q, "t", H(w["V"], o3))

    def end(s, **fin):
        old = s.disk.get("final")
        s.need(one_kd=old is None or old["kd"] == fin["kd"])
        if s.keeps("write first") or not s.lie.get("crash"):
            s.disk.setdefault("final", fin)
            if old is None and "delta" in fin and s.keeps("show delta"):
                s.report(s.disk["leads"], given=s.given())
        return s.sign("final", *((fin["kd"],) if "delta" in fin else (fin["kd"], H(fin["rho"], fin["t"]))))

    @step("r")
    def final(s, r):
        kd0, seeds, w, o3, void, fac = s.cubed(r)
        must(not void or not s.keeps("void stops"), "void")
        v = secret(s.net, fac, w)
        t = s.take(kd0, (s.net.matrix(fac[0], v[:s.net.z[0]]) + v[s.net.z[0]:]) % Q, r["o4"], ("t", H(w["V"], o3)))
        o = [r["o1"], r["o2"], o3, t]
        kd, rho, share = ending(s.net, s.p, seeds, kd0, r["x"], s.x(), o, True)
        return s.end(kd=kd, rho=rho, t=t, share=share, o=o, x=r["x"] if s.net.has("final index") else 0)

    @step("lst", "items", "commits", "finals", "x?", "o?", "delta?", "kd?", "hp?")
    def repair(s, lst, items, commits, finals, x=None, o=None, delta=None, kd=None, hp=None):
        n, p = s.net, s.p
        L, kd0, held, seeds = s.holds(lst, items)
        move = "old" in p
        ok = s.counted(p, commits, quorum(len(p["new"]), p["f"]), "commit", L)
        s.need(repair_commits=ok)
        if move:
            must(n.ranged(delta, n.width), "form")
            fin = dict(kd=moved(kd0, delta, p), rho=p["rho"], t=p["t"], delta=delta, share=(s.mask(seeds, kd0) + delta) % n.p)
            on, rule = (fin["kd"] if s.keeps("delta formed") or kd is None else kd,), "delta"
        else:
            must(all(n.ranged(v, c) for v, c in zip(o, (n.count, n.count, n.count + 20, n.z[1]), strict=True)), "form")
            k, rho, share = ending(n, p, seeds, kd0, x, s.x(), o)
            fin = dict(kd=k, rho=rho, t=o[3], share=share, o=o, x=x)
            on, rule = (k, H(rho, o[3])) if s.keeps("replies formed") or kd is None else (kd, hp), "replies"
        count = (p["fo"] if move and not s.net.has("delta side") else p["f"]) + s.keeps(rule + " count")
        must(s.counted(p, finals, count, "final", *on, rule=rule), rule + " count")
        s.bind(L, lst, held, commits, ok)
        return s.end(**fin)

    def restart(s):
        """The memory is gone. It reads its writes back, and a write that fails counts as a loss. Digests of writes are not modelled."""
        s.forget()
        if "closed" in s.disk:
            return s.keeps("erase resumes") and s.wipe()
        c, fin = s.disk.get("commits"), s.disk.get("final")
        if fin and c:
            kd0 = H("kd0", s.pid, c["L"])
            seeds = s.net.seeds(s.p, [h for h in c["lst"] if h["T"]], c["held"], kd0, s.name[1])
            kd = moved(kd0, fin["delta"], s.p) if "delta" in fin else ending(s.net, s.p, seeds, kd0, fin["x"], s.x(), fin["o"], True)[0] if "o" in fin else fin["kd"]
            if kd != fin["kd"] and s.keeps("load kd"):
                s.lose()
            elif "delta" in fin:
                fin["share"] = (s.mask(seeds, kd0) + fin["delta"]) % s.net.p
        s.tell(s.disk.get("leads", ()))

    # Resharing, at an old party

    @step("p", "leads")
    def approve(s, p, leads):
        """Its caller's word on a resharing."""
        fin = must(s.disk.get("final"), "no key")
        s.fits(p)
        s.need(move_kd=p["kd"] == fin["kd"], move_key=same((p["rho"], p["t"]), (fin["rho"], fin["t"])), old_places=p["old"] == s.p["new"], old_f=p["fo"] == s.p["f"])
        must(any(k == s.vk for _, k in p["old"]), "own key")
        s.joined[H(p)] = s.net.purposes[H(p)] = p
        if s.keeps("old report"):
            s.report(leads, restart=True)
        return True

    @step("pid")
    def leave(s, pid): return s.keeps("leave") and bool(s.joined.pop(pid, None))      # its caller's word

    def picked(s, pid, rule):
        s.need(**{rule: pid in s.joined})
        p = s.net.purposes[pid]
        return p, ("old", 1 + [k for _, k in p["old"]].index(s.vk))

    def stored(s):
        c = must(s.disk.get("final") and s.disk["commits"], "no key")
        kd0 = H("kd0", s.pid, c["L"])
        return kd0, s.net.seeds(s.p, [h for h in c["lst"] if h["T"]], c["held"], kd0, s.name[1])

    @step("pid", "hello", "ek", "x?")
    def send(s, pid, hello, ek, x=None):
        n, (p, me) = s.net, s.picked(pid, "r1_joined")
        j, (kd0, seeds) = s.serves(p, me, hello, ek, "r1"), s.stored()
        y = point(p, j) if s.keeps("r1 point") or x is None else x
        fin = s.disk["final"]
        v = fin["share"]
        if not s.net.has("old version") and p["ver"] != s.p["ver"]:      # the share is rebuilt from the stored replies, under labels that read the version of the move
            v = ending(n, s.p, seeds, H(kd0, p["ver"]), fin["x"], s.x(), fin["o"])[2]
        for e in range(1, (p["f"] if s.net.has("masks count") else s.p["f"]) + 1):
            r = n.rand(s.p, seeds, s.x(), n.width, "move", kd0, pid if s.net.has("masks purpose") else None, p["ver"] if s.net.has("masks version") else s.ver, e if s.net.has("masks e") else 1)
            v = (v + pow(y, e, n.p) * (r if s.net.has("masks wide") else r[[0] * n.width])) % n.p
        it = s.item(pid, me, j, ek, s.lie.get("send", lambda j, v: v)(j, v), "move" if s.net.has("pad kind") else "deal", coins=n.has("coins name"), pad=n.has("pad name"))
        return dict(i=me, item=it, sig=s.sign("move", H(it), p=p, name=me))

    @step("pid", "kd", "finals")
    def erase(s, pid, kd, finals):
        p, _ = s.picked(pid, "erase_joined")
        count = 2 * p["f"] + 1 if s.keeps("erase count") else p["f"] + 1
        if s.keeps("erase same"):
            must(s.counted(p, [(i, v) for i, _, v in finals], count, "final", kd, rule="erase"), "erase count")
        else:
            must(len({i for i, k, v in finals if s.net.signed(p, i, v, "final", k)}) >= count, "erase count")
        s.disk["closed"] = True
        if s.lie.get("cut"):      # a restart cuts the erasure after these writes went
            [s.disk.pop(w, None) for w in ("final", "commits", "mark")]
            return s.restart()
        return s.wipe()

    def wipe(s):
        keep = {k: s.disk[k] for k, r in (("sigma", "erase seed"), ("sk", "erase identity" if s.lie.get("word", True) else None), ("commits", "erase writes"), ("d", None), ("leads", None)) if k in s.disk and (not r or not s.keeps(r))}
        for d in [s.disk] if s.keeps("erase own") else s.machine.values():
            [d.pop(k) for k in list(d) if d is s.disk or k != "sk"]
        s.disk.update(keep, closed=True, parts={}, lost=True)
        s.forget()
        return True

    # Resharing, at a new party

    def mask(s, seeds, kd0):
        r = s.net.rand(s.p, seeds, s.x(), s.net.width, "share", kd0)
        return r if s.net.has("share wide") else r[[0] * s.net.width]

    @step()
    def given(s):
        fin = must(s.keeps("give delta") and s.disk.get("final") or s.corrupt and s.disk.get("final"), "no step")
        d = s.lie.get("given", lambda v: v)(fin["delta"])
        return dict(commits=s.shown("commits", "sigs"), delta=d, sig=s.sign("final", moved(H("kd0", s.pid, s.bound()), d, s.p)))

    def valued(s, items):
        """Its value of R1. Where it may complain, it shows its seed for each sender off the polynomial through the first f + 1 points, or in the other form off 2f + 1 points that fit."""
        n, p, got = s.net, s.p, []
        for m in items:
            i, it = m["i"], m["item"]
            if placed(p, i, ("old",) if s.net.has("r1 old") else ("old", "new")) and i != s.name and it["j"] == s.name and it["hk"] == H(n.public(s.seed(i))) and \
                    (n.signed(p, i, m["sig"], "move", H(it), sides=("old", "new")) or not s.net.has("r1 signed")):
                v = n.unseal(n.decaps(s.seed(i), it["ct"]), it["box"], s.pid, i, s.name if n.has("pad name") else None, it["hk"], "move" if s.net.has("pad kind") else "deal")
                got += [(i, v)] if n.ranged(v, n.width) else []
        if s.net.has("r1 distinct"):
            got = list(dict(got[::-1]).items())[::-1]
        f = p["fo"]
        count, degree = 2 * (f if s.net.has("r1 count") else p["f"]) + 1, f if s.net.has("r1 degree") else p["f"]
        pts = [(point(p, i), v) for i, v in got]
        S = n.fit(pts, count, max(degree, f))
        base = S if n.form == "after a fit" else pts
        if not s.keeps("no complaint") and base and len(base) > f + 1:
            n.show([s.seed(i) for i, v in got if not same(n.read(base[:f + 1], point(p, i)), v)])
        return s.value if S is None else n.read(S[:max(degree, f) + 1], 0)

    def moving(s, r):
        must("old" in s.p, "kind")
        L, kd0, held, seeds = s.holds(r["lst"], r["items"])
        p = s.p
        ok = s.counted(p, r["commits"], quorum(len(p["new"]), p["f"]) if s.net.has("r2 quorum") else quorum(len(p["old"]), p["fo"]), "commit", L, rule="r2")
        s.need(r2_commits=ok)
        s.value = s.valued(r["moves"])
        fin = s.disk.get("final")
        v = fin["share"] if fin and not s.net.has("r2 value") else s.value
        must(v is not None, "lacks")
        s.bind(L, r["lst"], held, r["commits"], ok)
        return kd0, s.mask(seeds, kd0), v

    def on(s, kd0): return ("delta", kd0 if s.net.has("tag view") else None)

    @step("r")
    def offset(s, r):
        kd0, m, v = s.moving(r)
        return s.give(kd0, (v - m) % s.net.p, *s.on(kd0))

    @step("r")
    def settle(s, r):
        kd0, m, v = s.moving(r)
        d = s.take(kd0, (v - m) % s.net.p, r["o"], s.on(kd0), True)
        return s.end(kd=moved(kd0, d, s.p), rho=s.p["rho"], t=s.p["t"], delta=d, share=(m + d) % s.net.p)
