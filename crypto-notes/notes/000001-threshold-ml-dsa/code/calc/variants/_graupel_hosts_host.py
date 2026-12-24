"""A host of Graupel with the tests of Table A of proofs/graupel-keygen.md. Tests that the code of the design makes, and that no row plays, refuse under the name base."""
from _graupel_hosts_world import *


def base(t):
    if not t:
        raise Refused("base")


class Host(Party):
    def __init__(s, w, name, vk, corrupt=False, chan=None):
        super().__init__(w, name, corrupt)
        s.disk, s.vk = Disk(s.gone("true erasure")), vk
        sk, s.lvk = w.pair("sig")
        s.disk.write(("lasting",), sk)
        if s.gone("channel secret"):
            s.disk.write(("channel",), chan)
        w.hosts.append(s)
        s.clear(), s.boot()

    def gone(s, rule):
        """A rule on how a value is formed or kept, which corrupt hosts follow too."""
        s.net.met.add(rule)
        return rule in s.net.drop

    def clear(s): s.up, s.leaves, s.runs, s.batches, s.yes, s.left, s.soft, s.links = False, [], {}, {}, set(), set(), {}, {}
    def memory(s): return [s.runs, s.batches]
    def put(s, a, v, rule): s.soft.__setitem__(a, v) if s.gone(rule) else s.disk.write(a, v)
    def get(s, a): return s.soft.get(a) or s.disk.read(a)
    def has(s, a): return a in s.soft or s.disk.stands(a)

    def boot(s):
        s.clear()
        s.life, s.count = s.fresh() if not s.gone("start value") else b"life", 0
        s.net.show(s.life)
        try:
            if s.gone("leaves die"):
                s.leaves = s.disk.read(("leaves",)) or []
            if s.keeps("lower file at a start"):
                for a in s.disk.all("file"):
                    f, top = s.disk.read(a), s.held(a[1])
                    if f and top and f["report"]["order"] < top["report"]["order"]:
                        s.disk.drop(a)
            if s.keeps("repeat at start"):
                for key in {a[1] for a in s.disk.all("file")}:
                    s.sweep(key)
            s.up = True
        except Crash:
            s.clear()

    # the state of places
    def place(s, p): return s.disk.read(("place", p))
    def keys(s, p): return s.disk.read(("keys", (s.place(p) or {}).get("ek")))
    def stands(s, p):
        if s.keeps("share beside tags") and (s.disk.stands(("tags", p)) or s.disk.stands(("mark", p))) and not s.disk.stands(("share", p)):
            return True
        return s.disk.stands(("share", p)) if s.keeps("damaged stands") else s.disk.read(("share", p)) is not None

    def noted(s, p): return s.has(("note", p)) if s.keeps("failed note") else s.get(("note", p)) is not None
    def files(s, key): return [a for a in s.disk.all("file") if a[1] == key]
    def held(s, key): return max((f for f in map(s.disk.read, s.files(key)) if f), key=lambda f: f["report"]["order"], default=None)
    def bound(s, p): return s.get(("bind", s.place(p)["ek"]))
    def at(s, ek): return [p for _, p in s.disk.all("place") if s.place(p)["ek"] == ek]
    def table_at(s, key): return ("table", key[1]) if not s.gone("table by hash") else ("table", "one")

    def above(s, key, order):
        """A file of this key bars this order. A file that fails bars all."""
        f = s.held(key)
        return f["report"]["order"] > order if f else bool(s.files(key)) and s.keeps("failed file")

    def share(s, p, rule="base"):
        r = s.disk.read(("share", p), rule == "base" or s.keeps(rule))
        if r is None:
            raise Refused(rule)
        return r

    def table(s, gk):
        t = s.disk.read(s.table_at(key_of(gk)))
        base(t and H(t) == gk["th"])
        return t

    def end(s, p, but=None, kind=None): s.runs = {r: v for r, v in s.runs.items() if v["p"] != p or r == but or kind and v["kind"] != kind}

    def timer(s):
        """The timers of Table A fire: all runs end, and each place with no share is given up."""
        s.runs = {}
        for _, ek in s.disk.all("keys"):
            try:
                s.w_give_up(ek)
            except Refused:
                pass

    # words of the operator
    @act("life", "count", "verb", "args", "sig")
    def word(s, life, count, verb, args, sig):
        s.need(sender=s.net.valid(s.vk, sig, "word", life, count, verb, args), start_value=life == s.life, count=count > s.count)
        s.count = count
        return getattr(s, "w_" + verb)(**args)

    def w_draw(s, kind, key, order):
        s.need(file_at_draw=lambda: not (key and s.above(key, order)))
        dk, ek = s.net.pair("kem")
        if s.gone("fresh keys"):
            dk = s.net.F(s.disk.read(("lasting",)), "kem", ek)
            ek = flow(32, "kem", dk)
            s.net.sks[ek] = dk
        if s.corrupt:
            s.net.tell(dk)
        s.put(("bind", ek), dict(kind=kind, key=key if s.keeps("bind at draw") else None, order=order), "binding durable")
        s.disk.write(("keys", ek), dict(dk=dk, hk=s.fresh()))
        return dict(ek=ek)

    def enter(s, d, j, kind, key=None):
        """The place at a line whose key the host drew."""
        base(1 <= j <= len(d["keys"]) and 0 <= d["order"] <= TOP and 2 <= d["T"] <= len(d["keys"]) and len(set(d["keys"])) == len(d["keys"]))
        ek, p = d["keys"][j - 1], (com(d), j)
        b = s.get(("bind", ek))
        base(s.disk.read(("keys", ek)) and b)
        late = b["key"] is None and b["kind"] == "move" and not s.keeps("bind at draw")      # only with no binding at the draw does a telling write the key
        s.need(one_committee=s.at(ek) in ([], [p]), kind_at_tell=b["kind"] == kind, order_at_tell=b["order"] == d["order"], key_at_tell=key is None or b["key"] == key or late)
        if key and (late or b["key"] and not s.keeps("binding stays")):
            s.put(("bind", ek), dict(b, key=key), "binding durable")
        if not s.disk.stands(("place", p)):
            s.disk.write(("place", p), dict(ek=ek, d=d))
        if kind != "deal":
            s.disk.write(("told", p), True)
        return p

    def leave(s, p, kind, fields):
        s.leaves.append(dict(p=p, kind=kind, fields=fields))
        if s.gone("leaves die"):
            s.disk.write(("leaves",), s.leaves)
        return dict(told=True)

    def w_keygen(s, d, j): return s.leave(s.enter(d, j, "keygen"), "keygen", d)

    def w_request(s, gk, old, new, S, side, j):
        fields = dict(gk=gk, old=old, new=new, S=S)
        if side == "old":
            base(s.share((com(old), j))["gk"] == gk)
            return s.leave((com(old), j), "old", fields)
        return s.leave(s.enter(new, j, "move", key_of(gk)), "new", fields)

    def w_link(s, d, j, dealer):
        p = s.enter(d, j, "deal")
        ct, lk = s.net.encaps(dealer, s.fresh())
        s.disk.write(("link", p), dict(dealer=dealer, lk=lk))
        return dict(ct=ct, j=p[1])

    def w_approve(s, com, key, j, S, msg):
        base(kid(s.share((com, j))["gk"]) == key)
        s.yes.add(((com, j), key, tuple(S), msg))

    def w_give_up(s, ek):
        s.need(no_share_at_give_up=not any(s.stands(p) for p in s.at(ek)))
        for p in s.at(ek):
            if s.keeps("give up ends runs"):
                s.end(p)
            s.leaves, s.yes = [x for x in s.leaves if x["p"] != p], {y for y in s.yes if y[0] != p}
            s.disk.wipe(("link", p))
            if s.keeps("give up erases tags"):
                s.disk.wipe(("tags", p))
        if s.keeps("give up erases keys"):
            s.disk.wipe(("keys", ek))
        return dict(done=True)

    def w_retire(s):
        s.need(retire_empty=not s.disk.all("keys") + s.disk.all("link") + s.disk.all("tags") + s.disk.all("share"))
        s.clear()
        s.disk.d.clear()
        return dict(done=True)

    def w_tell(s):
        eks = {a[1] for a in s.disk.all("keys") + s.disk.all("bind")} | {s.place(p)["ek"] for _, p in s.disk.all("place")}
        some = lambda kind, ek: any(s.has((kind, p)) for p in s.at(ek))
        return dict(places={ek: dict(keys=s.disk.stands(("keys", ek)), link=some("link", ek), share=any(s.stands(p) for p in s.at(ek)), noted=some("note", ek), key=s.key_order(ek)[0]) for ek in eks},
                    files={a[1]: s.held(a[1]) for a in s.disk.all("file")})

    def w_file(s, file): return s.taken(file, True)

    def w_report(s, p):
        p = tuple(p)
        r = s.share(p)
        made = (s.bound(p) or {}).get("kind") == "keygen" if s.keeps("origin by kind") else r["origin"] == ZERO and r["gk"]["handle"] != r["gk"]["th"]
        return dict(gk=r["gk"], com=p[0], j=p[1], how="generated" if made or not s.keeps("formed origin") else "other")

    # runs
    def begin(s, p, kind, fields):
        """Admission. The request names a place, and all fields come from the leave."""
        mine = [x for x in s.leaves if x["p"] == p and x["kind"] == kind and (kind == "keygen" or x["fields"] == fields)]
        s.need(leave=bool(mine))
        k = s.keys(p)
        base(k)
        if kind != "old":
            key, b = None if kind == "keygen" else key_of(fields["gk"]), s.bound(p)
            base(b)
            s.need(no_share_at_start=not s.stands(p), bound_at_start=b["key"] == key, noted_at_start=lambda: kind == "new" or not s.noted(p))
        return dict(k, leave=mine[:1]), s.fresh()

    def greet(s, p, kind, ks, secret, fresh, me, peers, task, **state):
        if ks["leave"] and s.keeps("leave spent"):
            s.leaves.remove(ks["leave"][0])
            if s.gone("leaves die"):
                s.disk.write(("leaves",), s.leaves)
        nonce, caps, out = s.net.both(secret, fresh, "nonce", task), {}, {}
        for j, ek in peers.items():
            caps[j], out[j] = s.net.encaps(ek, s.net.both(secret, fresh, "capsule", task, j))
        run = H(nonce)
        s.runs[run] = dict(state, p=p, kind=kind, at=1, dk=ks["dk"], hk=ks["hk"], secret=secret, fresh=fresh, me=me, task=task, nonce=nonce, out=out, caps=caps)
        s.net.runs.setdefault(s.name, []).append(run)
        return dict(run=run, nonce=nonce, caps=caps)

    def live(s, run, at):
        r = s.runs.get(run)
        base(r and r["at"] == at)
        r["at"] += 1
        return r

    def check(s, run, t, rule="base"):
        """A failed test inside a run ends it."""
        if not t:
            s.runs.pop(run, None)
            raise Refused(rule)

    def pairs(s, r, nonces, caps):
        s.check(H(r["nonce"]), nonces.get(r["me"]) == r["nonce"] and set(caps) == set(r["out"]))
        r["id"], r["k"] = H(r["task"], nonces), dict(r.get("k", {}))
        for j, ct in caps.items():
            a, b = (r["out"][j], s.net.decaps(r["dk"], ct)) if r["me"] < j else (s.net.decaps(r["dk"], ct), r["out"][j])
            r["k"][j] = s.net.both(a, b, "pair", r["task"], sorted([ct, r["caps"][j]]))
        r.pop("out")

    def tag(s, k, run, name, a, view): return s.net.F(k, "echo", run, name, a, view)
    def tags_out(s, r, name, to, view): return {j: s.tag(r["k"][j], r["id"], name, r["me"], view) for j in to if j != r["me"]}
    def tags_in(s, r, name, of, view, tags): s.check(H(r["nonce"]), all(tags.get(j) == s.tag(r["k"][j], r["id"], name, j, view) for j in of if j != r["me"]))

    def deal(s, r, value, T, streamed, rest, x):
        pts = {0: value, **{x(j): s.net.stream(r["k"][j], 1, "point", r["id"], r["me"], j)[0] for j in streamed}}
        return pts, {j: at(pts, x(j)) + s.net.stream(r["k"][j], 1, "pad", r["id"], r["me"], j)[0] for j in rest}

    def point(s, r, j, streamed, sent): return s.net.stream(r["k"][j], 1, "point", r["id"], j, r["me"])[0] if streamed else sent - s.net.stream(r["k"][j], 1, "pad", r["id"], j, r["me"])[0]

    @act("com", "j")
    def kg_start(s, com, j):
        p = (com, j)
        k, fresh = s.begin(p, "keygen", None)
        d = s.place(p)["d"]
        return s.greet(p, "keygen", k, k["hk"], fresh, j, {i: ek for i, ek in enumerate(d["keys"], 1) if i != j}, H("keygen", com), d=d)

    @act("run", "nonces", "caps")
    def kg_mask(s, run, nonces, caps):
        r = s.live(run, 1)
        s.pairs(r, nonces, caps)
        r["a"] = s.net.stream(s.net.both(r["hk"], r.pop("fresh"), "early", r["id"]), 1, "mask")[0] if r["me"] <= r["d"]["T"] else Lin(0)
        s.net.mask(r["id"], r["d"], r["me"], r["a"])
        return dict(sid=r["id"])

    @act("run", "o", "pk", "table")
    def kg_upload(s, run, o, pk, table):
        r = s.live(run, 2)
        p, T, N = r["p"], r["d"]["T"], len(r["d"]["keys"])
        s.check(run, not (s.keeps("note test") and s.noted(p)), "note test")
        s.put(("note", p), r["id"], "note durable")
        if s.keeps("note ends others"):
            s.end(p, run, "keygen")
        r.update(o=o, pk=pk, table=table)
        after = lambda j: [(j + t - 1) % N + 1 for t in range(1, T)]
        r["after"] = {j: after(j) for j in range(1, T + 1)}
        if r["me"] > T:
            return dict(points={})
        pts, out = s.deal(r, r.pop("a"), T, after(r["me"]), [j for j in range(1, N + 1) if j != r["me"] and j not in after(r["me"])], lambda j: j)
        r["own"] = at(pts, r["me"])
        return dict(points=out)

    @act("run", "points")
    def kg_echo(s, run, points):
        r = s.live(run, 3)
        me = r["me"]
        s.check(run, set(points) == {j for j, a in r["after"].items() if j != me and me not in a})
        r["point"] = r["o"] + r.pop("own", Lin(0)) + sum((s.point(r, j, me in a, points.get(j)) for j, a in r["after"].items() if j != me), Lin(0))
        r["view"] = H(r["id"], r["o"], r["pk"], r["table"])
        s.net.listed(r["id"], me, r["point"])
        return dict(tags=s.tags_out(r, "last", r["k"], r["view"]))

    @act("run", "tags")
    def kg_store(s, run, tags):
        r = s.live(run, 4)
        s.tags_in(r, "last", r["k"], r["view"], tags)
        s.check(run, s.net.fits(r["id"], r["d"], r["pk"], r["table"]))
        gk = dict(handle=H("handle", r["view"]), T=r["d"]["T"], N=len(r["d"]["keys"]), pk=r["pk"], th=H(r["table"]))
        return s.store(run, r, gk, r["me"], r["k"], ZERO, kid(gk))

    @act("side", "j", "gk", "old", "new", "S", "table?")
    def rs_start(s, side, j, gk, old, new, S, table=None):
        p = (com(old if side == "old" else new), j)
        base(s.place(p))
        k, fresh = s.begin(p, side, dict(gk=gk, old=old, new=new, S=S))
        base(gk["T"] == old["T"] <= len(S) and gk["N"] == len(old["keys"]) and rising(S) and 1 <= S[0] and S[-1] <= gk["N"] and new["order"] > old["order"])
        base(len(set(old["keys"] + new["keys"])) == len(old["keys"] + new["keys"]) and 2 <= new["T"] <= len(new["keys"]))
        s.need(file_at_start=lambda: not s.above(key_of(gk), new["order"]), file_above_the_source=lambda: not s.above(key_of(gk), old["order"]))
        task, fresh_ = H("task", kid(gk), com(old), com(new), S), {128 + i: ek for i, ek in enumerate(new["keys"], 1)}
        if side == "old":
            rec = s.share(p)
            base(rec["gk"] == gk and rec["com"] == com(old) and j in S)
            return s.greet(p, side, k, rec["ck"], fresh, j, fresh_, task, rec=rec, S=S, d=new, k={i: rec["k"][i] for i in S if i != j})
        base(table is not None and H(table) == gk["th"])
        peers = {i: ek for i, ek in {**{i: old["keys"][i - 1] for i in S}, **fresh_}.items() if i != 128 + j}
        return s.greet(p, side, k, k["hk"], fresh, 128 + j, peers, task, gk=gk, S=S, d=new, table=table)

    @act("run", "nonces", "caps")
    def rs_join(s, run, nonces, caps):
        r = s.live(run, 1)
        s.pairs(r, nonces, caps)
        s.check(run, set(nonces) == set(r["S"]) | {128 + i for i in range(1, len(r["d"]["keys"]) + 1)})
        return dict(tags=s.tags_out(r, "joined", r["S"], r["id"]))

    @act("run", "tags")
    def rs_deal(s, run, tags):
        r = s.live(run, 2)
        s.check(run, r["kind"] == "old")
        s.tags_in(r, "joined", r["k"], r["id"], tags)
        T, new = r["d"]["T"], [128 + i for i in range(1, len(r["d"]["keys"]) + 1)]
        _, out = s.deal(r, r["rec"]["point"] * weight(r["me"], r["S"]), T, new[:T - 1], new[T - 1:], lambda j: j - 128)
        del s.runs[run]
        return dict(tags=s.tags_out(r, "dealt", new, r["id"]), points=out)

    @act("run", "tags", "points")
    def rs_add(s, run, tags, points):
        r = s.live(run, 2)
        s.check(run, r["kind"] == "new")
        s.tags_in(r, "dealt", r["S"], r["id"], tags)
        streamed = r["me"] - 128 < r["d"]["T"]
        s.check(run, set(points) == (set() if streamed else set(r["S"])))
        r["point"] = sum((s.point(r, j, streamed, points.get(j)) for j in r["S"]), Lin(0))
        r["k"] = {j: k for j, k in r["k"].items() if j > 128}
        r.pop("fresh")
        s.net.listed(r["id"], r["me"] - 128, r["point"])
        return dict(tags=s.tags_out(r, "weights", r["k"], r["id"]))

    @act("run", "tags")
    def rs_store(s, run, tags):
        r = s.live(run, 3)
        s.tags_in(r, "weights", r["k"], r["id"], tags)
        s.check(run, s.net.fits(r["id"], r["d"], r["gk"]["pk"], r["table"]))
        gk = dict(r["gk"], handle=H("handle", r["id"]), T=r["d"]["T"], N=len(r["d"]["keys"]))
        return s.store(run, r, gk, r["me"] - 128, {j - 128: k for j, k in r["k"].items()}, r["gk"]["handle"], gk["handle"])

    # writes
    def write(s, p, rec, tags, table):
        key, a = key_of(rec["gk"]), s.table_at(key_of(rec["gk"]))
        keep = lambda: s.keeps("table kept") and s.disk.read(a) == table or s.disk.write(a, table)
        if not s.gone("table first"):
            keep()
        b, ek = s.bound(p), s.place(p)["ek"]
        base(b)
        bind = lambda: b["key"] or s.put(("bind", ek), dict(b, key=key), "binding durable")
        s.need(no_share_at_write=not s.stands(p), bound_at_write=b["key"] in (None, key), file_at_write=lambda: not s.above(key, rec["order"]), keys_at_write=lambda: bool(s.keys(p)))
        first = s.keeps("bind first")
        if first:
            bind()
        if tags:
            s.disk.write(("tags", p), tags)
        s.disk.write(("share", p), rec)
        s.net.wrote.add((s.name, kid(rec["gk"])))
        if not first:
            bind()
        if s.gone("table first"):
            keep()

    def store(s, run, r, gk, me, k, origin, view):
        p = r["p"]
        k = {j: s.net.F(x, "stored", r["id"]) for j, x in k.items()}
        rec = dict(gk=gk, j=me, point=r["point"], k=k, ck=s.net.F(r["hk"], "coin key", gk["handle"]), order=r["d"]["order"], com=p[0], origin=origin, mark=0)
        tags = dict(handle=gk["handle"], j=me, sent={j: s.tag(x, view, "stored", me, view) for j, x in k.items()}, due={j: s.tag(x, view, "stored", j, view) for j, x in k.items()})
        del s.runs[run]
        if not s.keeps("write first") and not s.corrupt:
            s.net.early[view, me] = s.net.show(tags["sent"])
        s.write(p, rec, tags, r["table"])
        if s.keeps("end others"):
            s.end(p)
            s.leaves = [x for x in s.leaves if x["p"] != p]
        s.left.add(p)
        return dict(gk=gk, tags=tags["sent"])

    @act("com", "j", "from_", "box", "tag")
    def dealt(s, com, j, from_, box, tag):
        """A record from a dealer, under a pad and a tag of the key of its link."""
        p = (com, j)
        link = s.disk.read(("link", p))
        if not s.keeps("place of the link"):
            link = next((x for x in map(s.disk.read, s.disk.all("link")) if x and x["dealer"] == from_), link)
        base(s.place(p))
        s.need(kind_at_a_record=(s.bound(p) or {}).get("kind") == "deal", untold_at_a_record=not s.disk.stands(("told", p)))
        named = bool(link) and from_ == link["dealer"] and tag == s.net.F(link["lk"], "tag", box)
        s.need(named_dealer=named)
        rec, d = dict(box["rec"]), s.place(p)["d"]
        if named:
            rec.update(point=rec["point"] - s.net.stream(link["lk"], 1, "pad")[0], ck=xor(rec["ck"], s.net.F(link["lk"], "ck")), k={i: xor(x, s.net.F(link["lk"], "k", i)) for i, x in rec["k"].items()})
        gk = rec["gk"]
        base(H(box["table"]) == gk["th"] and rec["j"] == j and rec["com"] == com and (gk["T"], gk["N"], rec["order"]) == (d["T"], len(d["keys"]), d["order"]))
        s.need(dealt_fields=gk["handle"] == gk["th"] and rec["order"] == 0 and rec["origin"] == ZERO)
        s.write(p, rec, None, box["table"])
        return dict(stored=s.net.F(link["lk"], "stored", kid(gk)) if named else b"")

    @act("table")
    def copy(s, table):
        """A table that is missing or fails is written again, under the hash that the host forms."""
        key = next((k for k, _ in map(s.key_order, s.eks()) if k and k[1] == H(table)), None)
        base(key and s.disk.read(s.table_at(key)) is None)
        s.disk.write(s.table_at(key), table)
        return dict(done=True)

    # tags, marks and signing
    def tags_of(s, p, rule):
        rec, t = s.share(p, rule), s.disk.read(("tags", p))
        base(t and (t["handle"], t["j"]) == (rec["gk"]["handle"], rec["j"]))
        return rec, t

    @act("com", "j")
    def send_tags(s, com, j):
        rec, t = s.tags_of((com, j), "whole at send")
        s.left.add((com, j))
        return dict(tags=t["sent"], **({} if s.keeps("sent only") or s.corrupt else dict(due=t["due"])))

    def mark_at(s, p, rec): return ("mark", p) if not s.gone("mark of place") else ("mark", rec["gk"]["pk"])

    def mark_of(s, p, rec):
        place = () if s.gone("mark of place") else (p,)
        return H("mark", *place) if s.gone("mark of record") else s.net.F(rec["ck"], "mark", kid(rec["gk"]), *place)

    @act("com", "j", "tags")
    def mark(s, com, j, tags):
        p = (com, j)
        rec, t = s.tags_of(p, "whole at mark")
        old = [a for a in s.disk.all("count") if a[1] == p]
        n = [x for x in map(s.disk.read, old) if x]
        beside = not s.gone("count beside")
        s.disk.write(("count", p, s.fresh(8) if beside else b""), max(n, default=0) + 1)
        [s.disk.drop(a) for a in old if beside]
        s.need(own_tags_first=p in s.left, all_tags=tags == t["due"])
        base(all(t["due"].get(i) == x for i, x in tags.items()))
        if s.keeps("mark apart") or s.corrupt:
            s.disk.write(s.mark_at(p, rec), s.mark_of(p, rec))
        else:
            s.disk.write(("share", p), dict(rec, mark=1))
        return dict(marked=True)

    def marked(s, p, rec): return rec["mark"] == 1 or s.disk.read(s.mark_at(p, rec)) == s.mark_of(p, rec)

    @act("com", "j", "S", "nonce")
    def batch(s, com, j, S, nonce):
        rec = s.share((com, j))
        base(rising(S) and len(S) >= rec["gk"]["T"] and 1 <= S[0] and j in S and S[-1] <= rec["gk"]["N"])
        bid = H(kid(rec["gk"]), S, nonce)
        table = s.table(rec["gk"])
        s.batches[bid, j] = dict(p=(com, j), rec=rec, S=S, table=table)
        return dict(bid=bid)

    @act("bid", "j", "msg?", "report?", "form_?")
    def r1(s, bid, j, msg=None, report=None, form_=None):
        b = s.batches.get((bid, j))
        base(b)
        rec = b["rec"]
        if msg is not None:
            base(s.corrupt or (b["p"], kid(rec["gk"]), tuple(b["S"]), msg) in s.yes)
            m = b"\x00" + msg if s.keeps("no outside form") or form_ is None else msg
        else:
            s.need(mark_at_R1=lambda: s.marked(b["p"], rec))
            own = dict(order=rec["order"], com=rec["com"], gk=rec["gk"], origin=rec["origin"])
            m = form(own if s.keeps("formed report") or report is None else report)
        s.net.release(bid, j, rec["point"], b["table"], m)
        return dict(sent=True)

    # key files
    @act("file")
    def take(s, file): return s.taken(file, False)

    @act("key")
    def show(s, key): return s.held(tuple(key))

    def same(s, a, b): return a == b or bool(a) and a[0] == b[0] and not s.keeps("table in key")

    def eks(s): return sorted({a[1] for a in s.disk.all("bind")} | {a[1] for a in s.soft if a[0] == "bind"})

    def key_order(s, ek):
        """The key and order of a place, from its binding or, if this fails, from its share."""
        b = s.get(("bind", ek))
        r = None if b else next((r for r in (s.disk.read(("share", p)) for p in s.at(ek)) if r and s.keeps("key from a share")), None)
        return (b["key"], b["order"]) if b else (key_of(r["gk"]), r["order"]) if r else (None, 0)

    def taken(s, file, told):
        base({"report", "sig"} <= set(file) <= {"report", "sig", "order"} and 0 <= file["report"]["order"] <= TOP)
        key = key_of(file["report"]["gk"])
        old = s.held(key)
        s.need(known_key=any(s.same(s.key_order(ek)[0], key) for ek in s.eks()), valid_file=lambda: s.net.valid(key[0], file["sig"], form(file["report"])), failed_file_stays=told or old or not s.files(key))
        if not s.keeps("signed order") and "order" in file:
            file = dict(file, report=dict(file["report"], order=file["order"]))
        if not s.keeps("file first"):
            s.sweep(key, file)
        if not old or old["report"]["order"] < file["report"]["order"] or not s.keeps("only a higher file"):
            rest = s.files(key)
            a = ("file", key, s.fresh(8)) if s.keeps("beside the held file") or not rest else rest[0]
            s.disk.write(a, file)
            [s.disk.drop(x) for x in rest if x != a and (s.keeps("lower file goes") or s.disk.fails(x))]
        s.sweep(key)
        return dict(taken=True)

    def sweep(s, key, file=None):
        """Step 3: one act on each place of this key below the held file."""
        file = file or s.held(key)
        if not file or s.corrupt:
            return
        o = file["report"]["order"]
        for ek in s.eks():
            mine, order = s.key_order(ek)
            if (s.same(mine, key) or mine and not s.keeps("key of place")) and (order < o or order == o and not s.keeps("below")):
                for p in s.at(ek):
                    if s.keeps("end runs"):
                        s.end(p)
                    if s.keeps("end batches"):
                        s.batches = {b: v for b, v in s.batches.items() if v["p"] != p}
                    if s.keeps("drop leaves"):
                        s.leaves, s.yes = [x for x in s.leaves if x["p"] != p], {y for y in s.yes if y[0] != p}
                if s.keeps("erase keys"):
                    s.disk.wipe(("keys", ek))
                for p in s.at(ek):
                    for rule, kind in (("erase link key", "link"), ("erase tags", "tags"), ("erase mark", "mark"), ("erase share", "share")):
                        if s.keeps(rule):
                            s.disk.wipe((kind, p))
