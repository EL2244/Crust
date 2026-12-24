"""The coordinator of tracked Moulin: replies, direct findings, replays, sessions and verdicts. A corrupt one makes no test and changes replies through its hooks."""
from _moulin_tracked_inputs_party import *

COPIED = ("token", "up", "engine", "dealer", "receiver")
bare = lambda m: dict(m, entry={k: v for k, v in m["entry"].items() if k not in COPIED})


class Lead(Checks, Reader):
    def __init__(s, net, corrupt=False, record=(), links=None, book=None, called=None):
        super().__init__(net, "lead", corrupt)
        s.called = called      # the group name that its caller gives
        s.L, s.key, s.record, s.links, s.book, s.group = net.L, net.rng.bytes(32), record, links or {}, book or {}, None
        s.named, s.silent, s.tweak, s.up, s.down, s.stop, s.withheld, s.retry, s.second = set(), set(), {}, None, None, None, set(), False, None

    def load(s, data, acks):
        try:
            name = s.data(data, s.record, "lead forms name")
            s.need(lead_named_group=name == s.called, lead_acks=lambda: s.all_signed(data["desc"]["keys"], acks, "ack", name))
            s.group, s.acks = dict(data["pub"], name=name, desc=data["desc"]), acks
            return True
        except Refused as e:
            s.net.refused.append(("lead", "load", e.args[0]))

    def hand(s): return s.acks if s.keeps("lead hands acks") else None

    def send(s, j, how, body, again=False, **more):
        """One frame down the link of j and one back. The network may change both. A frame with a false tag or number is ignored."""
        if not (again and s.keeps("copy keeps number")):
            s.count[j] = s.count.get(j, -1) + 1
        n = s.count[j]
        waits = (n, s.replied.get(j)) if how == "ask" and s.keeps("both numbers") else (n,)
        s.replied |= {j: n} if how == "take" else {}
        f = dict(n=n, body=body, tag=s.tag(s.link[j], "down", n, body))
        f = s.down(j, f) if s.down else f
        out = f and (s.who[j].start(body=f["body"], tag=f["tag"], **more) if how == "start" else getattr(s.who[j], how)(**f))
        out = s.up(j, out) if s.up else out
        true = out and (not s.keeps("lead link") or out["tag"] == s.tag(s.link[j], "up", out["n"], out["body"])) and (not s.keeps("frame number") or out["n"] in waits)
        return out["body"] if true else None

    def connect(s, j, p, fresh):
        """A link to the process p at index j, and the request on it."""
        if j in s.link and s.keeps("one link"):
            return s.net.refused.append(("lead", "connect", "one link"))
        s.who[j], s.count[j] = p, -1
        s.link[j] = handshake(s, s.book[s.keys[j]] if s.keeps("link of the listed key") else s.links.get(j, p.host.link), s.key, s.req, j, fresh)
        return s.send(j, "start", s.req, lead=s.key, index=j, fresh=fresh)

    def begin(s, who, req):
        s.who, s.M, s.log, s.exits, s.asked, s.link, s.xpub, s.audited, s.count, s.replied = dict(who), {}, {j: {} for j in who}, {}, False, {}, None, set(), {}, {}
        Process.setup(s, req, req["group"] if req["kind"] == "key" else s.group["desc"])
        fresh = {j: s.fresh() for j in who}
        s.M[1] = {j: s.connect(j, p, fresh[j]) for j, p in who.items()}
        if s.second:      # a second process asks for a link, and only the first message of the index counts
            s.connect(*s.second, s.fresh())

    def finding(s, n, j, m):
        if set(m) != {"entry", "add", "lead", "to", "peer"}:
            raise Refused("fields")
        s.need(lead_parts=whole_parts(m["peer"]))
        s.need(lead_ranges=s.below(m["entry"]) and s.below(m["add"]) and s.below(m["to"]), lead_digests=all(H(x) == m["entry"]["parts"].get(i) for i, x in m["peer"].items()))
        L, key = s.L, s.kind == "key"
        if key and n == 4:
            s.need(lead_ranges=all((x[L.ns + L.ng + L.rows:] < Q).all() for x in m["to"].values()))
        if key and n == 7:
            s.need(degree=len(m["entry"]["pP"]) == len(m["entry"]["pq"]) == s.T)
        if key and n == 12:
            s.need(lead_stored=lambda: s.net.valid(s.keys[j], m["entry"]["stored"][2], "stored", group_name(s.stored()), *m["entry"]["stored"][:2]))
        if not key and n == 4:
            got, one, two = m["lead"]["audit"], s.M[2][j]["lead"]["seeds"], s.M[3][j]["lead"]["pieces"]
            s.need(audit=lambda: sorted(got) == s.picks(j) and all(H("seed", s.run, j, k, x) == one[k] and digest(piece(L, s.par, s.group["rho"], s.run, j, k, x, s.views[2])) == two[k] for k, x in got.items()))
            s.audited.add(j)
        if not key and n == 5:
            e = m["entry"]
            s.need(piece_digest=lambda: len(m["add"]["d"]) == len(s.serving(j)) and all(H("piece", d, e["pads"][a], e["piece"][a]) == s.M[3][j]["lead"]["pieces"][k] for d, (a, k) in zip(m["add"]["d"], s.serving(j).items())))
        s.entry(n, j)

    def reply(s, n):
        M, L = s.M[n], s.L
        sums = {a: add((m["add"][a] for m in M.values()), Q if a == "d" else P) for a in M[s.S[0]]["add"]}
        if n == 2:
            sums["c"] = tuple(M[j]["lead"]["c"] for j in s.S)      # a handle for the sums of ciphertexts
            sums["h"] = draw(P, 2, "h", sums["c"])
        if n == 3:
            sums = {a: (x + sums[a]) % P for a, x in s.eng().opened().items()}
        if s.kind == "batch" and n == 5:
            s.xpub = dict(zip(s.live(), add(m["lead"]["move"] for m in M.values())))
            s.ypub = {a: L.lift(s.par, x[:L.ns]) for a, x in s.xpub.items()}
            sums["d"] = (sums["d"] + I([L.image(s.group["rho"], y) for y in s.ypub.values()])) % Q
        if s.kind == "batch" and n == 7:
            sums["Y"] = (add(m["entry"]["rows"] for m in M.values()) + I([np.r_[dot(s.rows6(a)[0], x[:L.ns]) + x[L.ns:], np.zeros(8, np.int64)] for a, x in s.xpub.items()])) % P
        r = dict(entries={j: m["entry"] for j, m in M.items()}, sums=sums, fresh=s.fresh())
        r = s.tweak[n](r, None) if n in s.tweak else r
        return dict(r, digest=H(r["sums"]))

    def step(s, n):
        """Takes the messages of round n and hands out the reply. False if the run has ended."""
        M = s.M[n]
        if s.corrupt and "fill" in s.tweak:
            s.tweak["fill"](n, M)
        s.E[n] = {j: m["entry"] for j, m in M.items() if m and "entry" in m}
        for j, m in M.items():
            if m and "exit" in m:
                M[j] = s.exited(j, m)
            elif m:
                try:
                    s.finding(n, j, m)
                except Refused as e:
                    s.named.add(j), s.net.refused.append(("lead", "finding", e.args[0]))
        if len(s.E[n]) < len(s.S) or s.named or n == s.stop or s.kind == "key" and n == 12:
            return False
        r = s.R[n] = s.reply(n)
        s.views.append(H("view", s.views[-1], r["entries"], r["digest"], r["fresh"]))
        s.run = s.views[1]
        try:
            s.sums(n)
            s.need(lead_labels=s.kind == "key" or n != 5 or all(x != y for m in M.values() for x, y in m["lead"]["labels"].values()))
        except Refused:
            return False
        for j in s.who:
            mine = add(m["to"][j] for m in M.values()) if M[s.S[0]]["to"] else None
            x = dict(r, round=n, parts={i: m["peer"][j] for i, m in M.items() if j in m["peer"]}, mine=mine)
            s.log[j][n] = s.tweak[n, "each"](wire(x), j) if (n, "each") in s.tweak else x
        s.M[n + 1] = {j: s.send(j, "take", s.log[j][n]) for j in s.who}
        s.M[n + 1] |= {j: s.send(j, "take", s.log[j][n], True) for j, m in s.M[n + 1].items() if s.retry and not m}
        return True

    def exited(s, j, m):
        last = max(n for n in s.M if s.M[n].get(j) and "entry" in s.M[n][j])
        try:
            s.need(exit_hash=H("open", s.req, j, m["exit"]) == s.M[1][j]["entry"]["open"], exit_late=10 - (s.kind == "key") not in s.log[j])
            s.exits.setdefault(j, dict(m, asked=s.asked))
            if s.keeps("exit number") and not last - 1 <= m["last"] <= max(s.log[j], default=0):
                s.named.add(j), s.net.refused.append(("lead", "exit", "exit number"))
            return m
        except Refused as e:
            s.net.refused.append(("lead", "exit", e.args[0]))

    def replay(s, j):
        x, p = s.exits[j], Signer(None, s.net)
        p.setup(s.req, s.desc)
        p.i, p.group, p.open, p.sent, p.n = j, s.group, x["exit"], s.M[1][j], 1
        for n in range(1, min(x["last"], max(s.log[j], default=0)) + 1):
            got = s.M[n + 1].get(j)
            got = got if got and "entry" in got else None
            try:
                m = p.next(wire(s.log[j][n]))
            except Refused:
                return bool(got) or x["complaint"] and n != x["last"]
            if got and not same(bare(m), bare(got)):
                return True
        return x["complaint"] or not x["asked"]

    def false_piece(s, j):
        """The picked pieces of j, from the open seed in its exit."""
        made = lambda k: piece(s.L, s.par, s.group["rho"], s.run, j, k, F(s.exits[j]["exit"], s.run, "piece", k), s.views[2])
        return any(digest(made(k)) != s.M[3][j]["lead"]["pieces"][k] for k in s.picks(j))

    def run_(s, who, req):
        """A whole run. Gives True at its end, and else names parties."""
        s.begin(who, req)
        n = 1
        while s.step(n):
            n += 1
            if s.kind == "batch" and n == 13:
                s.ds = s.listed(12, "ks")
                return all(m == "ready" for m in s.M[13].values())
        if s.kind == "key" and n == 12 and len(s.E[12]) == s.N and not s.named:
            s.result = dict(s.stored(), cts=[s.E[12][j]["stored"] for j in s.S])
            s.result["name"] = group_name(s.result)
            return True
        if s.corrupt:
            return False
        s.silent |= set() if s.exits else {j for j in s.who if not s.M[n].get(j)}      # on an exit it asks all at once
        if n <= 10 - (s.kind == "key") and s.M[1].keys() == s.E[1].keys():
            s.asked = True
            for j in set(s.who) - set(s.exits):
                m = s.send(j, "ask", "exit")
                s.exited(j, m) if m and "exit" in m else None
            s.silent |= set(s.who) - set(s.exits)
            s.withheld |= {j for j in set(s.who) - set(s.exits) - s.audited if s.kind == "batch" and 3 in s.log[j]}
            s.named |= set() if s.named else {j for j in s.exits if s.replay(j)}
            s.named |= {j for j in set(s.exits) - s.audited if s.kind == "batch" and 3 in s.log[j] and s.keeps("audit from an exit") and s.false_piece(j)}
        return False

    def each(s, a, r, body):
        return {j: s.send(j, "serve", dict(body(j) if callable(body) else body, attempt=a, round=r)) for j in s.who}

    def heard(s, out):
        s.silent |= {j for j, m in out.items() if not m}
        bad = {j for j, m in out.items() if m and s.keeps("lead ranges") and not s.below(m)}
        s.named |= bad
        return all(out.values()) and not bad

    def session(s, a, msg, ctx=b"", hook=lambda r, x: x):
        """Gives a signature, or a word on how the attempt ended. The hook of a corrupt coordinator changes what it hands out."""
        L, g, t = s.L, s.group, {}
        s.last = t
        one = s.each(a, 1, hook(1, dict(ctx=ctx, msg=msg, group=g["name"])))
        if not s.heard(one):
            return "silent"
        seeds = hook("seeds", {j: m["sd"] for j, m in one.items()})
        bad = {j for j, x in seeds.items() if s.keeps("lead seed hash") and H("pad seed", s.run, j, x) != s.E[5][j]["pads"][a]}
        if bad:
            s.named |= bad
            return "named"
        t["mu"] = hook("mu", L.mu(L.public(g["rho"], g["t"]), ctx, msg))
        d = s.R[5]["sums"]["d"][s.live().index(a)]
        t["w"] = (d - add((draw(Q, len(d), x, s.run, j) for j, x in seeds.items()), Q)) % Q
        t["sid"], t["pick"] = H("sid", g["name"], s.run, a, t["mu"]), hook("pick", L.pick(g["rho"], t["mu"], t["w"]))
        t[2] = s.each(a, 2, hook(2, dict(seeds=seeds, d=d)))
        if not s.heard(t[2]) or t["pick"] is None or any("end" in m for m in t[2].values()):
            s.named |= {j for j, m in t[2].items() if m and ("end" in m) != (t["pick"] is None) and s.keeps("lead form")}
            return "silent" if t["pick"] else "no pick"
        pub = L.form(t["pick"], L.star(s.par["g"], s.xpub[a][:L.ns], s.ds[:L.ns]), np.zeros(L.ng, np.int64))
        t["in"] = hook(3, dict(v=(add(m["v"] for m in t[2].values()) + pub) % P, vh=add(m["vh"] for m in t[2].values())))
        t[3] = s.each(a, 3, t["in"])
        if not s.heard(t[3]):
            return "silent"
        t["l"], t["b"] = {i: add(m["l"][i] for m in t[3].values()) for i in s.S}, add(m["b"] for m in t[3].values())
        meets = {i: [H("label", s.run, a, i, x) == h for h in s.M[5][i]["lead"]["labels"][a]] for i, x in t["l"].items()}
        t["z"] = {j: (t[3][j]["z"] - draw(Q, L.n1, "seal", t["sid"], j, t["l"][j])) % Q for j in s.S if meets[j][1]}
        if len(t["z"]) == len(s.S):
            sig = L.assemble(g["rho"], g["t"], t["pick"], (add(t["z"].values(), Q) + s.ypub[a][:L.n1]) % Q, ctx, msg)
            return sig or s.blame(a, "response", None)
        if all(x[0] for x in meets.values()):
            return "rejected"
        bit = int(t["b"][0]) if t["b"][0] < 2 and not t["b"][1:].any() else None
        i = next((i for i in s.S if (any(meets[i]) if bit is None else not meets[i][bit])), s.S[0])
        return s.blame(a, "both" if bit is None else "label", i)

    def blame(s, a, kind, i):
        if s.corrupt:
            return "open"
        L, t, e, rows = s.L, s.last, s.live().index(a), s.rows6(a)
        out = s.each(a, 4, lambda j: dict(kind=kind, label=t["l"][j]) if kind == "response" else dict(kind=kind, index=i))
        s.silent |= {j for j, m in out.items() if not m}
        C, V = L.verdict(s.par, int(t["in"]["v"][0]), t["in"]["vh"]), draw(P, (2, 5), "V", (t["sid"], t["pick"]["ct"], t["in"]["v"], t["in"]["vh"]) if s.forms("view in labels") else 3)
        failed = set()
        for j, m in ((j, m) for j, m in out.items() if m):
            was, listed = dict(s.E[6][j]["digests"][a], D=s.E[6][j]["D"], masks=s.E[4][j]["masks"], piece=s.E[5][j]["piece"][a]), s.E[7][j]["rows"][e]
            c = {x: m["coms"].get(x) for x in (("piece",) if kind == "response" else ("tags",) if kind == "label" else was)}
            ok = not s.keeps("judge digests") or all(H(y) == was[x] for x, y in c.items())
            if kind == "response":
                c, v = dict(c, key=s.group["coms"][j - 1]), dict(rows=rows, rows3=listed[:3], z=t["z"][j], c=t["pick"]["c"], par=s.par, S=s.S, j=j, shift=s.group["shift"])
            else:
                two = kind == "both" and dict(par=s.par, pick=t["pick"], first=int(j == s.S[0]), ds=s.ds, opened=s.R[3]["sums"]["u"][a], v=t[2][j]["v"][0], vh=t[2][j]["vh"], rows6=listed[:6],
                                              check=s.E[9][j]["values"][e], Y=s.R[7]["sums"]["Y"][e])
                own = j == i and s.forms("no own tag rows")
                v = dict(j=j, i=i, C=C, V=V, b=t[3][j]["b"], l=t[3][j]["l"][i], rows=rows, rows5=listed[6:], tagrows=None if own else s.net.proofs[m["proof"]][2]["tagrows"] if j == i else s.M[7][j]["to"][i][e], two=two)
            if not s.keeps("judge forms"):
                v = s.net.proofs[m["proof"]][2]
            if not (ok and s.net.holds(s, m["proof"], (s.run, j, "blame", a), (t["sid"], kind, i), c, v)):
                failed.add(j)
        s.named |= failed or ({i} if kind == "label" and all(out.values()) else set())
        return "named" if failed or kind == "label" and all(out.values()) else "spoiled"
