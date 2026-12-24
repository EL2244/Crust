"""Parts of certificates_inputs.py: the coordinator, and the carriage of messages."""
from _cert_sign import *


class Lead(Holder):
    """The coordinator. A step that finds a failed test returns the ask or a certificate."""

    def make(s, file, Hs, S, n, **more):
        task = dict(file=file, H=list(Hs), S=list(S), n=n, co=s.me, nonce=s.fresh(), **more)
        s.need(**task_tests(s.recs[file]["file"], task))
        return s.own(task)

    def own(s, task):
        b = s.begin(s.recs[task["file"]], task)
        b.kept, b.count, b.started, b.asked, b.unequal, b.opens = {}, 0, set(), False, False, {}
        return task

    def reply(s, b, step, to, msgs, body, dg):
        root = H({e: m["body"] for e, m in msgs.items()})
        b.kept[root] = msgs
        return s.say(b, step, to, dg, body, root)

    def asks(s, b):
        s.need(no_ask_on_unequal=not b.unequal, no_ask_after_digest=not b.locked)
        b.at, b.asked = "asked", True
        return dict(ask=s.say(b, "ask", "all", None, None), opening=s.opening(b)["opening"])

    @step("th", "msgs")
    def first(s, th, msgs):
        b = s.turn(th, "hashes", "nonces")
        p, st = b.p, b.at
        s.form(list(msgs) == p.all[:-1])
        x = {e: s.read(b, m, "signed entries", st[:-2] if st == "hashes" else st[:-1], e, s.me, None, th) for e, m in msgs.items()} | {s.me: b.hello if st == "hashes" else b.nonce}
        out = dict(reply=s.say(b, st, "all", None, x, id=th))
        if st == "hashes":
            b.hashes, b.at = x, "nonces"
            return out
        b.at = "lists"
        b.mine = s.named(b, x)
        return out

    @step("th", "msgs")
    def gather(s, th, msgs):
        b = s.turn(th, "lists")
        p = b.p
        s.form(list(msgs) == p.all[:-1] and all(set(m["lists"]) == set(s.kinds(p, e)) and list(m["deals"]) == list(dict.fromkeys(p.H)) for e, m in msgs.items()))
        msgs = msgs | {s.me: b.mine}
        x = {y: {e: s.read(b, m["lists"][y], "signed messages", y, e, "all", b.dl) for e, m in msgs.items() if y in m["lists"]} for y in sorted(b.mine["lists"].keys() | {"piece hash", "key mask"})}
        s.form(s.listed(p, x))
        for e, h, v in [(e, h, v) for e, m in msgs.items() for h, v in m["deals"].items()]:
            s.need(form_of_dealings=s.whole(p, e, h, s.read(b, v, "signed messages", "deal", e, h, b.dl)))
        run = x["run keys"]
        odd = [(e, o) for e in run for o in run[e] if run[o].get(e) != run[e][o]]
        if odd and s.keeps("compares run keys"):
            b.unequal, b.at = True, "unequal"
            return dict(hand={e: msgs[o]["lists"]["run keys"] for e, o in odd})
        out = dict(reply=s.reply(b, "lists", "all", {(e, y): v for e, m in msgs.items() for y, v in m["lists"].items()}, x, b.dl), deals={h: {e: msgs[e]["deals"][h] for e in p.all} for h in p.H})
        b.root = out["reply"]["root"]
        b.view, b.dl0, b.dl, b.dv, b.at = x, b.dl, H(b.dl, x), H(b.dv, x), "kept"
        return out

    @step("th", "msgs")
    def turns(s, th, msgs):
        b = s.turn(th, "kept", "echo1", "coin1", "degree", "echo2", "coin2", "layout", "shows", "check")
        p, st = b.p, b.at
        s.form(list(msgs) == list(dict.fromkeys(p.H)))
        x = {}
        for e, m in msgs.items():
            x[e] = s.read(b, m, "signed messages", st, e, "all" if st[:4] == "echo" else s.me, s.cur(b))
            if st[:4] == "echo" and p.echo == "tags":
                s.form(isinstance(x[e], dict))
                s.need(count_of_tags=set(x[e]) == set(p.H) - {e})
        if st[:4] == "echo":
            b.at = "coin" + st[4]
            return {h: s.reply(b, st + " reply", h, msgs, {e: x[e].get(h) if p.echo == "tags" else x[e] for e in p.H if e != h}, s.cur(b)) for h in p.H}
        shape = dict(kept=(p.G, p.ring.rows[4]), coin1=(1,), coin2=(1,), degree=(2,), layout=(p.T + 1, p.k + 2, p.r)).get(st)
        s.form(all(shaped(v, shape) if shape else v is None if st == "check" else v.keys() == p.shows().keys() and all(shaped(v[y], sh) for y, sh in p.shows().items()) for v in x.values()))
        if st == "check":
            body = None
            if not s.corrupt and not s.net.check(p, b.id):
                return s.asks(b)
        elif st == "shows":
            body = b.shown = {y: move(p.xs, p.sl, np.stack([x[h][y] for h in p.H])) for y in p.shows()}
        else:
            body = np.stack([x[h] for h in p.H])
            if st == "kept":
                body = move(p.xs, p.sl, body)
                _, _, b.D, b.void = s.net.circuit(p, b.id, p.H[0])
            elif s.points(b, st, body, shape) is None:
                return s.asks(b)
        m = s.reply(b, st + " reply", "all", msgs, body, s.cur(b))
        b.shown = m["body"] if st == "shows" else getattr(b, "shown", None)
        b.dv, b.at = H(b.dv, m["body"]), dict(kept="echo1", coin1="degree", degree="echo2", coin2="layout", layout="shows", shows="check", check="passed")[st]
        return {h: m for h in p.H}

    @step("th", "frm", "opening")
    def claim(s, th, frm, opening):
        """An opening that was not asked for. The coordinator repeats the private test."""
        s.form(th in s.runs and frm in s.runs[th].p.all and hasattr(s.runs[th], "view") and not s.runs[th].asked)
        b = s.runs[th]
        p, x = b.p, s.read(b, opening, "signed messages", "open", frm, s.me, None)
        s.need(opening_fits=s.fitting(b, frm, x))
        ghost, failed = SimpleNamespace(**vars(b) | dict(seed=x["seed"], run=x["run"])), False
        for m in x["shown"]:
            if m["step"] == "deal":
                failed |= bool(s.unpad(ghost, m["frm"], frm, s.read(b, m, "shown label", "deal", m["frm"], frm, b.dl0))[1])
            elif m["step"] in ("echo1 reply", "echo2 reply"):
                if not s.keeps("list in the repeated test") and p.echo == "tags" and frm in p.H and b.at == "coin" + m["step"][4]:
                    y = s.read(b, m, "shown label", m["step"], s.me, frm, s.cur(b))
                    failed |= any(v != s.tags(ghost, m["step"][:5], e, frm) for e, v in y.items())
            elif m["step"][:4] == "echo":
                s.need(echo_of_the_opener=frm in p.H and m["frm"] in p.H and m["frm"] != frm and b.at == "coin" + m["step"][4:])
                y = s.read(b, m, "shown label", m["step"], m["frm"], "all", s.cur(b))
                failed |= frm in y and y[frm] != s.tags(ghost, m["step"], m["frm"], frm) if p.echo == "tags" else y != b.dv
        s.need(repeats_the_test=failed)
        return s.asks(b)

    @step("th", "named")
    def closes(s, th, named):
        """A certificate of a holder comes in, and named is the verdict of the judge's rule on it. The coordinator ends the batch on it, or reads it as silence."""
        s.form(th in s.runs)
        s.need(judged_complaint=named is not None)
        s.runs[th].at = "dropped"
        return True

    @step("th", "root")
    def serve(s, th, root):
        s.form(th in s.runs and root in s.runs[th].kept)
        return s.runs[th].kept[root]

    def fitting(s, b, e, x):
        return (seed_hash("seed", e, b.nonces[e], x["seed"]), seed_hash("kappa", e, b.nonces[e], x["kappa"]) if e in b.p.V else None) == tuple(b.hashes[e]) \
            and b.view["run keys"][e] == {o: run_hash(s.net, b.id, two(e, o), e, x["run"].get(two(e, o))) for o in b.view["run keys"][e]}

    @step("th", "echoes")
    def digest(s, th, echoes):
        b = s.turn(th, "passed")
        p = b.p
        s.form(list(echoes) == p.all[:-1])
        b.echoes = {e: (s.read(b, m, "signed messages", "passed", e, s.me, b.dl), m["sig"]) for e, m in echoes.items()}
        full = s.lie.get("leaves", lambda x, b: x)(s.leaves(b), b)
        b.t = tree(full)
        b.D, b.void, b.shown = full["D"], full["void"], {y: full[y] for y in b.shown}
        b.dg, b.locked, b.at = H(b.t), True, "go"
        return dict(reply=s.say(b, "lock", "all", b.dg, b.t), echoes=echoes, values={e: {y: (y, full[y]) for y in ["D", "void"] + [y for y in p.cors if y[1] == e]} for e in p.all[:-1]})

    @step("th", "locks")
    def locks(s, th, locks):
        b = s.turn(th, "go")
        s.counted(b, locks, "lock", b.dg, {"locks at the coordinator": b.p.all[:-1]})
        b.at = "set"
        return dict(locks=locks)

    @step("th", "deltas")
    def sets(s, th, deltas):
        b = s.turn(th, "set")
        p, x = b.p, {}
        s.form(list(deltas) == p.S1)
        for j, m in deltas.items():
            x[j] = s.read(b, m, "signed messages", "delta", j, s.me, b.dg)
            s.form(shaped(x[j], (p.k, p.L, p.nb)))
        m = s.say(b, "set", "all", b.dg, dict(deltas=x, delta=sum(p.lam[j] * x[j] % Q for j in p.S) % Q))
        b.set, b.deltas, b.at = m["body"], deltas, "pieces"
        return m

    @step("th", "msgs")
    def forward(s, th, msgs):
        b = s.turn(th, "pieces")
        p = b.p
        s.form(list(msgs) == list(dict.fromkeys(p.H)))
        x = {}
        for h, m in msgs.items():
            x[h] = s.read(b, m, "signed messages", "piece", h, s.me, b.dg)
            s.need(piece_on_set=x[h][0] == H(set_leaves(p, b.set)))
        for h, v in x.items():
            if s.keeps("pieces at the coordinator") and H("piece hash", b.id, h, v[1]) != b.view["piece hash"][h]:
                return s.drop(b, kind="piece", msg=msgs[h], t=b.t, hashes_=b.view["piece hash"])
        b.pieces = {h: v[1] for h, v in x.items()}
        b.chi, b.at = coin(p, b.dg, b.pieces), "rows"
        return s.say(b, "pieces", "all", b.dg, b.pieces)

    @step("th", "rows")
    def seal(s, th, rows):
        b = s.turn(th, "rows")
        p = b.p
        s.form(list(rows) == p.S1)
        x = {}
        for j, m in rows.items():
            v = x[j] = s.read(b, m, "signed messages", "row", j, "all", b.dg)
            s.form(isinstance(v[1], np.ndarray) and shaped(v[1], (len(v[1]), p.r)))
            s.need(degree_at_the_coordinator=len(v[1]) == p.d + 1)
        for j, (chi, row) in x.items():
            if s.keeps("coin at the coordinator") and not same(chi, b.chi):
                return s.drop(b, kind="coin", row=rows[j], pieces=b.pieces, t=b.t, hashes_=b.view["piece hash"])
            if s.keeps("slots of rows") and not same(at(row, p.sl), weigh(b.chi, b.set["deltas"][j])):
                return s.drop(b, kind="slots", row=rows[j], msg=b.deltas[j])
        b.t2 = loaded(p, b.dg, b.set, b.chi, {j: v[1] for j, v in x.items()})
        b.dg2, b.at = H(b.t2), "ready"
        return dict(rows=rows, set=b.set, sig=s.say(b, "loaded", "all", b.dg, b.t2))

    def request(s, th, M):
        b = s.turn(th, "sign")
        b.count += s.keeps("raises the counter") or s.corrupt
        b.bound = (M, b.count, max(b.started, default=-1) + 1 if s.keeps("index above started") or s.corrupt else 0)
        return s.say(b, "request", "all", b.dg2, b.bound)

    @step("th", "bindings")
    def begins(s, th, bindings):
        b = s.turn(th, "sign")
        p = b.p
        s.need(bindings_at_the_coordinator=list(bindings) == p.S1 and all(s.read(b, m, "signed messages", "binding", j, "all", b.dg2) == b.bound for j, m in bindings.items()))
        free = [a for a in range(b.bound[2], p.k * p.G) if a not in b.started and not (b.void[a % p.k, a // p.k] and s.keeps("starts no void"))]
        if not free:
            return dict(empty=True)
        b.started.add(free[0])
        b.att[free[0]] = dict(bound=b.bound, wait=(1,), X={}, ct=None, c=None)
        return dict(att=free[0], start=s.say(b, "start", "all", b.dg2, (free[0], b.bound)), bindings=bindings)

    @step("th", "att", "shares")
    def adds(s, th, att, shares):
        b = s.turn(th, "sign")
        p = b.p
        s.form(att in b.att and list(shares) == p.S1 and all(tuple(v) == b.att[att]["wait"] for v in shares.values()))
        A, out = b.att[att], {i: {} for i in p.S}
        for a in A["wait"]:
            mine, X = names(s.net, A["bound"], att, A["ct"] if a == 2 else None), {}
            for j in p.S:
                x = X[j] = s.read(b, shares[j][a], "signed messages", ("row", a), j, s.me, b.dg2)
                s.form(x.keys() == {"names", "c", "M", "tags"} and shaped(x["M"], (p.ring.rows[a],)) and shaped(x["tags"], (p.parts[a], p.T + 1, p.r)))
                s.need(binding_of_a_share=x["names"][0] == mine[0], attempt_of_a_share=x["names"][1] == mine[1], challenge_at_the_coordinator=x["names"][2] == mine[2] and same(x["c"], A["c"] if a == 2 else None))
            for j, x in X.items():
                cor, tags = {y: b.shown["cor", s.me, j, y] for y in (a, "U")}, x["tags"]
                if s.keeps("key of the coordinator") and not passes(p, b.sl, cor, j, a, att, A["c"], x["M"], tags, p.lam[j] * from_slot(b.set["deltas"][j], p.n) % Q):
                    return s.drop(b, kind="key", kappa=b.kappa, msg=shares[j][a], t=b.t, t2=b.t2, root=b.lists["root"], cor=cor, delta=b.set["deltas"][j], att=att)
            A["X"][a] = (b.shown["hand", a][att % p.k, att // p.k] + sum(X[j]["M"] for j in p.S)) % Q
            for u, i in enumerate(p.S):
                out[i][a] = s.say(b, ("sum", a), i, b.dg2, dict(names=mine, c=A["c"] if a == 2 else None, M=A["X"][a], tags=sum(X[j]["tags"][:, u] for j in p.S) % Q))
        if A["wait"] == (1,):
            A["w1"] = p.ring.w1(b.D[att % p.k, att // p.k], A["X"][1])
            A["ct"], A["c"] = p.ring.challenge(p.file["pub"], A["bound"][0], A["w1"])
        A["wait"] = {(1,): (2, 3), (2, 3): (4,), (4,): None}[A["wait"]]
        if A["wait"] == (4,) and not s.corrupt and not p.ring.test(p.file["pub"], A["w1"], A["c"], A["X"][2], A["X"][3]):
            A["wait"] = None
        return dict(sums=out)


class Stop(Exception):
    """The batch ends here: a kind, and the party that is silent or the message that ends it."""


class Run:
    """Carries messages. hook maps a stage to a function that may change them, and seen holds the last messages of each stage and the true ones that followed a refusal.
    Under an honest coordinator a refused message is followed by the true one, as the network cannot hold it back for good."""

    def __init__(r, net, lead, nodes, task, hook={}, use={}):
        r.net, r.co, r.nodes, r.task, r.hook, r.seen, r.th, r.end, r.use, r.true = net, lead, nodes, task, dict(hook), {}, task_hash(net, task), None, use, {}
        r.b = lead.runs[r.th]
        r.p = r.b.p

    def on(r, stage, x):
        y = r.hook[stage](x, r) if stage in r.hook and x is not None else x
        if stage[-1] != "!" and y is not x:
            x = {e: y.get(e) if r.nodes[e].corrupt else v for e, v in x.items()}
        r.true[id(y)] = (y, x)
        r.seen[stage] = y
        for e, m in (y.items() if stage[-1] != "!" else [(r.co.me, y)]):
            if m is None:
                raise Stop("silent", e)
            for kind in ("cert", "ask", "hand", "opening"):
                if isinstance(m, dict) and kind in m:
                    raise Stop(kind, e, m)
        return y

    def twice(r, call, x):
        out, true = call(x), r.true.get(id(x), (x, x))[1]
        if out is None and true is not x and not r.co.corrupt:
            r.seen["again", len(r.seen)] = true
            return call(true)
        return out

    def lead(r, stage, x, call): return r.on(stage + "!", r.twice(call, x))
    def each(r, stage, who, y, call): return r.on(stage, {e: r.twice(lambda y: call(r.nodes[e], y), y) for e in dict.fromkeys(who)})
    def state(r, e): return r.nodes[e].runs[r.th]

    def prepare(r, until=None):
        p, co, th, rest = r.p, r.co, r.th, r.p.all[:-1]
        x = r.each("hash", rest, None, lambda n, _: n.task(task=r.task, **({"use": r.use[n.me]} if n.me in r.use else {})))
        y = r.lead("hashes", x, lambda x: co.first(th=th, msgs=x))
        x = r.each("nonce", rest, y, lambda n, y: n.hashes(th=th, **y))
        y = r.lead("nonces", x, lambda x: co.first(th=th, msgs=x))
        x = r.each("deal", rest, y, lambda n, y: n.nonces(th=th, **y))
        if until == "deal":
            return x
        y = r.lead("lists", x, lambda x: co.gather(th=th, msgs=x))
        x = r.each("kept", rest, y, lambda n, y: n.lists(th=th, reply=y["reply"], deals=y["deals"].get(n.me, {})))
        early, stages = dict(x), ["kept", "echo1", "coin1", "degree", "echo2", "coin2", "layout", "shows", "check", "passed"]
        for a, nxt in zip(stages, stages[1:]):
            if a == until:
                return x
            y = r.lead(a, x, lambda x: co.turns(th=th, msgs={h: x[h] for h in p.H}))
            x = r.each(nxt, p.H, y, lambda n, y: (a[:4] != "echo" or p.echo == "tags" or None) and n.next(th=th, reply=y[n.me]) or (n.next(th=th, reply=y[n.me], lists=co.serve(th=th, root=y[n.me]["root"])) if a[:4] == "echo" else None))
        if until == "passed":
            return x
        y = r.lead("digest", x, lambda x: co.digest(th=th, echoes={e: (early | x)[e] for e in rest}))
        return r.each("lock", rest, y, lambda n, y: n.lock(th=th, reply=y["reply"], echoes=y["echoes"], values=y["values"][n.me]))

    def load(r, locks, until=None):
        p, co, th, rest = r.p, r.co, r.th, r.p.all[:-1]
        y = r.lead("locks", locks, lambda x: co.locks(th=th, locks=x))
        x = r.each("delta", rest, y, lambda n, y: n.go(th=th, **y))
        if until == "delta":
            return x
        y = r.lead("set", x, lambda x: co.sets(th=th, deltas={j: x[j] for j in p.S}))
        x = r.each("piece", p.H, y, lambda n, y: n.piece(th=th, set=y))
        y = r.lead("pieces", x, lambda x: co.forward(th=th, msgs=x))
        x = r.each("row", rest, y, lambda n, y: n.pieces(th=th, reply=y.get(n.me, y)))
        y = r.lead("loaded", x, lambda x: co.seal(th=th, rows={j: x[j] for j in p.S}))
        x = r.each("ack", rest, y, lambda n, y: n.rows(th=th, **y.get(n.me, y)))
        r.lead("ready", x, lambda x: co.ready(th=th, acks={h: x[h] for h in p.H}))
        return r.each("ready", p.S, x, lambda n, x: n.ready(th=th, acks={h: x[h] for h in p.H if h in x}))

    def bind(r, M, approve=True):
        [r.nodes[j].approve(r.task["file"], M) for j in r.p.S if approve]
        return r.each("binding", r.p.S, r.on("request!", r.co.request(r.th, M)), lambda n, y: n.bind(th=r.th, request=y))

    def attempt(r, bindings):
        """One attempt. It gives the signers' signatures, None for a rejection, or False if no slot is left."""
        y = r.lead("start", bindings, lambda x: r.co.begins(th=r.th, bindings=x))
        if "empty" in y:
            return False
        r.att = att = y["att"]
        x = r.each("row1", r.p.S, y, lambda n, y: n.start(th=r.th, start=y["start"], bindings=y["bindings"]))
        for a, nxt in (("sum1", "row2"), ("sum2", "row4"), ("sum4", "signature")):
            y = r.lead(a, x, lambda x: r.co.adds(th=r.th, att=att, shares=x))
            x = r.each(nxt, r.p.S, y, lambda n, y: n.sums(th=r.th, att=att, sums=y["sums"][n.me]))
            if any(v == {} for v in x.values()):
                return None
        return {j: v["signature"] for j, v in x.items()}

    def sign(r, M, tries=99, approve=True):
        x = r.bind(M, approve)
        for _ in range(tries):
            out = r.attempt(x)
            if out is not None:
                return out

    def go(r, *parts):
        """Runs the parts in turn, and keeps the way in which the batch stopped."""
        out = None
        try:
            for f in parts:
                out = f(out)
        except Stop as e:
            r.end, out = e.args, None
        return out

    def upto(r, stage): return r.go(lambda _: r.prepare(stage))
    def ready(r, until=None): return r.go(lambda _: r.prepare(), lambda x: r.load(x, until))
    def whole(r, M=b"m", tries=99, **kw): return r.go(lambda _: r.prepare(), r.load, lambda _: r.sign(M, tries, **kw))
