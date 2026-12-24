"""The steps on a block, and a coordinator, for glaze_sized_inputs.py."""
from _sized_host import *

coefficients = lambda count, seed, j, b: [num("gamma", seed, j, b, t) % 2**16 for t in range(count)]


class Process(Pools):
    def block(s, sid, b, at, rule=None):
        st = s.pools.get(sid)
        if not st or b not in st["blocks"] or st["blocks"][b]["at"] != at and (not rule or s.keeps(rule) or "k" not in st["blocks"][b] and "ct" not in st["blocks"][b]):
            raise Refused(rule or "order")
        return st, st["blocks"][b], s.keys[st["name"]], st["name"][1]

    @step("sid", "b")
    def commit(s, sid, b):
        st, x, key, i = s.block(sid, b, "commit")
        coins, n = s.fresh(), s.net
        x.update(at="reveal", seed=H("seed", coins), y={}, cm=n.h("cm", sid, i, b, H("seed", coins)))
        cells, n.seen.cm[sid, b, i] = [], x["cm"]
        for k, leaf in enumerate(st["leaves"][b]):
            x["y"][k], c = n.ar.nonce(key["pub"], n.kappa[st["kappa"]], (n.pre[leaf][2], st["toss"], b * st["K"] + k), H("y", coins, k), not s.corrupt)
            cells.append((c + n.pads(sid, i, b, x["seed"], k)) % 2048)
        return x["cm"], cells

    @step("sid", "b", "msg", "e")
    def reveal(s, sid, b, msg, e):
        st, x, key, i = s.block(sid, b, "reveal")
        words = [w for w in s.approved if w[2] == msg and w[0][1] == i]      # words for this message and party
        s.need(the_approval=bool(words))
        for rule, same in (("its key", lambda w: w[0][0] == st["name"][0]), ("its set", lambda w: w[1] == tuple(st["S"]))):
            words = [w for w in words if same(w) or not s.keeps(rule)]
            if not words and s.keeps("the approval"):
                raise Refused(rule)
        if not s.keeps("no rise at Reveal"):
            s.rise(st["name"], st["S"])
        x.update(at="score", e=e, mu=s.net.ar.digest(key["pub"], msg))
        x["content"] = H("content", st["dg"], st["toss"], b, st["S"], x["mu"], e)
        return x["seed"]

    @step("sid", "b", "cts")
    def score(s, sid, b, cts):
        st, x, key, i = s.block(sid, b, "score")
        n, place = s.net, st["S"].index(i)
        x.update(at="prove", ct=cts, void=[not n.ar.fit(st["row"], c) for c in cts])
        x["o"] = [0 if v else (n.share(sid, b * st["K"] + k, place, len(st["S"])) + n.ar.score(n.kappa[st["kappa"]], (n.pre[leaf][2], st["toss"], b * st["K"] + k), c)) % P
                  for k, (c, v, leaf) in enumerate(zip(cts, x["void"], st["leaves"][b], strict=True))]
        return x["o"]

    def statement(s, st, x, b, j): return (x["content"], st["S"].index(j), len(st["S"]), b * st["K"] + x["k"], x["ct"][x["k"]], x["scores"][st["S"].index(j)], st["toss"], x["r"])

    @step("sid", "b", "k", "total", "path", "seeds", "scores", "level?", "width?", "r?", "bad?")
    def prove(s, sid, b, k, total, path, seeds, scores, level=None, width=None, r=None, bad=()):
        st, x, key, i = s.block(sid, b, "prove", "one proof")
        n, place = s.net, st["S"].index(i)
        if not 0 <= k < st["K"] or len(seeds) != len(st["S"]) or len(scores) != len(st["S"]):
            raise Refused("form")
        if "seed" not in x:
            raise Refused("the wipe of the seed")      # an earlier Prove has left nothing to prove with
        x["at"], seed, leaf = "spent", x["seed"], st["leaves"][b][k]
        if s.keeps("the wipe of the seed"):      # with the leaves and their directions, whatever follows
            del x["seed"], st["leaves"][b][:]
        if s.keeps("the wipe of the nonces"):
            x["y"] = {j: y for j, y in x["y"].items() if j == k}
        r = st["r"] if s.keeps("the row of the pool") or r not in key["desc"]["rows"] else r
        level, width = s.col(key, r, "level", level), s.col(key, r, "width", width)
        if x["void"][k]:
            raise Refused("form")
        cms = [H("cm", sid, j, b, v) for j, v in zip(st["S"], seeds)]
        opened = (total - sum(n.pads(sid, j, b, v, k) for j, v in zip(st["S"], seeds))) % 2048
        s.need(the_bound_digest=path[k] == H("sum", sid, b, k, total) and x["e"] == H("e", cms, path), the_own_seed=seeds[place] == seed, the_own_score=scores[place] == x["o"][k],
               the_window=level <= sum(scores) % P < level + width, the_pick=lambda: n.ar.steer(key["pub"], st["row"], x["mu"], opened)[1] == x["ct"][k])
        x.update(k=k, scores=scores, r=r)
        stmt = s.statement(st, x if s.corrupt or n.listed else dict(x, scores={place: x["o"][k]}), b, i)      # a party proves the score that it kept, or under listed the one in the request
        if not s.corrupt:
            if not n.true(stmt, leaf):
                raise Refused("a miss")      # step 1 of the proof
            n.seen.single("proof", i, sid, b)
        if st["row"]["form"] == "plain":
            x.update(at="answer", label=H("label", x["content"], k, scores))
            return st["half"][b], H("call commit", sid, i, b, st["call"][b]), n.prove(stmt, leaf)
        x.update(at="view", first=(stmt, leaf, bad))
        return H("m", sid, i, b, x["first"])

    @step("sid", "b", "ms")
    def view(s, sid, b, ms):
        st, x, key, i = s.block(sid, b, "view")
        x["at"] = "spent"
        s.need(the_own_string=len(ms) == len(st["S"]) and ms[st["S"].index(i)] == H("m", sid, i, b, x["first"]))
        x.update(at="open", ms=ms, label=H("view", x["content"], x["k"], x["scores"], ms))
        return st["call"][b], st["half"][b]

    @step("sid", "b", "pairs", "at?")
    def open(s, sid, b, pairs, at=None):
        st, x, key, i = s.block(sid, b, "open")
        x["at"] = "spent"
        s.need(call_secrets_open=all(H("node", (sid, j, b), h, H("call commit", sid, j, b, r)) == e[0][b] for j, (r, h), e in zip(st["S"], pairs, st["lists"], strict=True)))
        x.update(at="answer", pairs=pairs, spots={j: spots(st["lay"][1], sid, b, x["label"], [r for r, _ in pairs], j) for j in st["S"]})
        if not s.corrupt:
            s.net.seen.tree(i, sid, b, x["spots"][i] if s.keeps("the own positions") or at is None else at)
        return x.pop("first")      # the committed block is wiped

    @step("sid", "b", "proofs", "at?", "gamma?")
    def answer(s, sid, b, proofs, at=None, gamma=None):
        st, x, key, i = s.block(sid, b, "answer", "one answer")
        s.need(one_answer="answered" not in x)      # a mark of its own, which no later Prove takes back
        x["at"], x["answered"], n, S, leaves = "spent", True, s.net, st["S"], []
        for j in S:
            place, stmt = S.index(j), s.statement(st, x, b, j)
            half = st["half"][b] if j == i else proofs[j][0] if st["row"]["form"] == "plain" else x["pairs"][place][1]
            if j in [S[(S.index(i) - d) % len(S)] for d in range(1, st["row"]["T"])]:
                if st["row"]["form"] == "plain":
                    s.need(the_proofs=lambda: H("node", (sid, j, b), half, proofs[j][1]) == st["lists"][place][0][b]
                           and proofs[j][2] == H("proof", n.inner, stmt, n.pre[half][2][x["k"]]))
                else:
                    g = coefficients(st["lay"][0], st["seed"], j, b) if s.keeps("coefficients from memory") or gamma is None else gamma
                    where = x["spots"][j] if s.keeps("positions from memory") or at is None else at
                    s.need(the_first_part=lambda: H("m", sid, j, b, proofs[j]) == x["ms"][place], the_kept_root=lambda: n.pre[half][1] == st["all roots"][place][0][b],
                           the_proofs=lambda: proofs[j][:2] == (stmt, n.pre[half][2][x["k"]]) and n.opens(proofs[j], n.pre[half][1], g, where))
            leaves.append(n.pre[half][2][x["k"]])
        masks = sum(n.ar.pad(key["pairs"][j], x["label"]) * (1 if i < j else -1) for j in S if j != i)
        if x["k"] not in x["y"]:
            raise Refused("the wipe of the nonces")
        y, ct = x["y"][x["k"]], x["ct"][x["k"]]
        if not s.corrupt:
            n.seen.answers(i, sid, b, x["label"], x["k"], b * st["K"] + x["k"], ct, x["mu"], y, x["e"], leaves)
        return n.ar.respond(y, ct, st["share"], masks)


class Lead:
    """A group of hosts with one process for each party, and a coordinator. The first parties of each key cheat. All that is sent shows."""

    def __init__(c, net, cheats, N=5, together=False):
        c.net, c.cheats = net, cheats
        c.hosts = [Host(net, i < cheats) for i in range(N)]
        c.hosts[-1] = c.hosts[-2] if together else c.hosts[-1]
        c.ps = [Process(h) for h in c.hosts]
        c.ps[-1] = c.ps[-2] if together else c.ps[-1]
        net.seen.honest = set(range(cheats, N))

    def birth(c, desc, load=True):
        """An ideal key generation on a description that each party tests."""
        n = c.net
        if not all([p.take(desc=desc) for p in c.ps]):
            return None
        seed = n.rng.bytes(32)
        pub, bodies = n.ar.make(seed, [ROWS[r] for r in desc["rows"]])
        g = H("g", desc, pub)
        n.seen.keys[g] = desc, pub, Lin({n.keyvars[-1]: 1}) if n.keyvars else None
        pair = lambda i, j: n.F(seed, "pair", min(i, j), max(i, j))
        for i, h in enumerate(c.hosts):
            h.disk[g, i] = dict(desc=desc, pub=pub, body=bodies[i], pairs={j: pair(i, j) for j in range(len(c.hosts)) if j != i})
            if h.corrupt:
                n.show([bodies[i], list(h.disk[g, i]["pairs"].values())])
            if load:
                h.load(c.ps[i], (g, i))
        return g

    def restart(c, g, i):
        c.ps[i] = Process(c.hosts[i])
        return c.hosts[i].load(c.ps[i], (g, i))

    def words(c, g, S, msg): return [c.hosts[i].word(c.ps[i], (g, i), S, msg) for i in S]

    def all(c, ps, what, bend=None, **msg):
        """One round. bend(i, msg) changes the request for party i. None if a party refuses."""
        def ask(i, p):
            try:
                return getattr(p, what)(**(bend(i, dict(msg)) if bend else msg))
            except (KeyError, ValueError, IndexError):      # a value that the step does not hold, or a list of another length
                c.net.refused.append((p.name, what, "form"))
        out = c.net.show([ask(i, p) for i, p in ps.items()])
        return None if any(x is None for x in out) else out

    def pool(c, g, S, r, B, until="check", bend=None, ask=True, more={}):
        """Runs a pool up to a step and gives its state. bend(step, i, msg) changes a request."""
        ps = {i: c.ps[i] for i in S}
        at = lambda name: (lambda i, m: (bend(name, i, m) if bend else m))
        for i, p in ps.items():
            p.asked.update([((g, i), tuple(S), r, B)] if ask else [])
        x = dict(g=g, S=S, r=r, ps=ps, at=at, row=ROWS[r])
        x["got"] = c.all(ps, "request", lambda i, m: at("request")(i, dict(m, name=(g, i))), S=S, r=r, B=B, **more)
        nonces = x["got"]
        out = nonces and c.all(ps, "begin", lambda i, m: at("begin")(i, dict(m, sid=nonces[S.index(i)])), nonces=nonces)
        if not out:
            return None
        x["sids"], x["got"], x["next"] = dict(zip(S, [v[0] for v in out])), [v[1] for v in out], 0 if x["row"]["form"] == "tossed" else 2
        x["sid"] = out[-1][0]
        return c.on(x, until)

    STEPS = (("early", "roots"), ("listing", "secrets"), ("toss", "lists"), ("link", "secrets"), ("check", "echoes"))

    def on(c, x, until="check", **more):
        while x and x["next"] < 5:
            name, field = c.STEPS[x["next"]]
            if until == "before " + name:
                break
            out = c.all(x["ps"], name, lambda i, m: x["at"](name)(i, dict(m, sid=x["sids"][i])), **{field: x["got"]}, **more)
            if out is None or "wait" in out:
                return out and x
            x["kept " + name], x["got"], x["next"] = x["got"], out, x["next"] + 1
            if until == name:
                break
        return x

    def bind(c, x, b, msg, bend=None):
        """Commit, Reveal and Score on one block."""
        n, sid, at = c.net, x["sid"], (lambda name: (lambda i, m: bend(name, i, m) if bend else m))
        out = c.all(x["ps"], "commit", sid=sid, b=b)
        if not out or len({len(v[1]) for v in out}) > 1:
            return None
        y = dict(b=b, msg=msg, sums=[sum(v[1][k] for v in out) % 2048 for k in range(len(out[-1][1]))], cms=[v[0] for v in out], cells=[v[1] for v in out])
        y = bend("sums", None, y) if bend else y
        y["path"] = [n.h("sum", sid, b, k, t) for k, t in enumerate(y["sums"])]
        y["seeds"] = c.all(x["ps"], "reveal", at("reveal"), sid=sid, b=b, msg=msg, e=n.h("e", y["cms"], y["path"]))
        if not y["seeds"]:
            return None
        y = bend("seeds", None, y) if bend else y
        pub = n.seen.keys[x["g"]][1]
        y["picks"] = [n.ar.steer(pub, x["row"], n.ar.digest(pub, msg), (t - sum(n.pads(sid, j, b, v, k) for j, v in zip(x["S"], y["seeds"]))) % 2048) for k, t in enumerate(y["sums"])]
        y["scores"] = c.all(x["ps"], "score", at("score"), sid=sid, b=b, cts=[p[1] if p else bytes(48) for p in y["picks"]])
        if not y["scores"]:
            return None
        y["v"] = [sum(v[k] for v in y["scores"]) % P for k in range(len(y["sums"]))]
        n.totals += y["v"]
        y["in"] = sorted((p[0], k) for k, (p, v) in enumerate(zip(y["picks"], y["v"])) if p and x["row"]["level"] <= v < x["row"]["level"] + x["row"]["width"])
        return y

    def call(c, x, y, k, bend=None, scores=None):
        """From Prove to Answer. It gives the responses."""
        sid, b, at = x["sid"], y["b"], (lambda name: (lambda i, m: bend(name, i, m) if bend else m))
        out = c.all(x["ps"], "prove", at("prove"), sid=sid, b=b, k=k, total=y["sums"][k], path=y["path"], seeds=y["seeds"], scores=scores or [v[k] for v in y["scores"]])
        if out and x["row"]["form"] == "tossed":
            y["ms"] = out
            y["pairs"] = c.all(x["ps"], "view", at("view"), sid=sid, b=b, ms=out)
            out = y["pairs"] and c.all(x["ps"], "open", at("open"), sid=sid, b=b, pairs=y["pairs"])
        y["proofs"] = out
        return out and c.all(x["ps"], "answer", at("answer"), sid=sid, b=b, proofs=dict(zip(x["S"], out)))

    def sign(c, x, blocks, msg, count=None):
        """Binds these blocks to one message in one round, and calls passing attempts of different blocks until one signs."""
        ys = [y for y in [c.bind(x, b, msg) for b in blocks] if y and y["in"]]
        for y in sorted(ys, key=lambda y: y["in"][0]):
            k = y["in"][0][1]
            z = c.call(x, y, k)
            if count is not None:
                count["calls"] += 1
            if z and c.net.ar.combine(c.net.seen.keys[x["g"]][1], x["row"], y["picks"][k], z, msg):
                return True
        return False
