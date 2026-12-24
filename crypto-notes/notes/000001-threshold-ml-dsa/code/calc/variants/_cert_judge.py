"""Parts of certificates_inputs.py: the judge, and what follows a failure."""
from _cert_lead import *


class Judge(Party):
    def __init__(s, net, file): Party.__init__(s, net, "judge"); s.file = file

    def form(s, ok):
        if not ok:
            raise Refused("form")

    def read(s, m, steps, who, to, dg=0, id=0):
        """The body of m, signed in this batch at one of these steps by a party of who. dg = 0 takes the digest that the message names."""
        s.form(m["step"] in steps and m["frm"] in who and m["to"] in to)
        m = dict(m, id=(s.id if s.keeps("one identifier") else m["id"]) if id == 0 else id, dg=m["dg"] if dg == 0 else dg)
        s.need(judge_signature=signed(s.net, s.p.file, m))
        return m["body"]

    def path(s, t, place, v, said=None): s.need(judge_path=t.get(place if said is None or s.keeps("judge place") else said) == H("leaf", place if said is None or s.keeps("judge place") else said, v))
    def row(s, x): s.form(shaped(x[0], (s.p.r, s.p.L * s.p.nb)) and shaped(x[1], (s.p.d + 1, s.p.r)))

    @step("cert")
    def judge(s, cert):
        c, task = cert, cert["task"]
        file = s.file if s.keeps("file of the judge") else c.get("file", s.file)
        s.need(task_names_file=task["file"] == H("file", file), judge_tests_task=lambda: all(task_tests(file, task).values()))
        s.forms = (file["width"] if s.keeps("width at the judge") else c.get("width"), file["echo"] if s.keeps("forms at the judge") else c.get("echo"))
        s.p, s.th = Plan(s.net, file, task, *s.forms), task_hash(s.net, task)
        s.form(list(c["hashes"]) == list(c["nonces"]) == s.p.all)
        s.id = name(s.th, c["hashes"], c["nonces"])
        return getattr(s, "on_" + c["kind"])(c, s.p, c.get("msg"))

    def on_pair(s, c, p, m):
        x, pair = s.read(m, ["run keys"], p.all, ["all"], s.id), two(m["frm"], c["peer"])
        s.form(pair in p.file["pairs"] and c["peer"] in x)
        s.need(pair_hash=H("pair", pair, c["key"]) == p.file["pairs"][pair])
        return m["frm"] if x[c["peer"]] != run_hash(s.net, s.id, pair, m["frm"], run_key(s.net, pair, c["key"], s.id)) else None

    def on_replay(s, c, p, m):
        e, seeds, run = m["frm"], c["seeds"], c["run"]
        s.form(list(seeds) == p.all and e in p.all and set(run) == {two(a, o) for a in p.H for o in p.all if o != a})
        s.need(seeds_fit=all((seed_hash("seed", a, c["nonces"][a], x[0]), seed_hash("kappa", a, c["nonces"][a], x[1]) if a in p.V else None) == tuple(c["hashes"][a]) for a, x in seeds.items()))
        s.need(steps_after_name=m["step"] not in ("hash", "hashes", "nonce", "nonces"), run_lists_are_inputs=m["step"] != "run keys")
        if s.keeps("run keys fit"):
            x = s.read(c["list"], ["run keys"], [e], ["all"], s.id)
            s.need(run_keys_fit=x == {o: run_hash(s.net, s.id, two(e, o), e, run[two(e, o)]) for o in p.all if two(e, o) in run})
        memo = s.net.__dict__.setdefault("replays", {})
        key = H(s.id, seeds, run, s.forms)
        if key not in memo:
            net = World(0, s.net.drop)
            net.void = s.net.void
            nodes = {a: (Lead if a == p.co else Holder)(net, a, [dict(file=p.file, name=p.task["file"])], given=dict(nonce=c["nonces"][a], seed=x[0], kappa=x[1], hello=c["hashes"][a], run=run, forms=s.forms)) for a, x in seeds.items()}
            r = Run(net, nodes[p.co], nodes, nodes[p.co].own(p.task), use={} if s.net.has("file in task") else {a: p.task["file"] for a in nodes})
            r.upto("passed")
            memo[key] = {y: v for a in nodes.values() for y, v in a.log.items()}
        s.form((m["step"], e, m["to"]) in memo[key])
        dg, body, root = memo[key][m["step"], e, m["to"]]
        x = s.read(m, [m["step"]], [e], [m["to"]], dg if s.keeps("digest of the replay") else 0, s.th if dg is None else 0)
        s.need(root_of_reply=root is None or m["root"] == root)
        return None if same(x, body) else e

    def on_key(s, c, p, m):
        (kind, a), t, t2 = m["step"], c["t"], c["t2"]
        x = s.read(m, [("row", a), ("sum", a)], p.S if kind == "row" else [p.co], [p.co] if kind == "row" else p.S, H(t2))
        v, j = m["to"], m["frm"] if kind == "row" else None
        s.form(a in p.ring.rows and shaped(x["M"], (p.ring.rows[a],)) and shaped(x["tags"], (p.parts[a], p.T + 1, p.r) if j else (p.parts[a], p.r)) and shaped(c["delta"], (p.k, p.L, p.nb)))
        sl, _, _, leaves = p.key(v, c["kappa"], s.id)
        s.path(t2, "dg", H(t))
        s.need(root_of_key=t.get(("root", v)) == H("leaf", ("root", v), H(leaves)))
        [s.path(t, ("cor", v, j, y), c["cor"][y], c.get("places", {}).get(y)) for y in (a, "U")]
        s.path(t2, ("delta", j) if j else "delta", c["delta"])
        att, ch = x["names"][1] if s.net.has("names attempt") else c["att"], x["c"] if s.keeps("challenge at the judge") else c.get("c", x["c"])
        s.form(0 <= att < p.k * p.G and (a != 2 or shaped(ch, (p.n,))))
        return None if passes(p, sl, c["cor"], j, a, att, ch, x["M"], x["tags"], from_slot(c["delta"], p.n) * (p.lam[j] if j else 1) % Q) else m["frm"]

    def on_complaint(s, c, p, m):
        t = c["t"]
        one, by_row = s.keeps("one digest"), c["row"]["dg"] == H(t)
        x, h, j = s.read(m, ["complaint"], p.H, p.S, H(t) if one or not by_row else 0), m["frm"], m["to"]
        row = s.read(c["row"], ["row"], [j], ["all"], H(t) if one or by_row else 0)
        s.row(row)
        s.need(complaint_holds_row=same(x["row"][1], row[1]), complaint_holds_coin=same(x["row"][0], row[0]))
        s.path(t, ("key mask", j), c["list"])
        if s.keeps("points on hashes") and (H("point", j, h, x["fs"], x["F"]) != p.file["leaves"][j, h] or H("told", s.id, j, h, "rho", x["rs"], x["rho"]) != c["list"].get(h)):
            return h
        return h if same(weigh(row[0], ((x["F"] - x["rho"]) % Q)[None])[0], at(row[1], [p.x[h]])[0]) else j

    def on_piece(s, c, p, m):
        x = s.read(m, ["piece", "pieces"], p.H if m["step"] == "piece" else [p.co], [p.co] if m["step"] == "piece" else ["all"], H(c["t"]))
        x = {m["frm"]: x[1]} if m["step"] == "piece" else x
        [s.path(c["t"], ("piece hash", h), c["hashes_"][h]) for h in p.H]
        return m["frm"] if any(H("piece hash", s.id, h, v) != c["hashes_"].get(h) for h, v in x.items()) else None

    def on_coin(s, c, p, m):
        row = s.read(c["row"], ["row"], p.S, ["all"], H(c["t"]))
        [s.path(c["t"], ("piece hash", h), c["hashes_"][h]) for h in p.H]
        s.form(list(c["pieces"]) == p.H)
        s.need(pieces_at_the_judge=all(H("piece hash", s.id, h, v) == c["hashes_"][h] for h, v in c["pieces"].items()))
        return None if same(row[0], coin(p, H(c["t"]), c["pieces"])) else c["row"]["frm"]

    def on_slots(s, c, p, m):
        x = s.read(m, ["delta"], p.S, [p.co])
        row = s.read(c["row"], ["row"], [m["frm"]], ["all"])
        s.row(row)
        s.form(shaped(x, (p.k, p.L, p.nb)))
        return None if same(at(row[1], p.sl), weigh(row[0], x)) else m["frm"]

    def on_set(s, c, p, m):
        """The judge has no rule on the signature on the set. With this bar dropped, a row that misses the set names the coordinator."""
        s.need(no_rule_on_the_set=False)
        x, row = s.read(m, ["set"], [p.co], ["all"]), s.read(c["row"], ["row"], p.S, ["all"], m["dg"])
        return None if same(at(row[1], p.sl), weigh(row[0], x["deltas"][c["row"]["frm"]])) else p.co

    def on_twice(s, c, p, m):
        x = s.read(m, ["delta", "set", "loaded"], p.S if m["step"] == "delta" else [p.co], [p.co, "all"])
        s.need(unequal_values=not same(x, s.read(c["other"], [m["step"]], [m["frm"]], [m["to"]])))
        return m["frm"]

    def on_mixed(s, c, p, m):
        x = s.read(m, ["piece"], p.H, [p.co])
        s.need(unequal_sets=x[0] != set_of(p, s.read(c["other"], ["loaded"], [m["frm"]], ["all"])))
        return m["frm"]

    def on_loaded(s, c, p, m):
        x = s.read(m, ["loaded"], [p.co], ["all"], H(c["t"]))
        s.form(set_form(p, c["set"]) and list(c["rows"]) == p.S1)
        s.need(own_rows_of_digest=x == loaded(p, H(c["t"]), c["set"], c["chi"], c["rows"]))
        d = c["set"]["deltas"]
        return None if same(c["set"]["delta"], sum(p.lam[j] * d[j] % Q for j in p.S) % Q) and all(same(at(c["rows"][j], p.sl), weigh(c["chi"], d[j])) for j in p.S) else p.co


def messages(x):
    if isinstance(x, dict) and "sig" in x and "step" in x:
        yield x
        yield from messages(x["body"])
    elif isinstance(x, (dict, list, tuple)):
        for y in x.values() if isinstance(x, dict) else x:
            yield from messages(y)


def head(r, kind, **c): return dict(c, kind=kind, task=r.task, hashes=r.b.hashes, nonces=r.b.nonces)
def verdict(r, cert): return Judge(r.net, r.p.file).judge(cert=cert)


def ask_all(r, m):
    """Hands the ask to all. It gives the openings, with None for a party that opens nothing."""
    r.opens = getattr(r, "opens", {}) | {r.co.me: m["opening"]}
    for e in r.p.all[:-1]:
        if e not in r.opens:
            x = r.nodes[e].ask(th=r.th, ask=m["ask"])
            r.opens[e] = x and x["opening"]
    return r.opens


def replays(r, **more):
    """One certificate for each signed message that travelled before the lock, also as the coordinator read it."""
    x = {e: r.opens[e]["body"] for e in r.p.all}
    said = list(messages([r.seen, r.end, list(r.opens.values()), r.b.read]))
    lists = {m["frm"]: m for m in r.b.read + list(messages(r.b.mine)) if m["step"] == "run keys"}
    run = {y: v for e in x for y, v in x[e]["run"].items()}
    return [head(r, "replay", seeds={e: (x[e]["seed"], x[e]["kappa"]) for e in x}, run=run, msg=m, list=lists.get(m["frm"]), **more) for m in said + list(messages(r.b.mine)) if m["step"] not in ("open", "ask")]


def settle(r):
    """What an honest coordinator and anyone else do after the stop. It gives the named parties and those that owe a message.
    There is no public test of a debt here. A party owes if the coordinator waits for its message, or has refused the last one."""
    kind, e, m = (r.end + (None,))[:3]
    if kind == "opening":
        r.opens = {x["frm"]: x for x in messages([r.seen, m]) if x["step"] == "open"}
        m = r.co.claim(th=r.th, frm=e, opening=m["opening"])
        kind = "ask" if m else "silent"
    if kind == "ask":
        owe = [a for a, x in ask_all(r, m).items() if x is None or a != r.co.me and not (signed(r.net, r.p.file, x) and r.co.fitting(r.b, a, x["body"]))]
        return (set() if owe else {verdict(r, c) for c in replays(r)} - {None}), owe
    if kind == "silent" and e != r.co.me and r.state(e).at == "lists" and "lists!" in r.seen:
        got = r.co.serve(th=r.th, root=r.b.root)
        kind, m = "hand", dict(hand={e: x for (o, y), x in got.items() if y == "run keys" and o != e and x["body"].get(e) != r.state(e).lists["run keys"].get(o)})
        if not m["hand"]:
            return set(), [e]
    if kind == "hand":
        keys = {a: r.nodes[a].peer(th=r.th, theirs=x) if a != r.co.me else dict(pair=r.b.rec["pair"][two(a, x["frm"])]) for a, x in m["hand"].items()}
        return {verdict(r, head(r, "pair", key=y["pair"], peer=a, msg=m["hand"][a])) for a, y in keys.items() if y} - {None}, [a for a, y in keys.items() if not y]
    if kind == "cert":
        named = verdict(r, m["cert"])
        return {named} - {None}, [] if e == r.co.me or r.co.closes(th=r.th, named=named) else [e]
    return set(), [r.co.heard if e == r.co.me else e]
