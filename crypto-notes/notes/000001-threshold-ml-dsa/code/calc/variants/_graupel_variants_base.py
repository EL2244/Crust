"""The dealer and the base signer for graupel_variants_toy.py. Tests of the base specification are always made. Only rules named in the rows of that script can be dropped."""
from _graupel_variants_world import *


class Dealer(Party):
    """It draws key, table and records. kept is what a late read of its machine finds."""

    @step("form", "T", "N", "evaluators", "f", "tags")
    def deal(s, form, T, N, evaluators, f, tags):
        w, s.kept = s.net, []
        s.need(distinct_keys=len(set(evaluators)) == len(evaluators))
        K = s.K = dict(ok=s.fresh(), seed=s.fresh(), T=T, C=set(w.C), form=form, s=w.key(), gamma=w.key(), mac=[w.key() for _ in range(N)])
        K["g"] = dict(K, ok=K["ok"] + b"g")
        K["q"] = dict(K, ok=K["ok"] + b"q")
        seed, c0, locks = w.rng.bytes(32), int(w.rng.integers(PRIME)), [w.rng.bytes(32) for _ in range({"checked": 0, "paired": 4}.get(form, 2))]
        w.map[K["ok"], H("half", seed, "s1")] = K["s"] - c0
        for n, row in enumerate(locks):
            w.rows[row] = None if w.fault == "no secret" and n == 1 else s.fresh()
        rest = w.rng.bytes(32)
        table = [(seed, c0), b"zero rows"] + locks + [rest]
        th = H("table", [H("piece", p) for p in table])
        w.tables[th], K["gct"] = K, w.encrypt(K, K["gamma"], th, "gamma")
        tag = {}
        for e in range(len(evaluators)) if tags else ():
            one = s.fresh()
            tag |= {(e, i): s.fresh() if s.keeps("tag key for each") else one for i in range(1, N + 1)}
        group = dict(T=T, N=N, th=th, keys=evaluators, f=f, form=H("form", form, WINDOW) if evaluators else None, tags={k: tag_entry(w, v, *k) for k, v in tag.items()})
        pair = {(i, j): s.fresh() for i in range(1, N + 1) for j in range(i + 1, N + 1)}
        s.kept += [] if s.keeps("erase tag keys") else list(tag.values())
        return dict(group=group, table=table, servers=[dict(group=group, window=WINDOW, table=table, tags={i: v for (n, i), v in tag.items() if n == e}) for e in range(len(evaluators))], records={i: dict(i=i, form=form, ck=s.fresh(), pairs={j: pair[min(i, j), max(i, j)] for j in range(1, N + 1) if j != i},
                                                              tags={e: v for (e, j), v in tag.items() if j == i}) for i in range(1, N + 1)})


class Signer(Party):
    def __init__(s, w, K, group, table, rec):
        super().__init__(w, rec["i"], rec["i"] in w.C)
        s.w, s.K, s.group, s.rec, s.i, s.kid, s.b, s.approved = w, K, group, rec, rec["i"], H("key", group), None, set()
        s.disk, s.marks = dict(table=list(table)), {}
        if s.corrupt:
            w.show([rec["ck"], list(rec["pairs"].values()), list(rec["tags"].values())])

    def base(s, name, holds, keep=False):
        if not (holds or s.corrupt):
            s.b = s.b if keep else None
            raise Refused(name)

    def test(s, **rules):
        try:
            s.need(**rules)
        except Refused:
            s.b = None
            raise

    def turn(s, now, then, rule=None):
        """Steps come once and in order. A message out of order changes nothing."""
        if s.b is None:
            raise Refused("no batch")
        if s.b["at"] not in now and (s.keeps(rule) if rule else not s.corrupt):
            raise Refused(rule or "order")
        s.b["at"] = then
        return s.b

    def formed(s, rule, own, copy): return own if s.keeps(rule) or copy is None else copy
    def draw(s, *a): return s.w.F(s.rec["ck"], s.i, s.b["fresh"], *a)
    def restart(s): s.b = None

    def table(s):
        s.base("C0", H("table", [H("piece", p) for p in s.disk["table"]]) == s.group["th"])
        return s.disk["table"]

    def pad(s, count, *label):
        out = [Lin()] * count
        for j in s.b["S"]:
            if j != s.i:
                out = [a + x * (1 if s.i < j else -1) for a, x in zip(out, s.w.stream(s.rec["pairs"][j], count, min(s.i, j), max(s.i, j), *label))]
        return out

    def opened(s, ct, field, j, view, K=None):
        """A padded share of a phase, and of the error under noise."""
        w, K = s.w, K or s.K
        name = (field, cth(ct)) if field in ("v", "z") or w.named("field names") else ("v", cth(s.b["held"][j]["ctv"]))
        noise = Lin() if any(e in w.loud for e, _ in ct[1]) else w.stream(s.draw("noise", name, j, view), 1)[0]
        return [a + p for a, p in zip((w.share(K, s.i, s.b["S"], ct), w.share(K, s.i, s.b["S"], ct, True) + noise), s.pad(2, name, view, j))]

    def hide(s, op, values, *label): return H("commit", s.b["bid"], s.i, op, label), [v + x for v, x in zip(values, s.w.stream(op, len(values), s.b["bid"], s.i, label))]
    def opens(s, cms, ops, *label): return len(ops) == len(cms) == len(s.b["S"]) and all(H("commit", s.b["bid"], i, o, label) == c for i, o, c in zip(s.b["S"], ops, cms))
    def bare(s, sums, ops, *label): return [(t - sum(nums(o, len(sums), s.b["bid"], i, label)[n] for i, o in zip(s.b["S"], ops))) % PRIME for n, t in enumerate(sums)]
    def own(s, items, mine): return s.i in s.b["S"] and len(items) == len(s.b["S"]) and items[s.b["S"].index(s.i)] == mine      # with no place in the set the test fails

    def start(s, task, label="task"):
        S = task["S"]
        s.table()
        s.base("C1", task["kid"] == s.kid and rising(S) and 1 <= S[0] and S[-1] <= s.group["N"] and len(S) >= s.group["T"] and s.i in S and 1 <= task["blocks"] <= 8)
        s.b = dict(at="p2", task=task, tid=H(label, task), S=S, fresh=s.fresh(), used=set())
        s.b["op"] = s.draw("coin")
        s.b["cm"] = H("coin commit", s.b["tid"], s.i, s.b["op"])
        return s.b["cm"]

    @step("task")
    def p1(s, task): return s.start(task)

    @step("cms")
    def p2(s, cms):
        b = s.turn(["p2"], s.b and s.b.get("next", "p3"))
        s.base("C2", s.own(cms, b["cm"]))
        b["cms"] = cms
        return b["op"]

    def coin(s, ops, trial=None):
        b = s.b
        s.base("C3", s.own(ops, b["op"]) and all(H("coin commit", b["tid"], i, o) == c for i, o, c in zip(b["S"], ops, b["cms"])))
        b["coin"] = H("coin", b["tid"], b["S"], b["cms"], ops)
        b["sid"] = H("session", b["tid"], b["S"], b["cms"], b["coin"], trial)

    def evaluate(s):
        b, _ = s.b, s.table()
        blocks = [s.w.eval(s.group["th"], H("block", s.rec["form"], b["coin"], n), s.rec["form"] == "checked" and not s.w.named("own keys")) for n in range(b["task"]["blocks"])]
        s.base("C4", all(at["bound"] < LOUD for bl in blocks for at in bl))
        b["bid"], b["cts"] = H("batch", s.rec["form"], b["sid"], [cth(*flat(bl)) for bl in blocks]), dict(enumerate(at for bl in blocks for at in bl))

    def convert(s, J):
        b, out = s.b, {}
        b["held"] = {}
        for j in J:
            y, y2 = (s.w.share(s.K, s.i, b["S"], ct) for ct in b["cts"][j]["x"])
            op = s.draw("opener", j, b["bid"])
            wj = y * 1234 + y2 + s.w.stream(s.draw("dither", j, b["bid"]), 1)[0] + s.pad(1, "w", b["bid"], j)[0]
            out[j] = s.hide(op, [wj], "w", j)
            b["held"][j] = dict(y=y, op=op, cm=out[j][0])
        return dict(bid=b["bid"], parts=out)

    @step("ops")
    def p3(s, ops):
        b = s.turn(["p3"], "end")
        s.coin(ops), s.evaluate()
        return s.convert(sorted(b["cts"]))

    @step("cms", "sums")
    def end(s, cms, sums): return s.ending(s.turn(["end"], "r1"), cms, sums)

    def ending(s, b, cms, sums):
        s.base("C6", cms.keys() == sums.keys() >= b["held"].keys() and all(s.own(cms[j], a["cm"]) for j, a in b["held"].items()))
        b["wcm"], b["wsum"], b["view0"] = cms, sums, H("view bodies", b["bid"], b["S"], cms, sums)
        return True

    @step("bid", "J", "msg")
    def r1(s, bid, J, msg): return s.opening(bid, J, msg, ["r1"])

    def opening(s, bid, J, msg, now, rule=None):
        b = s.b
        s.base("no batch", b is not None, True)
        s.base("C7", msg in s.approved, True)
        s.base("C8", "held" in b and bid == b["bid"] and J and rising(J) and set(J) <= b["held"].keys() - b["used"], True)
        s.turn(now, "r2", rule)
        b["used"] |= set(J)
        b["J"], b["mu"] = J, H("mu", msg)
        view = b["view1"] = H("opening view", b.get("view0"), J, b["mu"])
        e = lambda j, l: s.w.F(s.rec["pairs"][j], "view key", view, l)
        others = sorted(set(b["S"]) - {s.i})
        vkey, out = functools.reduce(xor, [e(j, s.i) for j in others]), {}
        s.w.rule([e(j, s.i) for j in others], vkey)
        for j in J:
            mask = s.w.F(vkey, "view mask", view, s.i, j)
            out[j] = xor(b["held"][j]["op"], mask)
            s.w.rule((mask, out[j]), b["held"][j]["op"])
        return dict(masked=out, parts={j: e(j, j) for j in others})

    def pick(s, ops):
        b = s.b
        s.base("C9", ops.keys() == set(b["J"]) and "wcm" in b and all(s.own(ops[j], b["held"][j]["op"]) and s.opens(b["wcm"][j], ops[j], "w", j) for j in b["J"]))
        b["view2"] = H("view openers", b["view1"], b["J"], b["S"], ops)
        for j in b["J"]:
            b["held"][j]["c"] = challenge(b["mu"], s.bare([b["wsum"][j]], ops[j], "w", j)[0])

    def values(s):
        b, _ = s.b, s.table()
        for j in b["J"]:
            b["held"][j]["ctv"] = value_ct(b["cts"][j], s.K["gct"], b["held"][j]["c"])

    def share_v(s, j):
        return s.opened(s.b["held"][j]["ctv"], "v", j, s.b["view2"])

    @step("ops")
    def r2(s, ops):
        b = s.turn(["r2"], "r3")
        s.pick(ops), s.values()
        return {j: s.share_v(j) for j in b["J"]}

    def response(s, j, view, mask):
        """The share of z, with its pad and a stream under the key mask."""
        b, a, (seed, c0) = s.b, s.b["held"][j], s.table()[0]
        if s.rec["form"] == "shared":
            z = [s.w.share(s.K["q"], s.i, b["S"], mix((a["c"], s.w.encrypt(s.K["q"], s.K["s"], "s1")))) + s.pad(1, "z", view, j)[0]]
        else:
            z = s.opened(mix((a["c"], (c0, ((H("half", seed, "s1"), 1),)))), "z", j, view)
        x = s.w.phase(s.K, b["cts"][j]["x"][0])
        s.w.sent += [] if s.corrupt else [(Lin({k: v for k, v in x.c.items() if k}), a["c"], s.K["s"])]
        z[0] = z[0] + a["y"]
        return [v + m for v, m in zip(z, s.w.stream(mask, 2, "mask z", b["bid"], j, s.i))] if mask else z

    def terms(s, j, v, ctb): return [(mix((1, s.b["held"][j]["ctv"]), (1, const(-v))), 0, v), (ctb, 0, None)]

    def locks(s, vs, ctb):
        b, w, rows, out = s.b, s.w, s.table()[2:], {}
        s.base("C10", vs.keys() == set(b["J"]) and all(0 <= v < PRIME for v in vs.values()))
        view = H("view values", b["view2"], vs)
        for j in b["J"]:
            terms = s.terms(j, vs[j], ctb(j))
            src, f = H("lock", [cth(ct) for ct, _, _ in terms]), []
            uk = s.draw("unlock", j, view, src)
            for place in b["S"]:
                t = Lin()
                for n, (ct, off, digit) in enumerate(terms):
                    B = H("matrix", b["bid"], j, b["held"][j]["c"], n, digit if not off or w.named("paired digit") else None)
                    t += w.share(s.K, s.i, b["S"], w.switch(s.K, rows[n], ct, B, place))
                    t -= w.share(s.K["g"], s.i, b["S"], w.encrypt(s.K["g"], w.product(w.rows.get(rows[n]), B, place), rows[n], B, place)) * off if off else 0
                f.append(t)
            enc = w.stream(uk, 1, "encode")[0]
            w.enc[b["bid"], j, s.i, w.val(enc)] = uk
            w.watch.append((enc, lambda uk=uk: w.tell(uk)))
            f[b["S"].index(s.i)] += enc
            out[j] = ([a + p for a, p in zip(f, s.pad(len(f), "lock", view, j, src))], s.response(j, view, uk))
            del b["held"][j]
        return out

    @step("vs")
    def r3(s, vs):
        b = s.turn(["r3"], "r1")
        return s.locks(vs, lambda j: verdict_ct(b["cts"][j], vs[j]))

    def abandon(s):
        if s.b and s.b["at"] not in ("p2", "p3", "end", "r1"):
            [s.b["held"].pop(j, None) for j in s.b["J"]]
            s.b["at"] = "r1"
