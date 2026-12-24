"""The signers of the variants and the outside evaluator, for graupel_variants_toy.py. Each named rule is a row of the table of plays there; the rules of Tables A to C of proofs/graupel-variants.md are those of Trial, Paired and Checked."""
from _graupel_variants_base import *


class Trial(Signer):
    """Table A: the trial of the lock, once for a key."""

    @step("task")
    def p1(s, task):
        s.need(trial_passed="trial" in s.marks)
        return s.start(task)

    @step("task")
    def t1(s, task):
        s.need(trial_once="tried" not in s.marks)
        out = s.start(task, "trial task")
        s.b["next"] = "t3"
        return out

    @step("ops")
    def p3(s, ops):
        b = s.turn(["p3"], "end", "trial coin" if s.b and s.b["at"] == "t3" else None)
        read = s.w.named("trial view")
        s.base("not held", not read or "trial" in s.marks)
        s.coin(ops, s.marks.get("trial") if read else None), s.evaluate()
        return s.convert(sorted(b["cts"]))

    @step("ops", "B?")
    def t3(s, ops, B=None):
        b = s.turn(["t3"], "t4")
        s.coin(ops)
        s.need(trial_again="tried" not in s.marks)
        s.marks["tried"] = True
        B = s.formed("trial matrices", H("trial", b["sid"]), B)
        cts = [s.w.switch(s.K, row, const(1), B, 0) for row in s.table()[2:4]]
        out = [s.w.share(s.K, s.i, b["S"], ct) + p for ct, p in zip(cts, s.pad(2, "trial", b["sid"], cth(*cts)))]
        b["mine"] = [s.w.val(a) for a in out]
        return out

    @step("entries")
    def t4(s, entries):
        b = s.turn(["t4"], "over")
        s.test(trial_entry=s.own(entries, b["mine"]), trial_sums=all(sum(e[n] for e in entries) % PRIME for n in range(2)))
        s.marks["trial"], s.b = H("entries", b["sid"], entries), None
        return True


class Paired(Signer):
    """Table B: two secrets for the value and two for the verdict, with offsets 2 and 5."""

    def terms(s, j, v, ctb):
        ct = {"whole": const(0), "products": const(E1)}.get(s.w.fault, s.b["held"][j]["ctv"])
        at = s.b["cts"][j]
        return [(mix((1, ct), (1, const(2 - v))), 2, v), (mix((-1, ct), (1, const(5 + v))), 5, v), (verdict_ct(at, v, 2, 3), 2, None), (verdict_ct(at, v, 5, 4), 5, None)]

    @step("vs")
    def r3(s, vs):
        s.turn(["r3"], "r1")
        s.test(paired_zero=all(vs.values()), paired_constant=E1 not in vs.values())
        return s.locks(vs, lambda j: None)


class Checked(Signer):
    """Table C: rounds 2 to 5, and the further response."""

    def body(s, j, n, cts, view):
        a = s.b["held"][j]
        a["op", n] = s.draw("opener", n, j, view) if s.w.named("own openers") else a["op"]
        a["cm", n], body = s.hide(a["op", n], [x for f, ct in enumerate(cts) for x in s.opened(ct, (n, f), j, view if s.w.named("round views") else s.b["bid"])], "round", n, j)
        return a["cm", n], body

    def lists(s, n, cms, sums):
        b = s.b
        s.base("form", cms.keys() == sums.keys() == set(b["J"]))
        s.test(own_commitment=all(s.own(cms[j], b["held"][j]["cm", n]) for j in b["J"]))
        b["cms", n], b["sums", n] = cms, sums

    def sums(s, n, ops):
        b = s.b
        s.base("form", ops.keys() == set(b["J"]) and all(len(ops[j]) == len(b["S"]) for j in ops))
        s.test(own_opener=all(s.own(ops[j], b["held"][j]["op", n]) for j in b["J"]), openers_open=all(s.opens(b["cms", n][j], ops[j], "round", n, j) for j in b["J"]))
        return {j: s.bare(b["sums", n][j], ops[j], "round", n, j)[::2] for j in b["J"]}

    @step("ops")
    def r2(s, ops):
        b, out = s.turn(["r2"], "r3"), {}
        s.pick(ops), s.values()
        for j in b["J"]:
            at, c = b["cts"][j], b["held"][j]["c"]
            av = const(0) if s.w.fault == "whole" else mix((1, at["am"]), (-c, at["au"]), (-c * c, at["aG"]), (E1, at["a"]))
            out[j] = (s.share_v(j), *s.body(j, 2, [at["a"], av], b["view2"]))
        return out

    @step("vs", "cms", "sums")
    def r3(s, vs, cms, sums):
        b, out = s.turn(["r3"], "r4", "rounds once"), {}
        s.base("form", vs.keys() == set(b["J"]))
        s.lists(2, cms, sums)
        s.test(above_zero=all(v > 0 for v in vs.values()), below_modulus=all(v < PRIME for v in vs.values()), not_constant=E1 not in vs.values())
        b["vs"], b["view3"], off = vs, H("view three", b["view2"], vs, cms, sums), {"low": -1, "high": 1}.get(s.w.fault, 0)
        for j in b["J"]:
            at = b["cts"][j]
            cts = [at["be"], verdict_ct(at, vs[j], 2 + off, 3 + off, "bh"), verdict_ct(at, vs[j], 5 + off, 4 + off, "bh")]
            t = s.w.truth[next(iter(s.w.phase(s.K, at["x"][0]).c))]
            if span(vs[j]) % CELLS != span(s.w.true_v(t, b["held"][j]["c"])) and not s.corrupt:
                s.w.verdicts.append([s.w.phase(s.K, ct) for ct in cts[:2]])
            out[j] = (b["held"][j]["op", 2], *s.body(j, 3, cts, b["view3"]))
        return out

    @step("ops", "cms", "sums")
    def r4(s, ops, cms, sums):
        b = s.turn(["r4"], "r5", "rounds once")
        got = s.sums(2, ops)
        s.lists(3, cms, sums)
        s.test(value_check=all(got[j][0] * b["vs"][j] % PRIME == got[j][1] for j in b["J"]))
        b["view4"] = H("view four", b["view3"], ops, cms, sums)
        return {j: b["held"][j]["op", 3] for j in b["J"]}

    def send(s, j):
        b = s.b
        if j not in b["held"]:
            raise Refused("not held")
        out = {j: s.response(j, b["view5"] if s.w.named("round views") else b["bid"], None)}
        b["wait"] = [k for k in b["wait"] if k != j]
        del b["held"][j]
        b["at"] = "more" if b["wait"] else "r1"
        return out

    @step("ops")
    def r5(s, ops):
        b = s.turn(["r5"], "more", "rounds once")
        got = s.sums(3, ops)
        b["view5"] = H("view five", b["view4"], ops)
        b["wait"] = [j for j, (x, y, z) in sorted(got.items()) if (2 * x % PRIME == y or not s.w.named("first list")) and (5 * x % PRIME == z or not s.w.named("second list"))]
        if s.w.named("erase failed"):
            [b["held"].pop(j) for j in b["J"] if j not in b["wait"]]
        b["at"] = "more" if b["wait"] else "r1"
        return s.send(b["wait"][0]) if b["wait"] else {}

    @step("word", "j?")
    def more(s, word, j=None):
        b = s.turn(["more"], "more")
        return s.send(s.formed("least passed", b["wait"][0] if b["wait"] else None, j)) if word == "next" else s.abandon()


class Spare(Signer):
    """The coin form: m parties draw the coin, and a set of V or more of them converts and signs."""

    @step("ops")
    def p3(s, ops):
        b = s.turn(["p3"], "set")
        s.coin(ops), s.evaluate()
        b["M"], b["root"], b["n"] = b["S"], b["bid"], -1
        return b["bid"]

    @step("S", "n", "J")
    def rename(s, S, n, J):
        b = s.b
        s.base("no batch", b is not None and "M" in b, True)
        s.need(no_session=b["at"] in ("set", "end", "r1"), set_rises=rising(S), set_holds=s.i in S, set_inside=set(S) <= set(b["M"]),
               set_size=2 * len(S) >= len(b["M"]) + s.group["T"], number_rises=n > b["n"], list_unused=bool(J) and rising(J) and set(J) <= b["cts"].keys() - b["used"])
        s.table()
        old = {} if s.w.named("erase name") else b.get("held", {})
        b["S"], b["n"], b["listed"] = S, n, J
        b["at"] = "end" if s.w.named("end due") or b["at"] not in ("r2", "r3") else b["at"]      # without the rule an open session keeps its step
        b["bid"] = H("name", b["root"] if s.w.named("name holds bid") else None, S if s.w.named("name holds set") else None, n, J)
        b.pop("view0", None), b.pop("wcm", None)
        b["used"] = b["used"] if s.keeps("marks last") else set()
        out = s.convert(J)
        b["held"] = old | b["held"]
        s.disk["batch"] = None if s.keeps("memory only") else {k: dict(v) if k == "held" else set(v) if k == "used" else v for k, v in b.items()}
        return out

    def restart(s): s.b = s.disk.get("batch")

    @step("cms", "sums")
    def end(s, cms, sums):
        now = s.b and s.b["at"]
        b = s.turn(["end"], "r1" if now == "end" else now, "end first")
        return s.ending(b, cms, sums)

    @step("bid", "J", "msg")
    def r1(s, bid, J, msg):
        b = s.b or {}
        s.need(end_first="view0" in b or "listed" not in b)
        s.base("C8", set(J) <= set(b.get("listed", J)), True)
        out = s.opening(bid, J, msg, ["r1", "end"])
        b["of r1"] = b["S"], b["bid"]
        return out

    def as_opened(s, f, **msg):
        """R2 and R3 run on the set and name of R1."""
        b = s.b or {}
        now = b.get("S"), b.get("bid")
        b["S"], b["bid"] = b.get("of r1", now) if s.w.named("name of r1") else now
        try:
            return f(s, **msg)
        finally:
            b["S"], b["bid"] = now

    def r2(s, **msg): return s.as_opened(Signer.r2, **msg)
    def r3(s, **msg): return s.as_opened(Signer.r3, **msg)


def string(w, step_, sid, n, bid, j, c, v, body):
    """The string under a tag, in one layout for the three steps, with 0 at the places that a step does not fill."""
    f = lambda rule, x: x if w.named(rule) else 0
    return H("evaluated", f("tag step", step_), f("tag sid", sid), f("tag block", n), f("tag bid", bid), f("tag attempt", j), f("tag c", c), f("tag v", v), body)


def digests(block):
    rest = [{k: v for k, v in at.items() if k != "x"} for at in block]
    return dict(x=[[(half(a), half(b)) for a, b in at["x"]] for at in block], rest=cth(*flat(rest)), bounds=[at["bound"] for at in block])


class Server(Party):
    """The outside evaluator: it holds a record and a table for each key, and keeps nothing between requests."""

    def __init__(s, w, n, corrupt=False):
        super().__init__(w, "evaluator %d" % n, corrupt)
        s.n, s.rec, s.spoil = n, {}, False
        s.sk, s.vk = w.pair("sig")
        w.tell(*[s.sk] * corrupt)

    @step("group", "window", "table", "tags")
    def take(s, group, window, table, tags):
        kid = H("key", group)
        s.need(one_record=kid not in s.rec, form_in_key=H("form", "served", window) == group["form"])
        if not (all(tag_entry(s.net, k, s.n, i) == group["tags"][s.n, i] for i, k in tags.items()) if group["tags"] else s.vk == group["keys"][s.n]):
            raise Refused("own entry")
        s.rec[kid] = dict(window=window, table=list(table), tags=tags)
        s.net.tell(*[k for k in tags.values() if s.corrupt])
        return True

    def tag(s, group, text):
        tags, text = s.rec.get(H("key", group), {}).get("tags"), b"" if s.spoil else text
        return (s.n, {i: H("tag", tag_key(k, s.n, i), text) for i, k in tags.items()} if tags else s.net.sign(s.sk, text))

    def batch(s, group, task, cms, coin, sid, bid):
        s.need(server_table=H("key", group) == task["kid"])
        if H("key", group) not in s.rec:
            raise Refused("no record")
        th = H("table", [H("piece", p) for p in s.rec[H("key", group)]["table"]])
        s.need(server_C0=th == group["th"])
        own = H("session", H("task", task), task["S"], cms, coin, None)
        sid = own if s.keeps("server forms sid") or sid is None else sid
        blocks = [s.net.eval(th, H("block", "served", coin, n)) for n in range(task["blocks"])]
        own = H("batch", "served", sid, [digests(bl) for bl in blocks])
        return sid, own if s.keeps("server forms bid") or bid is None else bid, blocks, th

    @step("group", "task", "cms", "coin", "sid?")
    def blocks(s, group, task, cms, coin, sid=None):
        sid, _, blocks, _ = s.batch(group, task, cms, coin, sid, None)
        return [dict(x=[at["x"] for at in bl], digests=digests(bl), tags=[s.tag(group, string(s.net, "block", sid, n, 0, 0, 0, 0, digests(bl)))]) for n, bl in enumerate(blocks)]

    @step("group", "task", "cms", "coin", "j", "c", "v", "sid?", "bid?")
    def attempt(s, group, task, cms, coin, j, c, v, sid=None, bid=None):
        """The ciphertext of v if the request holds no value, and else that of the verdict."""
        _, bid, blocks, th = s.batch(group, task, cms, coin, sid, bid)
        at = blocks[j // 2][j % 2]
        ct = value_ct(at, s.net.tables[th]["gct"], c) if v is None else verdict_ct(at, v, window=s.rec[H("key", group)]["window"])
        d = (half(ct[0]), half(ct[1]))
        return dict(ct=ct, digests=d, tags=[s.tag(group, string(s.net, "value" if v is None else "verdict", 0, 0, bid, j, c, v or 0, d))])


class Served(Signer):
    """With the outside evaluator, the signer keeps the first pieces of the table and takes tagged halves."""

    def __init__(s, w, K, group, table, rec):
        super().__init__(w, K, group, table, rec)
        s.base("record", H("form", rec["form"], WINDOW) == group["form"] and all(tag_entry(w, v, e, s.i) == group["tags"][e, s.i] for e, v in rec["tags"].items()))
        s.disk = dict(table=list(table[:-1]), digests=[H("piece", p) for p in table])

    def table(s):
        t, d = s.disk["table"], s.disk["digests"]
        s.test(digest_list=H("table", d) == s.group["th"], pieces=all(H("piece", p) == d[n] if s.keeps("piece place") else H("piece", p) in d for n, p in enumerate(t)))
        return t

    def vouched(s, tags, text, keys):
        keys = s.formed("evaluator keys", s.group["keys"], keys)
        true = lambda e, t: t.get(s.i) == H("tag", tag_key(s.rec["tags"].get(e), e, s.i), text) if s.group["tags"] else s.w.valid(keys[e], t, text)
        good = [e for e, t in tags if 0 <= e < len(keys) and true(e, t)]
        s.test(distinct_evaluators=rising([e for e, _ in tags]), tags=len(good) > (s.group["f"] if s.keeps("count of tags") else 0))

    @step("ops", "blocks", "keys?")
    def p3(s, ops, blocks, keys=None):
        b = s.turn(["p3"], "end")
        s.coin(ops)
        s.base("form", len(blocks) == b["task"]["blocks"])
        least, b["cts"] = s.i == min(b["S"]), {}
        for n, bl in enumerate(blocks):
            d = bl["digests"]
            s.vouched(bl["tags"], string(s.w, "block", b["sid"], n, 0, 0, 0, 0, d), keys)
            at = lambda k, p, h: half(bl["x"][k][p][h]) == d["x"][k][p][h] if s.keeps("half place") else half(bl["x"][k][p][h]) in [y[h] for x in d["x"] for y in x]
            s.test(halves=all(at(k, p, 1) for k in range(2) for p in range(2)), first_halves=not least or all(at(k, p, 0) for k in range(2) for p in range(2)), tagged_bounds=max(d["bounds"]) < LOUD)
            b["cts"] |= {2 * n + k: dict(x=[(c0 if least else 0, c1) for c0, c1 in bl["x"][k]]) for k in range(2)}
        b["bid"] = H("batch", s.rec["form"], b["sid"], [bl["digests"] for bl in blocks])
        return s.convert(sorted(b["cts"]))

    def taken(s, cts, step_, vs, keys):
        b = s.b
        s.base("form", cts.keys() == set(b["J"]))
        for j, x in cts.items():
            s.vouched(x["tags"], string(s.w, step_, 0, 0, b["bid"], j, b["held"][j]["c"], vs[j], x["digests"]), keys)
            s.test(halves=(half(x["ct"][0]), half(x["ct"][1])) == tuple(x["digests"]))
        return {j: x["ct"] for j, x in cts.items()}

    @step("ops", "cts", "keys?")
    def r2(s, ops, cts, keys=None):
        b = s.turn(["r2"], "r3")
        s.pick(ops)
        for j, ct in s.taken(cts, "value", dict.fromkeys(b["J"], 0), keys).items():
            b["held"][j]["ctv"] = ct
        return {j: s.share_v(j) for j in b["J"]}

    @step("vs", "cts", "keys?", "ctv?")
    def r3(s, vs, cts, keys=None, ctv=None):
        b = s.turn(["r3"], "r1")
        s.base("C10", vs.keys() == set(b["J"]))
        got = s.taken(cts, "verdict", vs, keys)
        for j in b["J"]:
            b["held"][j]["ctv"] = s.formed("kept value", b["held"][j]["ctv"], ctv and ctv[j])
        return s.locks(vs, got.get)
