"""Hosts and readers for nunatak_hosts_inputs.py, with the tests of Tables E and F of proofs/nunatak.md.

A piece is a pair (x, y) of linear forms with the image 7x + y, which stands for A s1 + s2. The public key is the image of the key, so the key shows once the view fixes its x.
A run has the rounds of an import, on an ideal KEM. A generation takes its pieces from the pair keys, with no digits and no proofs.
A test of the crate, or one with no play, has no switch and no row. It raises Refused("base"), or a name of its own in the last two rounds of a run. A write whose rule is dropped waits for a later step or never comes, and a restart loses what is not yet written.
"""
import functools

from _second_seeds_parties import World, base
from _inputs_kit import *

img = lambda p: p[0] * 7 + p[1]
add = lambda *ps: (sum((p[0] for p in ps), Lin(0)), sum((p[1] for p in ps), Lin(0)))
others = lambda i: [j for j in range(3) if j != i]
tr_of = lambda pk: H("tr", pk)


def test(name, ok):
    if not ok:
        raise Refused(name)


class Land(World):
    """Signing is ideal. An honest signer tests that the piece which it lacks equals the dealer's, which stands for the key tags. Two signers on matching pair keys give a signature if their pieces sum to a short key.
    On another sum with the right image a corrupt signer reads its peer's pieces. This step stands for the many releases that the specification asks for (Import)."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.shorts, n.drawn, n.table, n.dealt, n.signed, n.macs = [], set(), {}, {}, [], None
        n.notes = n.timers = False      # a note before each load of a copy; timers on open handings and runs

    def short(n, k): return k in n.shorts or len(k[0].c) == 3 and set(k[0].c) <= n.drawn and set(k[0].c.values()) == {1}

    def close_run(n, run):
        got = n.table.pop(run, [])
        if len(got) != 2 or got[0]["i"] == got[1]["i"]:
            return False
        a, b = got
        k, d = add(*a["pieces"].values(), b["pieces"][a["i"]]), 3 - a["i"] - b["i"]
        if a["pieces"][d] != b["pieces"][d] or any(x["pieces"][y["i"]] != n.dealt[run, d][y["i"]] for x, y in ((a, b), (b, a)) if not y["bad"]) or img(k) != a["pk"] or a["msg"] != b["msg"]:
            return False
        if n.short(k):
            n.signed.append((a["pk"], a["msg"]))
            return True
        if a["bad"] or b["bad"]:
            n.show([a["pieces"], b["pieces"]])
        return False

    def maul(n, box, change):
        """A link that only hides bytes: a known shift of the plain text, with no key."""
        key, load = n.boxes[box]
        return n.seal(key, change(wire(load)))

    def mac(n, a, b): return n.macs.setdefault(frozenset((a, b)), n.rng.bytes(32))


class Stored(Party):
    later = ()

    def pair(s, kind):
        sk, pk = s.net.pair(kind)
        if s.corrupt:
            s.net.tell(sk)
        return sk, pk

    def write(s, rule, act):
        if s.keeps(rule) or s.corrupt:
            return act()
        s.later = [*s.later, act]

    def settle(s):
        acts, s.later = s.later, ()
        [a() for a in acts]

    def on(s, rule): return s.keeps(rule) or rule not in s.net.drop      # a cheater forms what the other end expects


class Reader(Stored):
    """An outsider, with the list, job and tenant of its record."""

    def __init__(s, net, name="outsider", **record):
        super().__init__(net, name)
        s.record, s.string, s.me = record, None, H("name", name)

    def ask(s):
        s.string = s.fresh() if s.on("fresh string") else bytes(32)
        return s.string

    def timeout(s):
        if s.keeps("a question ends"):
            s.string = None

    def holds(s, r, ik, to):
        if s.net.macs is None:
            return s.net.valid(ik, r["sig"], r["body"])
        return r["sig"] == H(s.net.mac(ik, to), r["body"])

    def judge(s, reports, rec, string, outside, own=None):
        at = sorted(reports)
        base(string is not None and at and set(at) <= {0, 1, 2} and all(s.holds(reports[i], rec["list"][i], s.me) for i in at))
        b = [reports[i]["body"] for i in at] + ([own] if own else [])
        base(all(x["string"] == string for x in b))
        s.need(three_reports=len(b) == 3, number=all(reports[i]["body"]["i"] == i for i in at), list=all(x["list"] == rec["list"] for x in b), job=all(x["job"] == rec["job"] for x in b),
               tenant=all(x["tenant"] == rec["tenant"] for x in b), one_pk=len({tr_of(x["pk"]) for x in b}) == 1, one_sid=len({x["sid"] for x in b}) == 1,
               second_label=not outside or all(x["label"] == 2 for x in reports_of(reports)), tr_at_the_outsider=rec.get("tr") in (None, tr_of(b[0]["pk"])))
        return reports[at[-1]]["body"]["pk"]

    @step("reports")
    def take_key(s, reports):
        string, s.string = s.string, None
        return s.judge(reports, s.record, string, True)


def reports_of(reports): return [r["body"] for r in reports.values()]


def kept(f):
    """The one authentication of the store is tested first and formed anew at the end. A failure stops the host."""
    @functools.wraps(f)
    def run(s, **m):
        s.need(store_is_tested=s.tag == s.sum())
        try:
            return f(s, **m)
        finally:
            s.tag = s.sum()
    return run


class Host(Reader):
    def __init__(s, net, name, corrupt=False):
        Party.__init__(s, net, name, corrupt)
        (s.isk, s.ik), (s.lsk, s.lk) = s.pair("sig"), s.pair("sig")
        s.me, s.jobs, s.last, s.shares, s.wait, s.consents, s.gone, s.out, s.marks = s.ik, {}, {}, {}, {}, set(), {}, set(), []
        s.tag = s.sum()
        s.restart()

    def sum(s): return H("store", s.jobs, s.last, s.shares, s.consents)

    def restart(s):
        s.later, s.hands, s.runs, s.procs, s.asked, s.struck = (), {}, {}, {}, {}, set()
        if not (s.on("no own erasure") or s.corrupt):      # it cannot tell whether a reader holds all reports
            s.shares = {}
        if not (s.on("last numbers stay") or s.corrupt):
            s.last = {}
        [x.update(cleared=False) for x in s.marks]      # marks that were kept in memory only
        if s.marks or not (s.on("no own erasure") and s.on("last numbers stay")):
            s.marks, s.tag = [], s.sum()

    def expire(s):
        if s.net.timers:
            s.hands, s.runs = {}, {}

    def read(s):
        s.net.show([s.isk, s.lsk, s.shares, s.wait, s.hands, s.runs, s.procs])
        s.corrupt = True

    def say(s, kind, to, **m):
        if kind == "erased":      # the report names the owner in a field, and the link names it as an end
            m.setdefault("owner", to)
        return dict(kind=kind, key=s.lk, m=m, sig=s.net.sign(s.lsk, kind, s.lk, to, m))

    def count(s, owner, tr): return (owner if s.on("numbers for each owner") else None, tr)
    def foreign(s, tr, job): return any(tr_of(r["pk"]) == tr and (r["job"] != job or job == ("generated",)) for r in s.shares.values())

    @step("list", "i", "owner?", "tr?", "tenant?")
    @kept
    def job(s, list, i, owner=None, tr=None, tenant=None):
        base(i in range(3) and len(list) == 3 and list[i] == s.ik and len(set(list)) == 3)
        name = (owner, tr) if owner else ("generated", tenant, list)
        s.jobs[name] = dict(list=list, i=i, job=("import", owner) if owner else ("generated",), tenant=tenant)
        return name

    @step("owner")
    @kept
    def hello(s, owner):
        s.settle()
        base(any(j["job"] == ("import", owner) for j in s.jobs.values()))
        dk, e = s.pair("kem")
        s.hands[e] = dict(dk=dk, owner=owner)
        return dict(e=e, key=s.lk, sig=s.net.sign(s.lsk, "hello", s.lk, owner, e))

    @step("e", "by", "to", "i", "num", "ct", "box", "sig", "owner?")
    @kept
    def take(s, e, by, to, i, num, ct, box, sig, owner=None):
        s.settle()
        hand = s.hands.pop(e, {})      # a refused handing ends its keys
        base(hand.get("owner") == by and s.net.valid(by, sig, "handing", by, s.lk, to, i, e, num, ct, box if s.on("bytes are authentic") else None))
        x = s.net.unseal(s.net.decaps(hand["dk"], ct), box)
        who, tr = by if s.on("owner of a handing") or owner is None else owner, tr_of(x["bytes"]["pk"])
        if (who, tr) not in s.jobs and not s.keeps("job names the key"):
            s.jobs[who, tr] = next(j for j in s.jobs.values() if j["job"] == ("import", who))
        base((who, tr) in s.jobs)
        s.need(addressee_of_a_handing=(to, i) == (s.ik, s.jobs[who, tr]["i"]), number_of_a_handing=num > s.last.get(s.count(who, tr), 0))
        base(s.corrupt or not s.foreign(tr, ("import", who)))
        s.last[s.count(who, tr)] = num
        if s.on("earlier runs stop"):
            s.runs = {k: r for k, r in s.runs.items() if r["name"] != (who, tr)}
        w = dict(bytes=x["bytes"], num=num, receipt=H(x["key"], x["bytes"]))
        s.wait[who, tr] = w | dict(digest=H("waiting", (who, tr), w))
        return True

    @step("name", "job?")
    @kept
    def begin(s, name, job=None):
        s.settle()
        base(name in s.jobs and (name[0] == "generated" or name in s.wait))
        w, J = None, s.jobs[name if s.on("job of the handing") or job is None else job]
        if name[0] != "generated":
            w = dict(s.wait.pop(name) if s.on("one run") and not s.corrupt else s.wait[name])
            digest = w.pop("digest")
            s.need(digest_of_waiting_bytes=digest == H("waiting", name, w))
        rid, kem = s.fresh(), {j: s.pair("kem") for j in range(J["i"] + 1, 3)}
        s.runs[rid] = dict(name=name, J=J, w=w, dk={j: k[0] for j, k in kem.items()}, b0=(rid, {j: k[1] for j, k in kem.items()}))
        return s.runs[rid]["b0"]

    def run(s, rid):
        s.settle()
        base(rid in s.runs)
        r = s.runs.pop(rid)      # a refusal stops the run
        return r, r["J"]["i"]

    @step("rid", "b0")
    @kept
    def bind(s, rid, b0):
        r, i = s.run(rid)
        r["b0s"] = [r["b0"] if j == i else b0[j] for j in range(3)]
        r["rd"], sent = H("run", r["J"]["job"][0], r["J"]["list"], r["b0s"]), {j: s.net.encaps(b0[j][1][i], s.fresh()) for j in range(i)}
        r["ss"], r["b1"] = {j: x[1] for j, x in sent.items()}, {j: x[0] for j, x in sent.items()}
        s.runs[rid] = r
        return dict(i=i, rd=r["rd"], b1=r["b1"], sig=s.net.sign(s.isk, "bound", i, r["rd"], r["b1"]))

    def box(s, r, j, step, load): return s.net.seal(s.net.F(r["K"][3 - r["J"]["i"] - j], step, r["J"]["i"]), load)
    def unbox(s, r, j, step, box): return s.net.unseal(s.net.F(r["K"][3 - r["J"]["i"] - j], step, j), box)

    @step("rid", "bd")
    @kept
    def open(s, rid, bd):
        r, i = s.run(rid)
        base(s.corrupt or all(bd[j]["i"] == j and bd[j]["rd"] == r["rd"] and s.net.valid(r["J"]["list"][j], bd[j]["sig"], "bound", j, r["rd"], bd[j]["b1"]) for j in others(i)))
        ss = r.pop("ss") | {j: s.net.decaps(dk, bd[j]["b1"][i]) for j, dk in r.pop("dk").items()}
        r["sid"] = H("sid", r["J"]["job"][0], r["b0s"], [r["b1"] if j == i else bd[j]["b1"] for j in range(3)])
        r["K"] = {3 - i - j: s.net.F(ss[j], r["sid"], "pair") for j in others(i)}
        if r["w"]:
            r["pieces"] = dict(zip(others(i), r["w"]["bytes"]["pieces"]))
        else:
            r["pieces"] = {J: (s.net.one(K, "x"), s.net.one(K, "y")) for J, K in r["K"].items()}
            s.net.drawn.update(*(p[0].c for p in r["pieces"].values()))
        s.runs[rid] = r
        return {j: s.box(r, j, "open", img(r["pieces"][j]) if i == (j + 1) % 3 else H(r["K"][3 - i - j], img(r["pieces"][j]))) for j in others(i)}

    @step("rid", "boxes")
    @kept
    def echo(s, rid, boxes):
        r, i = s.run(rid)
        value, tag = (s.unbox(r, j % 3, "open", boxes[j % 3]) for j in (i + 1, i + 2))
        test("the tag on the image", s.corrupt or tag == H(r["K"][(i + 1) % 3], value))
        r["pk"] = value + img(add(*r["pieces"].values()))
        test("the test of pk", s.corrupt or not r["w"] or r["pk"] == r["w"]["bytes"]["pk"])
        s.runs[rid] = r
        return {j: s.box(r, j, "echo", (H("echo", i, r["sid"], r["pk"], r["pieces"][3 - i - j]), H(s.net.F(r["K"][j], "salt"), r["pieces"][j]))) for j in others(i)}

    @step("rid", "boxes")
    @kept
    def keep(s, rid, boxes):
        r, i = s.run(rid)
        got = {j: s.unbox(r, j, "echo", boxes[j]) for j in others(i)}
        test("the echo", s.corrupt or all(got[j][0] == H("echo", j, r["sid"], r["pk"], r["pieces"][3 - i - j]) for j in got))
        test("the piece hashes", s.corrupt or len({g[1] for g in got.values()}) == 1)
        J, w, tr = r["J"], r["w"] or {}, tr_of(r["pk"])
        s.need(one_record=not s.foreign(tr, J["job"]))
        base(r["sid"] not in s.shares)
        if not (s.on("replaces nothing") or s.corrupt):
            s.shares = {k: x for k, x in s.shares.items() if tr_of(x["pk"]) != tr}
        x = dict(J, sid=r["sid"], pk=r["pk"], K=r["K"], pieces=r["pieces"], num=w.get("num"), receipt=w.get("receipt"), cleared=False)
        if s.on("stored before a report"):
            s.shares[x["sid"]] = x
        else:      # it answers from memory until the write comes
            s.procs[x["sid"]] = x
            s.later = [*s.later, lambda: s.shares.__setitem__(x["sid"], x)]
        return x["sid"]

    def share(s, sid):
        x = s.shares.get(sid) or (s.procs.get(sid) if not s.on("stored before a report") else None) or (s.gone.get(sid) if not s.on("held now") else None)
        base(x)
        return x

    @step("by", "to", "tr", "void", "num", "sig", "owner?")
    @kept
    def order(s, by, to, tr, void, num, sig, owner=None):
        s.settle()
        base(s.net.valid(by, sig, "order", by, s.lk if s.on("ends of an order") else None, to, tr, void, num))
        who = by if s.on("owner of an order") or owner is None else owner
        s.need(addressee=to == s.ik, number_of_an_order=num > s.last.get(s.count(who, tr), 0))
        s.last[s.count(who, tr)] = max(num, s.last.get(s.count(who, tr), 0))
        hit = lambda n: (n or 0) <= void or not s.on("void number")
        gone = [k for k, x in s.shares.items() if tr_of(x["pk"]) == tr and (x["job"] == ("import", who) or not s.on("job names the owner")) and hit(x["num"])]
        held = gone or (who, tr) in s.wait or any(r["name"] == (who, tr) for r in s.runs.values())
        s.gone.update({k: {f: v for f, v in s.shares[k].items() if f not in ("K", "pieces")} for k in gone})
        s.write("erased before the report", lambda: [s.shares.pop(k) for k in gone])
        for rule, at, keep in (("process goes", "procs", lambda k, x: k not in gone), ("runs go", "runs", lambda k, x: x["name"] != (who, tr) or not hit(x["w"]["num"])),
                               ("waiting bytes go", "wait", lambda k, x: k != (who, tr) or not hit(x["num"])), ("torn bytes go", "wait", lambda k, x: x["digest"] == H("waiting", k, {f: v for f, v in x.items() if f != "digest"})),
                               ("open handings go", "hands", lambda k, x: x["owner"] != who)):
            if s.on(rule):
                setattr(s, at, {k: x for k, x in getattr(s, at).items() if keep(k, x)})
        if not (held or s.on("report with nothing held")):
            return None
        return s.say("erased", by if s.on("ends of an erasure") else None, owner=who if s.on("owner in an erasure") else None, tr=tr if s.on("key in an erasure") else None, num=num)

    def body(s, x, string, label): return dict(label=label, i=x["i"], list=x["list"], job=x["job"], tenant=x["tenant"], pk=x["pk"], sid=x["sid"], string=string)
    def seal(s, b, to): return dict(body=b, sig=s.net.sign(s.isk, b) if s.net.macs is None else H(s.net.mac(s.ik, to), b))

    @step("sid", "string", "to")
    @kept
    def report(s, sid, string, to):
        x = s.share(sid)
        return s.seal(s.body(x, string, 2 if x["cleared"] or s.corrupt or not s.on("label follows the mark") else 1), to)

    @step("sid")
    @kept
    def question(s, sid):
        s.share(sid)
        s.asked[sid] = s.ask()
        return s.asked[sid]

    @step("sid", "reports", "give?")
    @kept
    def clear(s, sid, reports, give=False):
        x, string = s.share(sid), s.asked.pop(sid, None)
        base(x["i"] not in reports and (x["cleared"] or not give))
        s.judge(reports, x, string, give and s.keeps("gives out as an outsider"), s.body(x, string, 2))
        x["cleared"] = True
        s.settle() if s.on("the mark is stored") or s.corrupt else s.marks.append(x)      # the write of the mark also stores the share
        if give:
            s.out.add(sid)
        return True

    @step("by", "num")
    @kept
    def receipt(s, by, num):
        at = [x for k in {*s.shares, *s.procs} for x in [s.share(k)] if x["job"] == ("import", by) and x["num"] == num]
        base(at)
        s.need(cleared_for_the_owner=any(x["cleared"] for x in at))
        x = max(at, key=lambda x: x["cleared"])
        return s.say("stored", by, num=num, receipt=x["receipt"], sid=x["sid"], list=x["list"])

    @step("sid", "msg")
    @kept
    def consent(s, sid, msg): s.consents.add((sid if s.on("consent names the share") else tr_of(s.share(sid)["pk"]), msg))

    @step("sid", "run")
    @kept
    def join(s, sid, run):
        s.settle()
        base(sid in s.shares)
        s.need(cleared_before_use=s.shares[sid]["cleared"])
        x = s.procs.setdefault(sid, dict(s.shares[sid]))
        s.net.dealt[run, x["i"]] = x["pieces"]
        return {j: H(x["K"][3 - x["i"] - j], "join", run, x["i"]) for j in others(x["i"])}

    @step("sid", "run", "msg", "tags")
    @kept
    def release(s, sid, run, msg, tags):
        base(sid in s.procs)
        x = s.procs[sid]
        c = (sid if s.on("consent names the share") else tr_of(x["pk"]), msg)
        base(s.corrupt or c in s.consents - s.struck and all(tags[j] == H(x["K"][3 - x["i"] - j], "join", run, j) for j in others(x["i"])))
        s.consents.discard(c) if s.on("struck on disk") else s.struck.add(c)
        s.net.table.setdefault(run, []).append(dict(i=x["i"], pieces=x["pieces"], pk=x["pk"], msg=msg, bad=s.corrupt))
        return True
