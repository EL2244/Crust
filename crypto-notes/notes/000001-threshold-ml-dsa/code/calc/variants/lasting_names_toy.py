#!/usr/bin/env python3
"""Plays for proofs/glaze-lasting-names.md and ideas/test-hidden/glaze-lasting-hardened.md, on the small model of _lasting_names.py.

Run: python3 lasting_names_toy.py
Real: sessions at degree 8 for 3 of 6 with digits of 4 bits, one pair on samples, and trees, marks, records, chains, complaints, reports, the steps of disputes and of the review, and the path after C7, all as messages.
Ideal: the deal of shares, transfers, hashes, signatures and links. The claims of Check are formed from the true slots, in place of a caller. No lattice problem is hard at this size, and nothing is signed with the threshold key.
Parties 4 and 5 are corrupt. A play works if an honest party is named, marked or held silent, if a cheater spoils a session beside an honest coordinator with no name and no silence,
if an outsider passes a review on false shares beside the signed sum of their top parts, if an honest party passes step 5 beside a long sample, if a session with no root ends as ready, if an outsider cannot name a prover that an honest verifier marked or a coordinator that relays a false sum,
if an honest party takes a tag that an outsider made, or if the adversary gets a secret: a pad key, or a sum on pads or phases of an honest pair.
The model has no wait after a refused tag, so a spoiled tag, or a false report of one, ends its session with no name once the sender has signed.
"""
import numpy as np
from scipy.optimize import linprog

import lasting_pool_toy as base
from _inputs_kit import H, Net, controls
from _lasting_names import *
from lasting_pool_toy import BAD, LONG, claims, early_err, false_sum, retag, shift, short_z


def world(n, lie=lambda j, h, rec: rec, bad=BAD, old=None):
    n.bad, n.reading = bad, "count"
    n.world = setup(n, lie, old)
    n.ps = n.world and [Named(n, i, n.world[0][i], i in bad) for i in range(N)]
    return n.world


class Run(base.Run):
    """One session with its coordinator, which keeps its own copies. Hooks change replies or the messages of corrupt parties."""

    def __init__(r, n, S, form="main", until=None, out=True, **hook):
        r.out, r.replies, r.hidden, r.silent, r.sigs, r.sums, r.named, r.calls, r.shown, r.sid = out, {}, {}, set(), {}, {}, set(), {}, [], None
        getattr(n, "world", None) or world(n)
        r.name, r.vk = n.world[0][0]["name"], n.world[0][0]["vk"]
        super().__init__(n, S, form, until=until, **hook)

    def all(r, name, msg, until=None):
        r.last = name
        out = super().all(name, msg, until)
        if any(x is None for x in out.values()):
            raise StopIteration
        if name == "check":
            r.calls[r.call[0]] = r.call[1], out
        if name.startswith("toss") and out[r.S[0]] is not True and r.judge(False).keeps("counts and ranges"):  # tags lie in no link, so a missing one makes its sender silent
            r.named |= {("silent", j) for j in r.S if set(out[j][1]) != set(r.S) - {j}}
        if name not in ("start", "done", "accept"):
            r.public("shape", replies=dict(r.replies))
        return out

    def copies(r, j, group=None):
        """The links of j as the coordinator forms them. A call has a chain of its own. With this rule dropped, calls follow in the order of arrival."""
        c, out = Chain(r.name, r.task, r.replies), []
        to = lambda x: {("to", h): y[0] for h, y in x.items()}
        op = lambda x: {("open",): x[0]}
        for name, f in (("upload", lambda x: {("ct",): x["ct"], ("cm",): x["cm"], **to(x["hand"])}), ("toss1", op), ("project", lambda x: {("z",): x}), ("toss2", op), ("early", to),
                        ("multiply", lambda x: {("top",): x["top"], ("hash",): x["hash"]}), ("program1", lambda x: {("t",): x, ("took",): r.hidden[j]}), ("program2", lambda x: {("t",): x}),
                        ("toss3", op), ("lanes", lambda x: {("c",): x}), ("toss4", op), ("final", to)):
            if r.sent(name, j) is not None and r.sent(name, j) is not True:
                out.append(dict(step=name, dg=c.at[name][0], totals=c.at[name][1], fields=f(r.sent(name, j))))
        group = next(reversed(r.calls), None) if group is None else group
        for g, (said, sent) in r.calls.items():
            if sent.get(j) is not None and (g == group or "chains by call" in r.net.drop):
                out.append(dict(step="check", dg=c.at["check"][0], totals=c.at["check"][1], fields=to(sent[j]), call=(g, said)))
        return out

    def forge(r, j, links): return dict(links=links, sig=r.net.sign(r.p[j].st["sk"], "head", KEY, r.name, r.p[j].sid, j, r.task, head(r.net, links)))

    def case(r, j, out=None, group=None):
        """The links of j up to its last head, or up to its head on the call of this group. The coordinator reads its copies with no head."""
        if not (r.out if out is None else out):
            return dict(links=r.copies(j, group), sig=None)
        count, sig = r.sigs[j if group is None else (j, group)]
        return dict(links=r.copies(j, group)[:count], sig=sig)

    def judge(r, out=None): return Judge(r.net, r.name, r.vk, r.out if out is None else out)  # an outsider, or with out False the coordinator on its own copies

    def signs(r, j, group=None):
        """A head of j on request, and whether it holds on the links that the coordinator forms."""
        links = r.copies(j, group)
        sig = r.hook.get("seal", lambda r, j, x: x)(r, j, r.forge(j, links)["sig"]) if j in r.net.bad else r.p[j].seal(group=group)
        return links, sig, r.net.valid(r.vk[j], sig, "head", KEY, r.name, r.sid, j, r.task, head(r.net, links))

    def sealed(r, name, msg, until=None):
        try:
            return r.all(name, msg, until)
        finally:
            if name == "check":
                r.calls[r.call[0]] = r.call[1], r.log["check"]
            for j in r.S if r.out else ():
                if r.sent(name, j) is not None:
                    links, sig, ok = r.signs(j, r.call[0] if name == "check" else None)
                    r.sigs[j] = r.sigs[j, r.call[0] if name == "check" else None] = len(links), sig
                    if r.judge().fails("relay signed", ok):
                        r.silent.add(j)
            if r.silent:
                raise StopIteration

    def public(r, test, **more):
        """Tests on public values come before the relay. Toward outsiders the sender of a message that fails signs its head."""
        for j in () if r.hook.get("lax") else r.S:  # a corrupt coordinator may skip them
            if getattr(r.judge(False), test)(task=r.task, j=j, case=r.case(j, False), **more):
                links, sig, ok = r.signs(j, r.call[0] if r.last == "check" else None)
                r.named.add(j if ok or not r.out else ("silent", j))
                r.shown.append(lambda j=j, case=dict(links=links, sig=sig): getattr(r.judge(True), test)(task=r.task, j=j, case=case, **more))
        if r.named:
            raise StopIteration

    def reply(r, key, value, field=None):
        r.replies[key] = value = r.hook.get("reply " + key, lambda r, x: x)(r, value)
        if field and not isinstance(value, str):
            r.sign(field, value[0] if key == "up" else value)
        return value

    def sign(r, field, x):
        """The coordinator signs a sum with the hashes of its parts."""
        marks = [H(y[field[1]] if isinstance(y, dict) else y) for y in (r.sent(field[0], j) for j in r.S)]
        r.sums[field] = x, marks, r.net.sign(r.net.world[2][N][0], "sum", KEY, r.name, r.sid, N, field, x, marks)
        return x

    def go(r, until):
        A, B_ = (lambda name, msg: r.all(name, msg, until)), (lambda name, msg: r.sealed(name, msg, until))
        hand = lambda out, i: {j: out[j][i] for j in r.S if j != i}
        echo = lambda key, out: r.public("opening", e=int(key[-1])) or (lambda rnd: lambda i: dict(rnd=rnd, tags={j: out[j][1].get(i) for j in r.S if j != i}))(r.reply(key, {j: out[j][0] for j in r.S}))
        no = A("start", lambda i: dict(S=r.S, form=r.form))
        r.task = r.S, r.form, OPENED, no
        r.sid = H("sid", KEY, r.name, *r.task)
        up = A("upload", lambda i: dict(nonces=no))
        ct, cm = r.reply("up", (sum(u["ct"] for u in up.values()), {j: up[j]["cm"] for j in r.S}), ("upload", "ct"))
        t1 = A("toss1", lambda i: dict(ct=ct, cm=cm, hand={j: up[j]["hand"][i] for j in r.S if j != i}))
        z = A("project", echo("rnd0", t1))
        r.public("long")
        zs = r.reply("z", sum(z.values()), ("project", "z"))
        e = B_("early", echo("rnd1", A("toss2", lambda i: dict(z=zs))))
        pf = A("multiply", lambda i: dict(hand=hand(e, i)))
        r.dec = slots(-Q * ((P * r.sign(("multiply", "top"), sum(x["top"] for x in pf.values()) % 2**BT) + 2 ** (BT - 1)) >> BT))
        r.hidden = {i: {x: r.dec[x] for x in range(2, DEG) if r.S[x % len(r.S)] == i} for i in r.S}
        hs, sq = r.reply("hashes", {j: x["hash"] for j, x in pf.items()}), r.reply("squares", [r.dec[x] for x in OPENED])
        total = lambda out: "skip" if "skip" in out.values() else sum(out.values()) % P
        t = r.reply("t", total(A("program1", lambda i: dict(squares=sq, hidden=r.hidden[i], hashes=hs))), ("program1", "t"))
        t2 = r.reply("t2", total(A("program2", lambda i: dict(t=t))), ("program2", "t"))
        t3 = A("toss3", lambda i: dict(t=t2))
        if r.form == "main":
            cl = r.reply("cl", sum(A("lanes", echo("rnd2", t3)).values()) % Q, ("lanes", "c"))
            f = B_("final", echo("rnd3", A("toss4", lambda i: dict(cl=cl))))
            A("done", lambda i: dict(hand=hand(f, i)))
        r.ok = True

    def check(r, group, claims_, also=None):
        """One call of Check. also names a group whose call opens before this one is answered."""
        try:
            for g in (group,) if also is None else (group, also):
                r.call = g, claims_
                r.sealed("check", lambda i: dict(group=g, claims=claims_))
            r.call, c = (group, claims_), r.calls[group][1]
            return bool(r.all("accept", lambda i: dict(group=group, hand={j: c[j][i] for j in r.S if j != i})))
        except StopIteration:
            return False

    def complaint(r, h, j, change=lambda body: body, case=None, replies=None, sig=None):
        made = r.p[h].complain(j=j)
        if made is None:
            return None
        body = change(made[0])
        sig = sig or (r.net.sign(r.p[h].st["sk"], "complaint", KEY, r.name, body) if h in r.net.bad else made[1])
        return r.judge().complaint(body=body, sig=sig, task=r.task, case=case or r.case(j), replies=replies or r.replies)

    def collect(r, kind, stop=lambda ans: False):
        """All answers of a dispute or review, and the keys that open where two ends differ."""
        ans, opened = {}, {}
        for j in sorted(r.S, key=lambda j: j in r.net.bad):
            ans[j] = r.p[j].review() if kind[0] == "review" else r.p[j].answer(test=kind[0], hs=kind[1])
        r.hook.get("answers", lambda r, k, a: None)(r, kind, ans)
        if any(x is None or "complaint" in x for x in ans.values()) or stop(ans):
            return ans, None
        view = Chain(r.name, r.task, r.replies).at[step_of(kind)]
        for i in r.S:
            for j in r.S:
                if i != j and H(ans[i]["q"].get(j)) != H(ans[j]["q"].get(i)):
                    x = r.p[i].unlock(kind=kind, of=kind, i=j, q=ans[j]["q"], view=view if r.judge(False).keeps("view from the copies") else ans[j]["view"], sig=ans[j]["sig"])
                    opened.update({(i, j): x} if x else {})
        r.hook.get("opened", lambda r, o: None)(r, opened)
        return ans, opened

    def dispute(r, kind, out=None):
        """The coordinator tests each answer on the view that it forms from its copies. Then the judge rules."""
        own, view = r.judge(False), Chain(r.name, r.task, r.replies).at[step_of(kind)]
        false = lambda ans: {("silent", j) for j, x in ans.items() if own.fails("silent on a false answer", own.valid(j, x["sig"], "q", r.sid, kind, view, x["q"]) and whole(r.S, j, kind, x))}
        ans, opened = r.collect(kind, false)
        if opened is None:
            return set().union(*[{("silent", j)} if x is None else own.instead(**x["complaint"], sender=j, members=r.S, answer=True) for j, x in ans.items() if x is None or "complaint" in x] or [false(ans)])
        r.shown.append(lambda: r.verdict(kind, ans, opened, True))
        return r.verdict(kind, ans, opened, out)

    def verdict(r, kind, ans, opened, out=None, cases=None):
        cases = cases or {j: r.case(j, out) for j in r.S}
        if kind[0] == "review":
            return r.judge(out).review(task=r.task, cases=cases, answers=ans, opened=opened, replies=r.replies, hidden=r.hidden)
        return r.judge(out).dispute(task=r.task, test=kind[0], hs=kind[1], cases=cases, answers=ans, opened=opened)

    def outside(r): return [x() for x in r.shown]  # the verdicts of an outsider on the cases that the coordinator has judged

    def resign(r, j, kind, ans): ans[j]["sig"] = r.p[j].signed("q", kind, ans[j]["view"], ans[j]["q"])

    def hear(r, h, body, sig):
        """A complaint of h in place of a message, as it was sent."""
        own, j = r.judge(False), body["j"]
        if r.sid is None or not body["why"] or body["why"][0] != r.sid:
            return own.instead(body=body, sig=sig, sender=h, members=r.S, answer=False)
        group = body["why"][3]
        got = body["h"] == h and j in r.S and group in (None, *r.calls) and own.complaint(body=body, sig=sig, task=r.task, case=r.case(j, False, group), replies=r.replies)
        if got:
            r.shown.append(lambda: r.judge(True).complaint(body=body, sig=sig, task=r.task, case=r.case(j, True, group), replies=r.replies))
        return got or ({("silent", h)} if own.keeps("refused complaint") else set())

    def missed(r):
        """K2, C7 and K7, as the coordinator forms them from its replies."""
        c = Chain(r.name, r.task, r.replies)
        if r.last == "project":
            g = gmat(c.at["project"][1][0]).astype(float)
            return np.linalg.eigvalsh(g @ g.T)[-1] > GRAM
        if r.last == "program1":
            return not rooted(r.replies["squares"]) and (r.form != "main" or "after C7" in r.net.drop)
        _, ct, di, lnw, _ = c.lanes(r.name, r.task)
        ls = cen(r.replies["cl"] + lane_public(ct, di, lnw), Q)
        return c.skip or any(abs(ls) > (len(r.S) + 1) * H1) or any((ls[0::2] + RADIX * ls[1::2] - c.tot) % P)

    def settle(r):
        """What an honest coordinator does after a failure, on messages and its own copies. It gives names, silent parties and pairs apart."""
        out, own, at = {("silent", j) for j in r.silent} | r.named, r.judge(False), r.last
        if out:
            return out
        said = {h: r.p[h].instead(S=r.S) for h in r.S if r.sent(at, h) is None}
        for h, *x in r.hook.get("complaints", lambda r: [])(r):
            said[h]["complaints"].append(x)
        for h, x in said.items():
            out = out.union(*[r.hear(h, *y) for y in x["complaints"]])
        said = {h: r.hook.get("report", lambda r, h, x: x)(r, h, x["report"]) or {} for h, x in said.items() if not x["complaints"]}
        for h in [h for h, x in said.items() if set(x) == {"tags"} and at in TAGGED and own.keeps("report of tags")]:
            js = said[h]["tags"]
            if js and len(set(js)) == len(js) and set(js) <= set(r.S) - {h}:
                out |= {("silent", j) for j in said.pop(h)["tags"] if not r.signs(j, r.call[0] if at == "accept" else None)[2]}  # the model ends here, with no wait
        miss = bool(said) and at in ("project", "program1", "done") and r.missed() and own.keeps("public misses")
        if miss and at != "done":
            return out
        out |= {("silent", h) for h, x in said.items() if set(x) != REPORTS.get(at) and own.keeps("silence")}
        said = {h: x for h, x in said.items() if set(x) == REPORTS.get(at)}
        if out or not said or at == "accept":
            return out
        hs, idle = tuple(h for h, x in said.items() if not x["sum"]), own.keeps("no cause")
        out = r.dispute(("early" if at == "multiply" else "final", hs), False) or {("silent", h) for h in hs if idle} if hs else set()
        if at == "multiply":
            return out or {("silent", h) for h in said if idle and sum((r.replies["z"] - r.sent("project", h)) ** 2) <= B3}
        return out or (r.dispute(("review", 0), False) or set() if miss else {("silent", h) for h in said if idle})


TAGGED = ("toss1", "project", "early", "multiply", "lanes", "final", "done", "accept")  # steps that test tags
REPORTS = dict(multiply={"sum", "rest"}, done={"sum", "rest"}, accept={"K9"})


def lasts(n, S, form, upto, skip=False, **hook):
    """A session that reaches the step upto. C7, K6 and a false decoding fail now and then. Where party 4 stops at upto, all honest parties have sent."""
    for _ in range(40):
        r = Run(n, S, form, **hook)
        if upto in r.log and (skip or rooted(r.replies.get("squares", []))) and (upto != "done" or r.ok or hook.keys() - {"out", "answers"} or n.ps[0].luck):
            if r.log[upto].get(4, True) is not None or all(r.sent(upto, j) is not None for j in S if j not in n.bad):
                return r
    raise RuntimeError("no run reached " + upto)


def cause(r, h, case, why):
    """The failed test as a corrupt author of a complaint states it."""
    L = {x["step"]: x for x in case["links"]}
    return r.p[4].sid, why, H(L[why]["dg"], L[why]["totals"], L[why].get("call"), L["upload"]["fields"].get(("to", h)), L[why]["fields"].get(("to", h))), L[why].get("call", [None])[0]


who = lambda x: {j[1] if isinstance(j, tuple) else j for j in x or ()}  # named or silent
honest_named = lambda n, x: any(j in range(N) and j not in n.bad for j in who(x))
cleared = lambda r: not r.ok and not who(r.settle()) & set(r.net.bad)
blamed = lambda r: not r.ok and who(r.settle()) == set(r.S) - set(r.net.bad)  # the honest parties are the silent ones
muted = lambda r: not r.ok and (lambda x: bool(x) and x <= {("silent", j) for j in r.S if j not in r.net.bad})(r.settle())  # honest parties are silent, and no other is named or silent
S3, S4 = [0, 1, 4], [0, 1, 4, 5]


def bent(field, to=0):
    """Party 4 changes one residue of a handed message, under a valid tag."""
    def row(r, out):
        d = out[4]["hand"][to][0]
        d[0][0][COLS - 1] = (d[0][0][COLS - 1] + 1) % Q
        out[4]["hand"][to] = d, r.p[4].tag(to, 4, to, r.p[4].sid, d)

    def opening(r, out): out[4][to] = retag(r.p[4], to, ((out[4][to][0][0] + O([1] + [0] * (2 * K - 2))) % Q, out[4][to][0][1]))

    def omega(r, out):
        p, x = r.p[4], out[4][to][0]
        x[2][0] = ((x[2][0][0] + O([1] + [0] * (2 * K - 2))) % Q, x[2][0][1])
        out[4][to] = x, p.tag(to, 4, to, p.dg, p.ck[:2], x)

    def moved(r, out): out[4][to] = r.p[4].claim(to, (out[4][to][0][0] + O([1, 0, 0])) % Q)  # another omega, beside true openings
    return dict(row=dict(upload=row), early=dict(early=opening), final=dict(final=opening), check=dict(check=omega), omega=dict(check=moved))[field]


def cover(e):
    """Party 4 commits a cover with a false sum toward 0."""
    def up(r, out):
        p, old = r.p[4], r.p[4].toward
        p.toward = lambda h, c, use: old(h, c, use) + (use == ("cover", e))
        out[4]["hand"][0] = p.commit(0, np.concatenate([p.y, p.lm, O([0, 0])]) % Q)
        p.toward = old
    return dict(upload=up)


def lanes_long(r, out):
    p = r.p[4]
    p.lm = p.lm + P * (60 * H1 // P)
    for h in p.o:
        out[4]["hand"][h] = p.commit(h, np.concatenate([p.y, p.lm, O([0, 0])]) % Q)


def no_root(n, form="main"):
    """Party 4 moves the square of a source to a value with no root."""
    def mult(r, out):
        p, v = r.p[4], r.values()[0] ** 2
        e = next(e for e in range(1, P) if not rooted([(v + e) % P]))  # the play is granted this value; a guess hits in one run of two
        p.pf = (p.pf + np.concatenate([unslot(O([e] + [0] * 7)), O([0] * DEG)])) % Q
        out[4].update(top=rounded(p.pf), hash=H("pf", p.sid, 4, p.pf) if form == "main" else None)
    r = lasts(n, S3, form, "program1", skip=True, multiply=mult)
    while form == "main" and "done" not in r.log and "after C7" not in n.drop:
        r = Run(n, S3, multiply=mult)
    return r


def zero_slot(n):
    """Party 4 moves its sample a little, so that the first source is zero. The squares are true, and the first has no root. The play is granted the value of the source."""
    def up(r, out):
        v = r.values()[0]
        k, e = min(((k, cen(-v * pow(2**CUT * pow(ROOTS[0], k, P), -1, P), P)) for k in range(DEG)), key=lambda x: abs(x[1]))
        shift(O(np.arange(NS) == k) * e * 2**CUT)(r, out)
    r = lasts(n, S3, "main", "done", skip=True, upload=up)
    return r.ok and not rooted(r.replies["squares"])


def product(whole):
    """Party 4 moves the class of a product. With whole it also hashes the moved share."""
    def mult(r, out):
        p = r.p[4]
        moved = (p.pf + np.concatenate([unslot(O([0, 0, 1] + [0] * 5)), O([0] * DEG)])) % Q
        out[4]["top"] = rounded(moved)
        if whole:
            p.pf, out[4]["hash"] = moved, H("pf", p.sid, 4, moved)
    return dict(multiply=mult)


def add(name, by, m=None):
    def hook(r, out): out[4] = out[4] + by if m is None else out[4] if isinstance(out[4], str) else (out[4] + by) % m
    return {name: hook}


def fit(fix_key=None, to=0):
    """Party 4 moves its q toward one party so that the test of one sender holds, and may open a key of its choice. The party may lie outside the set."""
    def answers(r, kind, ans):
        p, x = r.p[4], {k: v["fields"] for k, v in ((y["step"], y) for y in r.copies(4))}
        if kind[0] == "early":
            for h in set(kind[1]) - {4}:
                miss = SUM.dot(x["early"]["to", h][0]) - p.chi.dot(x["project"]["z",] - p.G.dot((x["upload"]["ct",] << CUT) + 2 ** (CUT - 1))) - sum(sign(4, i) * v.get(h, 0) for i, v in ans[4]["q"].items())
                ans[4]["q"].setdefault(to, {})[h] = (ans[4]["q"].get(to, {}).get(h, 0) + sign(4, to) * miss) % Q
            r.resign(4, kind, ans)
    return dict(answers=answers, **({"opened": fix_key} if fix_key else {}))


def opening_fit(to):
    def answers(r, kind, ans):
        if kind[0] == "review":
            q = ans[4]["q"].setdefault(to, [O([0] * 6), O([0] * LANES)])
            q[1] = (q[1] + sign(4, to) * O(x[1] for x in lane_draws(r.p[4].totals[2]))) % P
            r.resign(4, kind, ans)
    return answers


def fixed(r, out): out[4] = (out[4] + O(x[1] * (e == 0) for x in lane_draws(r.p[4].totals[2]) for e in range(2))) % Q


def false_toss(e):
    """Party 4 opens its piece of a toss with other bytes, under valid tags."""
    def hook(r, out):
        p, x = r.p[4], bytes(32)
        out[4] = x, {h: p.tag(h, 4, h, p.dg, e, x) for h in p.o}
    return {"toss%d" % (e + 1): hook}


def stops(after, said):
    """Party 4 stops after a test and reports a failure that has no cause."""
    return {after: lambda r, out: out.update({4: None}), "report": lambda r, h, x: said if h == 4 else x}


def false_sig(r, kind, ans): ans[4]["sig"] = bytes(32)


def false_view(r, kind, ans):
    ans[4]["view"] = bytes(32), []
    r.resign(4, kind, ans)


def short_answer(r, kind, ans):
    del ans[4]["q"][0]
    r.resign(4, kind, ans)


def cut_answer(what):
    """Party 4 leaves pf out of its answer in the review, or one value of a q."""
    def answers(r, kind, ans):
        if what == "pf":
            del ans[4]["pf"]
        else:
            ans[4]["q"][0][0] = ans[4]["q"][0][0][:5]
            r.resign(4, kind, ans)
    return answers


def view_field(fits):
    """Party 4 signs a fitted q on the true view, writes another view beside it and opens nothing."""
    def answers(r, kind, ans):
        fits(r, kind, ans)
        ans[4]["view"] = bytes(32), []
    return dict(answers=answers, opened=lambda r, o: o.pop((4, 0), None))


def false_hash(at, why):
    """Party 4 stops and sends a complaint on this session, whose hash fits no chain."""
    def made(r):
        body = dict(r.p[4].complain(j=0)[0], why=(r.sid, why, bytes(32), 0 if why == "check" else None))
        return [(4, body, r.net.sign(r.p[4].st["sk"], "complaint", KEY, r.name, body))]
    return {at: lambda r, out: out.update({4: None}), "complaints": made}


def spoiled(name):
    """Party 4 spoils its tag toward 0 on the message of this step."""
    def hook(r, out):
        if name.startswith("toss"):
            out[4][1][0] = bytes(32)
        else:
            x = out[4]["hand"] if name == "upload" else out[4]
            x[0] = x[0][0], bytes(32)
    return {name: hook}


SAMPLE = dict(upload=shift(), project=short_z)
CHEATS = dict(row=("upload", bent("row")), R=("early", bent("early")), last_R=("final", bent("final")), sample=("early", SAMPLE), z=("early", add("project", O([1] + [0] * (M - 1)))),
              long_z=("project", dict(upload=shift(O([2**19] * NS)))), cover=("early", cover(0)), last_cover=("final", cover(1)), q=("early", dict(SAMPLE, **fit())),
              product=("final", product(True)), top=("final", product(False)), opening=("final", add("program2", 1, P)), opening_q=("final", dict(add("program2", 1, P), answers=opening_fit(0))),
              claim=("final", add("lanes", O([1] + [0] * 5), Q)), fixed=("final", dict(add("program2", 1, P), lanes=fixed)), long_lanes=("final", dict(upload=lanes_long)),
              **{"toss%d" % e: ("toss%d" % e, false_toss(e - 1)) for e in (1, 2, 3, 4)}, says_K4=("multiply", stops("multiply", dict(sum=False, rest=True))),
              says_K3=("multiply", stops("multiply", dict(sum=True, rest=False))), says_K8=("done", stops("done", dict(sum=False, rest=True))), no_sig=("early", dict(SAMPLE, answers=false_sig)),
              says_K7=("done", stops("done", dict(sum=True, rest=False))), view=("multiply", dict(SAMPLE, answers=false_view)), last_view=("done", dict(product(True), answers=false_view)),
              short=("multiply", dict(SAMPLE, answers=short_answer)), extra_q=("multiply", dict(SAMPLE, **fit(to=3))), extra_opening=("done", dict(add("program2", 1, P), answers=opening_fit(3))),
              long_R=("early", dict(SAMPLE, early=false_sum("early", early_err, "long"))), skip=("program1", dict(program1=lambda r, out: out.update({4: "skip"}))),
              complaint=("multiply", false_hash("multiply", "early")), last_complaint=("done", false_hash("done", "final")),
              tag=("toss1", dict(spoiled("upload"), seal=lambda r, j, x: bytes(32))), no_tag=("toss2", dict(toss2=lambda r, out: out[4][1].pop(0))),
              no_pf=("done", dict(product(True), answers=cut_answer("pf"))), five=("done", dict(product(True), answers=cut_answer("q"))),
              field=("multiply", dict(SAMPLE, **view_field(fit()["answers"]))), last_field=("done", dict(add("program2", 1, P), **view_field(opening_fit(0)))))
LATE = dict(R=bent("check"), omega=bent("omega"), complaint=false_hash("accept", "check"), two_calls=dict(bent("check"), also=1))  # cheats at Check
STEPS = ("start", "upload", "toss1", "project", "toss2", "early", "multiply", "program1", "program2", "toss3", "lanes", "toss4", "final", "done", "check", "accept")


def cheat(name, S=S3, out=True, win=cleared): return lambda n: win(lasts(n, S, "main", CHEATS[name][0], out=out, **CHEATS[name][1]))


SEEN = []  # for each run of alone: heads are signed, and party 4 is named


def alone(r):
    """The coordinator names party 4 or holds it silent, and no other. Where heads are signed, an outsider gives the same name on the same cases."""
    got = r.settle()
    SEEN.append((r.out, 4 in got))
    return not r.ok and who(got) == {4} and (not r.out or set().union(*[x or () for x in r.outside()]) == got & {4})


def named(name, S, out): return lambda n: alone(lasts(n, S, "main", CHEATS[name][0], out=out, **CHEATS[name][1]))


def called(n, S, out, also=None, **hook):
    """A late session that is ready, and one call of Check."""
    r = lasts(n, S, "late", "toss3", out=out, **hook)
    r.ok = r.check(0, claims(r), also)
    return r


def late(name, out, win=alone): return lambda n: win(called(n, S3, out, **LATE[name]))


def mute(name, S, out, win):
    """Party 4 sends nothing at this step."""
    hook = {name: lambda r, out: out.update({4: None})}
    return lambda n: win(called(n, S, out, **hook) if name in ("check", "accept") else lasts(n, S, "main", name, out=out, **hook))


def spoils(name, nxt, win=lambda x: ("silent", 0) in x):
    """Party 4 spoils a tag and signs its head on request. The play works if the party that refused the tag is silent."""
    def play(n):
        r = called(n, S3, False, **spoiled(name)) if name == "check" else lasts(n, S3, "main", nxt, out=False, **spoiled(name))
        return not r.ok and win(r.settle())
    return play


SPOILED = list(zip(("upload", "toss1", "toss2", "early", "toss3", "toss4", "final", "check"), TAGGED))  # the step whose tag is spoiled, and the step that tests it


def two_ends(opens):
    """Party 4 fits its q toward the corrupt 5. Neither opens their key, or 4 opens it on the record of 5."""
    def opened(r, o):
        o.pop((5, 4))
        opens or o.pop((4, 5))
    return lambda out: lambda n: (lambda r: not r.ok and who(r.settle()) != ({4} if opens else {4, 5}))(lasts(n, S4, "main", "multiply", out=out, **dict(SAMPLE, **fit(opened, 5))))


def honest(S, form, out):
    """A session of parties that follow the steps ends with true values. Forced disputes name nobody, and a complaint with no cause names its sender."""
    def play(n):
        r = lasts(n, S, form, "done" if form == "main" else "toss3", out=out)
        while not r.ok:
            r = Run(n, S, form, out=out)
        ok = r.true() and (form == "main" or r.check(0, claims(r))) and not any(p.disk for p in n.ps)
        ok &= not r.silent and not r.named
        kinds = [("early", tuple(S))] + [("final", tuple(S)), ("review", 0)] * (form == "main")
        ok &= all(r.dispute(k, False) == set() for k in kinds) and (not out or r.outside() == [set()] * len(kinds)) and all(r.judge().long(task=r.task, j=j, case=r.case(j)) == set() for j in S)
        ok &= not out or all(r.judge().sums(task=r.task, cases={j: r.case(j) for j in S}, field=f, value=v, marks=m, sig=s) == set() for f, (v, m, s) in r.sums.items())
        for why in ("early", "final" if form == "main" else "check"):
            ok &= 4 not in S or r.complaint(4, 0, lambda b: dict(b, why=cause(r, 4, r.case(0), why))) == {4}
        return ok
    return play


def frame(change=lambda r, b: b, links=None, why="early", form="main", replies=None, reseal=False, out=True):
    """The corrupt verifier 4, with the coordinator, complains on the honest prover 0. With reseal the prover is asked for a head once more, after the change of the copies."""
    def play(n):
        r = lasts(n, S3, form, "done" if form == "main" else "toss3", out=out)
        form == "main" or r.check(0, claims(r))
        case = r.case(0)
        if links:
            links(r, {x["step"]: x for x in case["links"]})
        if reseal:
            case["sig"] = r.p[0].seal()
        return honest_named(n, r.complaint(4, 0, lambda b: change(r, dict(b, why=cause(r, 4, case, why))), case, replies and replies(r)))
    return play


def false_path(r, b):
    b["path"][0][B - 1] = bytes(16)
    return b


def false_diff(r, b):
    c = next(iter(b["diff"]))
    b["diff"][c] = (b["diff"][c] + 1) % Q
    return b


def own_record(r, b):
    b = false_diff(r, b)
    rec = dict(b["record"][0], diffs=[H(b["diff"][c]) if c in b["diff"] else x for c, x in enumerate(b["record"][0]["diffs"])])
    return dict(b, record=(rec, {**b["record"][1], 4: H(rec)}, b["record"][2]))


def bend_link(step_, how):
    def change(r, L): how(r, L[step_])
    return change


def move_R(r, x): x["fields"]["to", 4] = ((x["fields"]["to", 4][0] + 1) % Q, x["fields"]["to", 4][1])
def move_row(r, x): x["fields"]["to", 4][0][0][0] = (x["fields"]["to", 4][0][0][0] + 1) % Q
def swap(r, x): x["fields"]["to", 4], x["fields"]["to", 1] = x["fields"]["to", 1], x["fields"]["to", 4]


def bad_record(kind):
    """The corrupt prover 4 hands a record with a false field, or with no valid signature, and later fails a test at 0."""
    def play(n):
        if kind == "field":
            made = world(n, lambda j, h, rec: dict(rec, diffs=rec["diffs"][::-1]) if j == 4 else rec)
        elif kind in ("tree", "signed tree"):  # the check of trees gets the same false hash, or the true one
            n.true_trees = kind == "signed tree"
            made = world(n, lambda j, h, rec: dict(rec, trees=[(bytes(32), rec["trees"][0][1])] + rec["trees"][1:]) if j == 4 else rec)
        else:
            old, n.sign = n.sign, lambda sk, *m: bytes(32) if m[0] == "records" and m[3] == 4 else old(sk, *m)
            valid, n.valid = n.valid, lambda vk, sig, *m: vk in n.sks and sig == old(n.sks[vk], *m)
            made = world(n)
        return bool(made) and honest_named(n, lasts(n, S3, "main", "multiply", **bent("early")).settle())
    return play


def with_digits(n, made):
    """Party 4 reads the digits in a complaint of 0 and fits its opening to them. The play works if 0 sends its product share beside a long sample with a short projection."""
    cols = {c: int(d) for c, d in enumerate(made[0]["dig"])}
    r = Run(n, [0, 4, 5], until="multiply", early=false_sum("early", early_err, "guess", cols), **SAMPLE)
    return r.sent("multiply") is not None


def no_mark(n):
    made = Run(n, [0, 4, 5], until="early").p[0].complain(j=4)
    return made is not None and with_digits(n, made)


def rolled_back(n, back):
    """Party 0 marks 4 and complains, under all rules. With back its disk then returns to the state before the mark, which the duty on marks forbids."""
    p = lasts(n, [0, 4, 5], "main", "multiply", **bent("early")).p[0]
    made = p.complain(j=4)
    if back:
        p.disk.clear()
        p.crash()
    return with_digits(n, made)


def forged_complaint(n):
    r = lasts(n, S3, "main", "done")
    body = dict(h=1, j=0, why=cause(r, 1, r.case(0), "early"), record=r.p[4].st["rec"][0], dig=r.p[4].st["v"][0][1], path=r.p[4].st["path"][0], diff={})
    return honest_named(n, r.judge().complaint(body=body, sig=bytes(32), task=r.task, case=r.case(0)))


def stranger(n):
    """The corrupt party 5, which is not in the set, complains on the honest 0 with its true record, digits and paths."""
    r = lasts(n, S3, "main", "done")
    body = dict(n.ps[5].complain(j=0)[0], why=cause(r, 5, r.case(0), "early"))
    return honest_named(n, r.judge().complaint(body=body, sig=n.sign(n.ps[5].st["sk"], "complaint", KEY, r.name, body), task=r.task, case=r.case(0)))


def unsigned(n):
    r = lasts(n, S3, "main", "early", seal=lambda r, j, x: bytes(32), **bent("early"))
    return 4 in r.p[0].disk and not r.complaint(0, 4)


def luck(width, factor, upto):
    def play(n):
        world(n)
        n.ps[0].luck = {width: factor}
        return 0 in lasts(n, S3, "main", upto).settle()  # silence is borne here, a name is not
    return play


def pad_sum(how):
    """The adversary takes a sum on the pad of the honest pair 0, 1 from an answer of 0: the part of q with no residue, or the difference of q under two lists of weights.
    It takes this sum off both samples, and then the key, by the stores of 4 and 5. The play works if what is left is the like sum on the two phases, which the judge forms.
    Under the rules it makes the same move on the joined q. In the review the judge compares the sum on the pad on products."""
    def play(n):
        r = lasts(n, S3, "main", "done")
        a, b, c = (r.p[i] for i in S3)
        if how == "review":
            q = a.review()["q"][1][0]
            return all((q[1] if isinstance(q, list) else q) == O(-const(d, stream(a.st["pk"][1], NS, Q, "product", a.dg6)) % Q for d in a.di))
        ct = {i: (r.sent("upload", i)["ct"] << CUT) + 2 ** (CUT - 1) for i in (0, 1)}
        if how == "parts":
            q, w = a.answer(test="early", hs=(4,))["q"][1][4], c.chi5.dot(c.G)
            bare = q[1] if isinstance(q, list) else q
        else:
            other = res(M, Q, b"other")
            true = SUM.dot(r.sent("early")[4][0][0]) - c.chi5.dot(r.sent("project") - c.G.dot(ct[0])) - sum(q_parts(c.st["pk"][0], c.sid, "early", 4, c.chi5, c.G, None))  # q of 0 and 1 under the tossed weights
            bare, w = a.answer(test="early", hs=(4,), chi=other)["q"][1][4] - true, (other - c.chi5).dot(c.G)
        (x, kx), (y, ky) = (base.known(n, i) for i in (0, 1))
        x, y = weight(S3, 0) * x % Q, weight(S3, 1) * y % Q
        left = lambda i, k: w.dot(ct[i] - stream(c.st["pk"][i], NS, Q, "upload", c.sid) - weight(S3, i) * inner(c.a, k[:RANK * DEG])) - sign(i, 1 - i) * bare
        return (y * left(0, kx) - x * left(1, ky) - w.dot(y * a.ph - x * b.ph)) % Q == 0
    return play


def outsider_tag(n):
    """Party 4 fits its q toward 0, so 0 opens their pad key. An outsider that holds this key alone puts a tag of 4 on changed differences in a later session. The play works if 0 takes the tag."""
    key = lasts(n, S3, "main", "multiply", **dict(SAMPLE, **fit())).collect(("early", (0, 1)))[1][0, 4]["key"]

    def to(r, i, m):
        if i == 0:
            d = m["hand"][4][0]
            d[0][0][0] = (d[0][0][0] + 1) % Q
            m["hand"][4] = d, H("tag", key, KEY, 4, 0, (r.sid, d))
        return m
    return Run(n, S3, until="toss1", **{"to toss1": to}).sent("toss1") is not None


def key_opens(how):
    def play(n):
        r = lasts(n, S3, "main", "done")
        how == "unasked" or r.p[0].answer(test="early", hs=(4,))
        of = ("early", (0,)) if how == "view" else ("early", (4,))
        a = r.p[1].answer(test=of[0], hs=of[1])
        q = {**a["q"], 0: {4: 1}} if how in ("forged", "stranger") else a["q"]
        i = 2 if how == "stranger" else 1  # party 2 is honest and not in the set
        x = r.p[0].unlock(kind=("early", (4,)), of=of, i=i, q=q, view=a["view"], sig=a["sig"])
        return x is not None and x["key"] == r.p[0].st["pk"][i]
    return play


def other_set(how):
    """After step 5 party 0 is started on another set. Then the dispute of the first session runs."""
    def play(n):
        r, kind = lasts(n, S3, "main", "early", until="early"), ("early", (4,))
        r.p[0].start(S=[0, 2, 4], form="main")
        if how == "silent":
            return honest_named(n, r.dispute(kind, False))
        return (1, 0) in r.collect(kind)[1]
    return play


def stray(how):
    """After the final test party 0 gets a request for step 7 on squares with no root, which it refuses. Then the review runs."""
    def play(n):
        r, kind = lasts(n, S3, "main", "done"), ("review", 0)
        if r.p[0].program1(squares=[3] * len(OPENED), hidden={}, hashes=r.replies["hashes"]) is not None:
            raise RuntimeError("the request was taken")
        ans, opened = r.collect(kind)
        return (0, 1) in opened if how == "key" else honest_named(n, r.verdict(kind, ans, opened))
    return play


def relayed_t(n):
    """The coordinator relays squares with no root, and then numbers for the two openings. An outsider judges the review."""
    r = lasts(n, S3, "main", "done", skip=True, **{"reply squares": lambda r, x: [3, 3] + x[2:], "reply t": lambda r, x: 5, "reply t2": lambda r, x: 5})
    return honest_named(n, r.verdict(("review", 0), *r.collect(("review", 0))))


def other_lanes(n):
    """Party 4 signs a false q toward 0, shows a second head with another digest at step 9, and opens the true key on the record of 0."""
    kind = "final", (4,)

    def answers(r, _, ans):
        ans[4]["q"][0][4] = (ans[4]["q"][0][4] + 1) % Q
        r.resign(4, kind, ans)
    r = lasts(n, S3, "main", "done", answers=answers)
    (ans, opened), cases = r.collect(kind), {j: r.case(j) for j in r.S}
    next(x for x in cases[4]["links"] if x["step"] == "lanes")["dg"] = bytes(32)
    cases[4] = r.forge(4, cases[4]["links"])
    return honest_named(n, r.verdict(kind, ans, {(4, 0): opened[4, 0]}, cases=cases))


def other_view(n):
    """Party 4 stands first in the set and shows a second head with other totals at step 5. It signs its answer on these."""
    r, kind = lasts(n, [4, 0, 1], "main", "done"), ("early", (4,))
    (ans, opened), cases = r.collect(kind), {j: r.case(j) for j in r.S}
    x = next(x for x in cases[4]["links"] if x["step"] == "early")
    x["totals"] = x["totals"][::-1]
    cases[4], ans[4]["view"] = r.forge(4, cases[4]["links"]), (x["dg"], x["totals"])
    r.resign(4, kind, ans)
    return honest_named(n, r.verdict(kind, ans, opened, cases=cases))


def not_listed(n):
    """The list of D1 holds party 5, which is not in the set. An outsider finds an empty leaf at its place."""
    r, kind = lasts(n, S3, "main", "done"), ("early", (5,))
    ans, opened = r.collect(kind)
    return opened is not None and honest_named(n, r.verdict(kind, ans, opened))


def other_product(how):
    """An outsider is shown another product share of the honest 0: beside the true list of hashes, or with its hash at the place of 0. Or the list is empty."""
    def play(n):
        lists = dict(moved=lambda r, x: x, listed=lambda r, x: {**x, 0: H("pf", r.sid, 0, res(NS, Q, b"other"))}, empty=lambda r, x: {})
        r = Run(n, S3, **{"reply hashes": lists[how]})
        while r.last not in ("program1", "done"):
            r = Run(n, S3, **{"reply hashes": lists[how]})
        if r.last != "done":
            return False
        ans, opened = r.collect(("review", 0))
        ans[0]["pf"] = dict(moved=(ans[0]["pf"] + 1) % Q, listed=res(NS, Q, b"other"), empty=ans[0]["pf"])[how]
        return honest_named(n, r.verdict(("review", 0), ans, opened))
    return play


def false_key(own):
    def opened(r, o):
        key = bytes(32)
        rec, top, sig = r.p[4].st["rec"][0]
        if own:
            rec = dict(rec, pad=H("pad hash", rec["su"], 0, 4, key))
            top = {**top, 4: H(rec)}
        o[4, 0] = dict(key=key, record=(rec, top, sig))
    return lambda n: honest_named(n, lasts(n, S3, "main", "multiply", **dict(SAMPLE, **fit(opened))).settle())


def forged_answer(n):
    def answers(r, kind, ans): ans[1]["q"][4][0] = (ans[1]["q"][4][0] + 1) % Q
    r = lasts(n, S3, "main", "done", answers=answers)
    return honest_named(n, r.verdict(("early", (0,)), *r.collect(("early", (0,)))))


def other_key(where, out):
    """Party 4 answers toward 0 under another key and opens it, with a record that 0 signed: toward 5, or in an older set-up."""
    def play(n):
        old = world(n)
        where == "pair" or world(n, old=old)
        key, record = (old[0][5]["pk"][0], old[0][5]["rec"][0]) if where == "pair" else (old[0][4]["pk"][0], old[0][4]["rec"][0])

        def answers(r, kind, ans):
            p = r.p[4]
            ans[4]["q"][0] = {h: sum(q_parts(key, p.sid, "early", h, p.chi5, p.G, None)) % Q for h in kind[1]}
            r.resign(4, kind, ans)
        r = lasts(n, S4, "main", "done", out=out, answers=answers)
        r.hook["opened"] = lambda r, o: o.update({(4, 0): dict(key=key, record=record)})
        return honest_named(n, r.dispute(("early", (4,))))
    return play


def second_root(kind):
    """Party 4 signs a second root, with a record toward 0 on a key of its choice, and answers on this key. An outsider is shown the key as the opening of 0."""
    def play(n):
        key = bytes(32)

        def answers(r, _, ans):
            p = r.p[4]
            ans[4]["q"][0] = (review_parts(key, p.sid, (p.dg6, p.dg7, p.dg8, p.dg9), p.di, p.lnw, lane_draws(p.totals[2])) if kind[0] == "review" else
                              {h: sum(q_parts(key, p.sid, "early", h, p.chi5, p.G, None)) % Q for h in kind[1]})
            r.resign(4, kind, ans)

        def opened(r, o):
            rec, top, _ = r.p[0].st["rec"][4]
            rec = dict(rec, pad=H("pad hash", rec["su"], 4, 0, key))
            top = {**top, 0: H(rec)}
            o.clear()
            o[0, 4] = dict(key=key, record=(rec, top, n.sign(r.p[4].st["sk"], "records", KEY, rec["su"], 4, top)))
        return honest_named(n, lasts(n, S3, "main", "done", answers=answers, opened=opened).dispute(kind))
    return play


def older_mark(n):
    """Party 0 holds a mark on 4 from a session of another coordinator, and it refuses the next session."""
    lasts(n, S3, "main", "multiply", **bent("early"))
    return Run(n, S3, out=False).settle()


def made_up(r, j=0):
    """A complaint of 4 on j, on a session that never ran."""
    body = dict(r.p[4].complain(j=j)[0], why=(bytes(32), "early", bytes(32), None))
    return body, r.net.sign(r.p[4].st["sk"], "complaint", KEY, r.name, body)


def exit_by_mark(name, at):
    """Party 4 spoils a test and sends a made-up complaint in place of its answer."""
    def answers(r, kind, ans):
        if kind[0] == at:
            ans[4] = dict(complaint=dict(zip(("body", "sig"), made_up(r))))
    return lambda out: lambda n: cleared(lasts(n, S3, "main", CHEATS[name][0], out=out, **dict(CHEATS[name][1], answers=answers)))


def stops_on_mark(n, S=S3):
    """Party 4 stops at a step of the session and sends a made-up complaint on the first member in its place."""
    return lasts(n, S, "main", "multiply", multiply=lambda r, out: out.update({4: None}), complaints=lambda r: [(4, *made_up(r, S[0]))]).settle()


def partings(n):
    """Under all rules party 4 ends session after session on a made-up mark. The coordinator takes sets of T with no pair apart. It gives the number of sessions that ended with no name and no silence."""
    left, count = [0, 1, 2, 3, 5], 0
    while len(left) >= T - 1:
        S = sorted([4] + left[:T - 1])
        if stops_on_mark(n, S) != {("apart", (4, S[0]))}:
            return None
        left.remove(S[0])
        count += 1
    return count


def off_link(n):
    """The network hands 0 other bytes of 4 under a valid tag. The link of the coordinator is ideal, so under the rule these bytes are dropped unread."""
    def to(r, i, m):
        if i == 0 and not r.judge().keeps("link of the coordinator"):
            x = m["hand"][4][0]
            m = dict(m, hand={**m["hand"], 4: retag(r.p[4], 0, ((x[0] + O([1] + [0] * (2 * K - 2))) % Q, x[1]))})
        return m
    r = lasts(n, S3, "main", "multiply", out=False, **{"to multiply": to})
    return 4 in r.p[0].disk and honest_named(n, r.settle())


def other_place(move):
    """Among three honest parties the coordinator hands 0 the message that 1 made for 2, under the true head. With move it also exchanges the two places in the link."""
    def to(r, i, m):
        if i == 0:
            case = r.case(1)
            f = case["links"][-1]["fields"]
            body = f["to", 2]
            if move:
                f["to", 0], f["to", 2] = f["to", 2], f["to", 0]
            m = dict(hand={**m["hand"], 1: (body, bytes(32))}, heads={1: case})
        return m
    return lambda n: 1 in lasts(n, [0, 1, 2], "main", "multiply", **{"to multiply": to}).p[0].disk


def other_sum(n):
    """An outsider is shown, for D2 toward 4, the opening that 0 made for 1."""
    r = lasts(n, S3, "main", "done")
    (ans, opened), cases = r.collect(("early", (4,))), {j: r.case(j) for j in r.S}
    swap(r, next(x for x in cases[0]["links"] if x["step"] == "early"))
    return honest_named(n, r.judge().dispute(task=r.task, test="early", hs=(4,), cases=cases, answers=ans, opened=opened))


def older_record(out):
    """The corrupt verifier 4 complains on 0 with record, digits, paths and differences of an older set-up."""
    def play(n):
        old = world(n)
        made = n.ps[4].complain(j=0)[0]
        world(n, old=old)
        return frame(lambda r, b: dict(made, why=b["why"]), out=out)(n)
    return play


def beside_mark(n):
    """Party 4 fails a column test at 0, and party 5 commits a false cover toward 1. The dispute for 1 needs the answer of 0."""
    def up(r, out):
        p, old = r.p[5], r.p[5].toward
        p.toward = lambda h, c, use: old(h, c, use) + (use == ("cover", 0))
        out[5]["hand"][1] = p.commit(1, np.concatenate([p.y, p.lm, O([0, 0])]) % Q)
        p.toward = old
    return who(lasts(n, S4, "main", "multiply", upload=up, **bent("early")).dispute(("early", (1,)))) != {5}


def overlap(n):
    """Two calls are open, and the messages of an honest party arrive in the other order."""
    r = lasts(n, [0, 1, 2], "late", "toss3")
    sent = [{i: r.p[i].check(group=g, claims=claims(r)) for i in r.S} for g in (0, 1)]
    r.calls = {g: (claims(r), sent[g]) for g in (1, 0)}
    return any(not n.valid(r.vk[i], r.p[i].seal(group=g), "head", KEY, r.name, r.p[i].sid, i, r.task, head(n, r.copies(i, g))) for i in r.S for g in (0, 1))


def false_sum_of(forged):
    def play(n):
        r = lasts(n, S3, "main", "early", **({} if forged else {"reply z": lambda r, z: z + O([1] + [0] * (M - 1))}))
        (v, m, s), cases = r.sums["project", "z"], {j: r.case(j) for j in S3}
        if forged == "head":
            links = cases[4]["links"]
            links[2]["fields"]["z",] = links[2]["fields"]["z",] + 1
            cases[4] = r.forge(4, links)
        got = r.judge().sums(task=r.task, cases=cases, field=("project", "z"), value=v + (forged == "sum"), marks=m, sig=s)
        return got == {"coordinator"} if forged else not r.ok and not r.verdict(("early", (0, 1)), *r.collect(("early", (0, 1)))) and not got
    return play


def second_head(n):
    """Party 4 fails a test at 0 and shows an outsider a second head with its true message."""
    true = {}
    r = lasts(n, S3, "main", "multiply", early=lambda r, out: (true.update(x=out[4][0][0]), bent("early")["early"](r, out)))
    links = r.case(4)["links"]
    links[-1]["fields"]["to", 0] = true["x"]
    return honest_named(n, r.complaint(0, 4, case=r.forge(4, links)))


def other_hidden(n):
    r = lasts(n, [0, 1, 2], "main", "done")
    (ans, opened), other = r.collect(("review", 0)), {j: {p: (v + 1) % P for p, v in x.items()} for j, x in r.hidden.items()}
    return honest_named(n, r.judge().review(task=r.task, cases={j: r.case(j) for j in r.S}, answers=ans, opened=opened, replies=r.replies, hidden=other))


def stand_in(signed):
    """The coordinator hands 0 a head of the honest 1 in place of a tag, beside changed bytes, and 0 marks 1."""
    def to(r, i, m):
        if i == 0:
            case, (R, dg) = r.case(1), m["hand"][1][0]
            body = (R + 1) % Q, dg
            if signed:
                case["links"][-1]["fields"]["to", 0] = body
            m = dict(hand={**m["hand"], 1: (body, bytes(32))}, heads={1: case})
        return m
    return lambda n: 1 in lasts(n, S3, "main", "multiply", **{"to multiply": to}).p[0].disk


def stand_view(n):
    """Parties 0 and 1 are called on two lists of claims, and the head of 1 stands for its tag."""
    r = lasts(n, S3, "late", "toss3")
    both = claims(r), claims(r)[:1]
    out = r.log["check"] = {i: r.p[i].check(group=0, claims=both[i == 1]) for i in S3}
    r.calls[0] = both[1], out
    r.p[0].accept(group=0, hand={1: (out[1][0][0], bytes(32)), 4: out[4][0]}, heads={1: dict(links=r.copies(1), sig=r.p[1].seal(group=0))})
    return 1 in r.p[0].disk


def stand_digest(n):
    """Parties 0 and 1 get two values for the last opening, so they call Check on two digests, and the head of 1 stands for its tag."""
    r = lasts(n, S3, "late", "toss3", **{"to toss3": lambda r, i, m: dict(t=(m["t"] + (i == 1)) % P)})
    out = {i: r.p[i].check(group=0, claims=claims(r)) for i in S3}
    r.calls[0], r.replies["t2"] = (claims(r), out), (r.replies["t2"] + 1) % P  # the copies on the reply that 1 got
    r.p[0].accept(group=0, hand={1: (out[1][0][0], bytes(32)), 4: out[4][0]}, heads={1: dict(links=r.copies(1), sig=r.p[1].seal(group=0))})
    return 1 in r.p[0].disk


def rewritten(what):
    """Among three honest parties 1 gets another last opening, or is called on other claims. The coordinator writes the digest or the claims of 0 into the link of 1, under the true head, which stands for the tag."""
    def play(n):
        r = lasts(n, [0, 1, 2], "late", "toss3", **{"to toss3": lambda r, i, m: dict(t=(m["t"] + (i == 1 and what == "digest")) % P)})
        said = claims(r)
        out = r.log["check"] = {i: r.p[i].check(group=0, claims=said[:1] if (i, what) == (1, "claims") else said) for i in r.S}
        r.calls[0] = said, out
        r.p[0].accept(group=0, hand={1: (out[1][0][0], bytes(32)), 2: out[2][0]}, heads={1: dict(links=r.copies(1), sig=r.p[1].seal(group=0))})
        return 1 in r.p[0].disk
    return play


def listed(change):
    """On samples the coordinator spoils the tag and shows the true head, beside a changed listed field. It gives True if the honest prover is marked."""
    def play(n):
        j, h, n.pairkey = Pair(n, "prover"), Pair(n, "verifier"), n.rng.bytes(32)
        up = j.commit()
        h.keep(**up)
        m = j.prove()
        ok = h.check(vk=up["vk"], **dict(m, tag=bytes(32), listed=bytes(32) if change else m["listed"]))
        return h.mark if change else ok is True
    return play


def low_bits(n, heads=False):
    """Parties 4 and 5 move one top value by three units, which flips a decoded value, and fit the low parts of their shares to the lanes.
    With heads they show an outsider second heads that hold the hashes of the fitted shares, and the play works if it passes the review."""
    unit = Q / 2**BT

    def mult(r, out): out[4]["top"] = (out[4]["top"] + O([3] + [0] * (NS - 1))) % 2**BT

    def answers(r, kind, ans):
        if kind[0] != "review":
            return
        p, inv = r.p[4], pow(P, -1, Q)
        D = np.array([[const(d, O(np.arange(NS) == i)) for i in range(NS)] for d in p.di], float)
        at = {j: cen((r.sent("multiply", j)["top"] * Q >> BT) - r.p[j].pf * inv, Q) for j in BAD}
        box = [(float(x) / unit - 0.49, float(x) / unit + 0.49) for j in BAD for x in at[j]]
        x = linprog(np.zeros(2 * NS), A_eq=np.hstack([D, D]), b_eq=np.zeros(6), bounds=box)
        if x.status:
            return
        move = {j: P * O(int(v * 2**30) * (Q >> BT + 30) for v in x.x[NS * k:NS * k + NS]) for k, j in enumerate(BAD)}
        for j in BAD:
            ans[j]["pf"] = (r.p[j].pf + move[j]) % Q
        for j, i in ((4, 5), (5, 4)):
            ans[j]["q"][i][0] = (ans[j]["q"][i][0] - O(const(d, move[4]) for d in p.di)) % Q
            r.resign(j, kind, ans)
    r = lasts(n, [0, 4, 5], "main", "final", multiply=mult, answers=answers)
    if not heads:
        return cleared(r)
    (ans, opened), cases = r.collect(("review", 0)), {j: r.case(j) for j in r.S}
    for j in BAD:
        next(x for x in cases[j]["links"] if x["step"] == "multiply")["fields"]["hash",] = H("pf", r.sid, j, ans[j]["pf"])
        cases[j] = r.forge(j, cases[j]["links"])
    v, m, s = r.sums["multiply", "top"]
    return not r.ok and r.verdict(("review", 0), ans, opened, cases=cases) == set() == r.judge().sums(task=r.task, cases=cases, field=("multiply", "top"), value=v, marks=m, sig=s)


def again(n):
    """A second request of D1 brings other weights. Two answers on one residue show a sum on the pad of 0 and 1."""
    r, other = lasts(n, S3, "main", "done"), res(M, Q, b"other")
    p = r.p[0]
    a, b = p.answer(test="early", hs=(4,)), p.answer(test="early", hs=(4,), chi=other)
    return b is not None and (b["q"][1][4] - a["q"][1][4]) % Q == (other - p.chi5).dot(p.G.dot(stream(p.st["pk"][1], NS, Q, "upload", p.sid))) % Q


def ahead(n):
    """D1 comes before step 5, with weights of the coordinator, and step 5 follows. The answer and the opening of 0 read one residue."""
    r, other = lasts(n, S3, "main", "toss2", until="toss2"), res(M, Q, b"other")
    p, t = r.p[0], r.log["toss2"]
    a = p.answer(test="early", hs=(4,), chi=other)
    e = a and p.early(rnd={j: t[j][0] for j in S3}, tags={j: t[j][1][0] for j in (1, 4)})
    if not e:
        return False
    true = SUM.dot(e[4][0][0]) - p.chi.dot(r.sent("project") - p.G.dot(p.ct)) - sum(q_parts(r.p[4].st["pk"][0], p.sid, "early", 4, p.chi, p.G, None))  # q of 0 and 1 under the tossed weights
    return (a["q"][1][4] - true) % Q == (other - p.chi).dot(p.G.dot(stream(p.st["pk"][1], NS, Q, "upload", p.sid))) % Q


def early_review(miss):
    """After a whole session a second one stops at step 9, where party 0 has sent its claims or has not sent them. The review is asked there, and a pad key opens between the honest 0 and 1."""
    def play(n):
        lasts(n, S3, "main", "done")
        r = next(r for _ in range(400) for r in [Run(n, S3, until="lanes")] if r.sent("lanes", 1) is not None and (r.sent("lanes") is None) == miss)
        a, b, kind = r.p[0].review(), r.p[1].review(), ("review", 0)
        x = a and b and r.p[0].unlock(kind=kind, of=kind, i=1, q=b["q"], view=b["view"], sig=b["sig"])
        return bool(x) and x["key"] == r.p[0].st["pk"][1]
    return play


def no_name(seed):
    """The worlds with one cheater each, below Proposition N1. They have one vector of shares in use: in the first 0 moves its share of the square, and in the second 1 does."""
    logs, S = [], [0, 1, 2]
    for liar in (0, 1):
        n = Net(seed)
        st, sk, _ = world(n, bad=())
        xi, lam = res(3 * DEG, Q, "xi", seed), [weight(S, i) for i in S]
        part = lambda i, c: np.concatenate([O([0] * RANK * DEG), c * xi * pow(int(lam[i]), -1, Q) % Q])
        true = [st[i]["f"] + (liar == 1) * (part(0, 1) if i == 0 else part(1, -1) if i == 1 else 0) for i in S]
        tr = np.concatenate([mul(cut(sk)[a], cut(sk)[b]) for a, b in PAIRS])
        dealt = all((sum(w * f for w, f in zip(lam, true))[RANK * DEG:] - tr) % Q == 0)
        for i in S:
            st[i]["f"] = (true[i] + (i == liar) * part(i, 1)) % Q
            st[i]["seal"] = H("seal", st[i]["name"], st[i]["f"])
        for _ in range(40):
            r = Run(n, S, "late")
            if r.ok:
                break
        a = r.values()
        said = [(O(np.arange(NS) == 0), a[0])] + [(wa, (t - c - ws.dot(a * a)) % P) for (wa, ws, c), t in zip(formulas(r.p[0].inv, r.p[0].t), (r.p[0].t, r.p[0].t2))]
        failed = r.ok and not r.true() and not r.check(0, said)
        clean = not r.settle() and r.dispute(("early", tuple(S))) == set()
        logs.append((dealt, failed, clean, H(r.log, r.sigs)))
    return all(all(x[:3]) for x in logs) and logs[0][3] == logs[1][3]


def moved(n_, t_, S, i, j):
    """The values at all points of the polynomial of degree below t_ with 0 at 0, 1 at i and 0 on S without i and j."""
    pts = [0] + [k + 1 for k in S if k != j]
    return [lag(pts, k + 1)[pts.index(i + 1)] for k in range(n_)]


def no_name_anywhere(seed):
    """Proposition N1. In world A party 0 takes a moved share in all sessions. In world B the deal is another sharing of the square, on which 0 is honest and 1 and all outside S move.
    At 3 of 6 these are four parties, more than T - 1, so the runs test the coupling only."""
    S, zeta, g, big = [0, 1, 2], res(3 * DEG, Q, "zeta", seed), moved(N, T, [0, 1, 2], 0, 1), moved(25, 17, list(range(17)), 0, 1)
    ok = sum(x != 0 for k, x in enumerate(big) if k) == 9 and all(sum(w * big[k] for w, k in zip(lag([k + 1 for k in U], 0), U)) % Q == 0 for U in (list(range(17)), list(range(8, 25))))
    logs, lift = [], lambda c: np.concatenate([O([0] * RANK * DEG), c * zeta % Q])
    for b in (0, 1):
        n = Net(seed)
        st, sk, _ = world(n, bad=())
        tr = np.concatenate([mul(cut(sk)[u], cut(sk)[v]) for u, v in PAIRS])
        true = [(st[k]["f"] + b * lift(g[k])) % Q for k in range(N)]
        ok &= all(all((sum(weight(U, k) * true[k] for k in U)[RANK * DEG:] - tr) % Q == 0) for U in (S, [3, 4, 5], [0, 2, 4]))
        for k in range(N):
            st[k]["f"] = (true[k] - lift(g[k]) * (k == 1 or k not in S) if b else true[k] + lift(k == 0)) % Q
            st[k]["seal"] = H("seal", st[k]["name"], st[k]["f"])
        read = lambda r: (r.log, r.ok and r.true(), r.ok and r.settle())  # right after the session, since the parties hold one at a time
        runs = [[read(Run(n, U, "late")) for _ in range(4)] for U in (S, [0, 3, 4], [1, 2, 5])]
        ok &= not any(x[1] for U in runs[:2] for x in U) and any(x[1] for x in runs[2]) and not any(x[2] for U in runs for x in U)
        logs.append(H([x["f"] for x in st], [x[0] for U in runs for x in U]))
    return ok and logs[0] == logs[1]


def on_samples(liar, how=None):
    """One pair on samples. It gives the name that the judge says. The liar is the prover, with a moved claim, or the verifier, with a complaint that has no cause."""
    def play(n):
        j, h = Pair(n, "prover", liar == "prover"), Pair(n, "verifier", liar == "verifier")
        up = j.commit()
        if how == "record":
            up["rec"] = dict(up["rec"], ctr=bytes(32))
            up["sig"] = n.sign(j.sk, "record", up["rec"])
        vh = h.keep(**up)
        if vh is None:
            return None
        c = j.claim(gamma=res(16, Q, n.rng.bytes(8)))
        if liar == "prover":
            x = c["x"][0], (c["x"][1] + 1) % Q, c["x"][2]
            c = dict(x=x, sig=n.sign(j.sk, "head", x))
        if h.test(x=c["x"]) == (liar == "prover"):
            return "a false verdict"
        if how == "forged":  # from public values, against a verifier with no mark
            body = dict(read=H(c["x"]), num=O(Pair.low), path=[[bytes(16)] * 2] * len(Pair.low), diffs={}, ctr=up["ctr"], top=up["top"], rec=(up["rec"], up["sig"]))
            return Pair(n, "judge").rule(body=body, by=bytes(32), vh=vh, vk=up["vk"], **c)
        body, by = h.complain()
        if how == "path":
            body["path"][3][1] = bytes(16)
        if how in ("deep", "shallow"):
            t = next(t for t in body["diffs"] if t % 2 == (how == "shallow"))
            body["diffs"][t] = body["diffs"][t] + 1
        if how == "counter":
            body["ctr"] = [[(v + 32) % smp.STEPS for v in t] for t in body["ctr"]]
        body["top"] = body["top"] + 2**20 * (how == "top")
        return Pair(n, "judge").rule(body=body, by=n.sign(h.sk, "complaint", body) if h.corrupt else by, vh=vh, vk=up["vk"], **c)
    return play


said = lambda name, *a: lambda n: on_samples(*a)(n) == name


def shallow_tree(r, b):
    b["path"][0], b["dig"][0] = b["path"][0][:1], 1 - (b["dig"][0] >> B - 1 ^ 1)
    return b


both = lambda f: [f(out=True), f(out=False)]
TABLE = [
    ("record fields", "a record with false fields has an honest verifier named", [bad_record("field"), said("verifier", "prover", "record"), bad_record("signed tree")]),
    ("record signed", "a record with no signature has an honest verifier named", [bad_record("sig")]),
    ("own bound", "a rare long projection has an honest party named", [luck(SY, 3, "project")]),
    ("bound at the judge", "a long sample with its true projection has no name", both(lambda out: cheat("long_z", out=out))),
    ("relay signed", "a prover gets a verdict and leaves no certificate", [unsigned]),
    ("stand in signed", "a changed head marks an honest prover", [stand_in(True)]),
    ("stand in on the bytes", "a true head beside changed bytes marks an honest prover", [stand_in(False)]),
    ("stand in at the own place", "a true head beside the message for another party marks an honest prover", [other_place(False)]),
    ("stand in on the own view", "a head on another digest marks an honest prover", [stand_digest]),
    ("stand in on the call", "a head on other claims marks an honest prover", [stand_view]),
    ("stand in on listed bytes", "a true head beside a changed listed field marks an honest prover on samples", [listed(True)]),
    ("chains by call", "two open calls make an honest party silent", [overlap]),
    ("public tests", "a false opening of a toss leaves the honest parties silent", [cheat("toss%d" % e, out=o, win=blamed) for e in (1, 2, 3, 4) for o in (True, False)]),
    ("counts and ranges", "a longer opening, or a skip beside squares with roots, leaves an honest party silent", [cheat(x, out=o, win=lambda r: honest_named(r.net, r.settle())) for x in ("long_R", "skip") for o in (True, False)]),
    ("public misses", "a false product leaves the honest parties silent", [lambda n: blamed(no_root(n, "late")), cheat("product", win=blamed)]),
    ("silence", "a party that sends nothing is not silent", [mute(x, S3, True, cleared) for x in STEPS]),
    ("report of tags", "a spoiled tag leaves its receiver silent", [spoils(x, y) for x, y in SPOILED]),
    ("refused complaint", "a complaint whose hash fits no chain ends a session with no name and no silence", both(lambda out: cheat("complaint", out=out)) + both(lambda out: cheat("last_complaint", out=out)) + both(lambda out: late("complaint", out, cleared))),
    ("last value from omega", "a moved omega sets no mark and leaves an honest verifier silent", both(lambda out: late("omega", out, lambda r: not r.ok and who(r.settle()) == {0}))),
    ("members from the task", "a start on another set leaves an honest party silent, or opens the key of an honest pair", [other_set("silent"), other_set("key")]),
    ("order before writes", "a refused request opens the key of an honest pair, or names an honest party", [stray("key"), stray("name")]),
    ("kept after a failure", "honest parties cannot answer and are silent, and a cheater has no name", [cheat(x, win=muted) for x in ("sample", "z", "cover", "product")]),
    ("beside a mark", "a party that holds a mark is silent in a dispute on another cheater", [beside_mark]),
    ("set-up from the task", "a record of an older set-up names an honest party", both(older_record) + both(lambda out: other_key("older", out))),
    ("place of the record, names in the record", "the key of another pair names an honest party", both(lambda out: other_key("pair", out))),
    ("signer of the record", "a second root with a key of choice names an honest end at an outsider", [second_root(k) for k in (("early", (4,)), ("early", (1,)), ("review", 0))]),
    ("older mark", "a party that refuses on a mark of another session is silent", [lambda n: honest_named(n, older_mark(n))]),
    ("no complaint for an answer", "a made-up mark ends a dispute or a review with no name and no silence", both(exit_by_mark("sample", "early")) + both(exit_by_mark("last_cover", "final")) + both(exit_by_mark("product", "review"))),
    ("link of the coordinator", "other bytes under a valid tag leave an honest verifier silent", [off_link]),
    ("no cause", "a party that reports a failure with no cause is not silent", [cheat(x) for x in ("says_K4", "says_K3", "says_K8", "says_K7")]),
    ("silent on a false answer", "an answer with a false signature, on another view or with a value left out leaves a cheater with no name", [cheat(x, out=o) for x in ("no_sig", "view", "last_view", "short", "no_pf", "five") for o in (True, False)]),
    ("view from the copies", "another view beside a true signature leaves an honest end silent", [cheat(x, out=o, win=lambda r: honest_named(r.net, r.settle())) for x in ("field", "last_field") for o in (True, False)]),
    ("K3 on B3", "a long sample with its true projection passes step 5, beside a coordinator that makes no test", [lambda n: lasts(n, [0, 4, 5], "main", "multiply", upload=shift(), lax=True).sent("multiply") is not None]),
    ("marked", "a complaint with no mark shows digits, and a long shift passes", [no_mark]),
    ("complaint signed", "a forged complaint names an honest verifier", [forged_complaint, said("verifier", None, "forged")]),
    ("case", "a complaint on a step with no test on digits, or from outside the set, names an honest prover", both(lambda out: frame(why="upload", out=out)) + [stranger]),
    ("tested bytes", "a second head of the prover names an honest verifier", [second_head]),
    ("record at the judge", "a record of the verifier's making names an honest prover", both(lambda out: frame(own_record, out=out))),
    ("leaves", "a false path names an honest prover", both(lambda out: frame(false_path, out=out)) + [said("prover", "verifier", "path")]),
    ("differences", "false differences name an honest prover", both(lambda out: frame(false_diff, out=out)) + [said("prover", "verifier", x) for x in ("deep", "shallow")]),
    ("counters", "false counters name an honest prover on samples", [said("prover", "verifier", "counter")]),
    ("listed samples", "false listed samples name an honest prover on samples", [said("prover", "verifier", "top")]),
    ("depth, leaves", "a path of another depth names an honest prover", [frame(shallow_tree)]),
    ("head signed", "a changed opening names an honest prover", [frame(links=bend_link("early", move_R))]),
    ("chain", "changed differences of round 1 name an honest prover", [frame(links=bend_link("upload", move_row), reseal=x) for x in (False, True)]),
    ("digest in the head", "another digest names or marks an honest prover", [frame(links=bend_link("early", lambda r, x: x.update(dg=bytes(32)))), rewritten("digest")]),
    ("totals in the head", "another total names an honest prover", [frame(links=bend_link("early", lambda r, x: x.update(totals=x["totals"][::-1])))]),
    ("claims in the head", "other claims name or mark an honest prover", [frame(links=bend_link("check", lambda r, x: x.update(call=(0, x["call"][1][:1]))), why="check", form="late"), rewritten("claims")]),
    ("receiver in the head", "the message for another verifier names or marks an honest prover", [frame(links=bend_link("early", swap)), other_place(True), other_sum]),
    ("replies", "other opened values name an honest prover at the final test", [frame(why="final", replies=lambda r: dict(r.replies, t=(r.replies["t"] + 1) % P))]),
    ("labels from the accused", "a second head with another digest at step 9 names an honest end", [other_lanes]),
    ("member", "an answer for a party outside the set names an honest party", [not_listed]),
    ("formed weights", "an answer under other weights gives a sum on the phases of two honest samples", [pad_sum("weights")]),
    ("joined q", "the parts of q give a sum on the phases of two honest samples, and in the review a sum on a pad", [pad_sum("parts"), pad_sum("review")]),
    ("pad key apart", "an opened key gives an outsider a tag that the honest end takes", [outsider_tag]),
    ("answer signed", "a forged answer names an honest party", [forged_answer]),
    ("each sender", "a false sample, projection, cover or fitted claim has no name", [cheat(x) for x in ("sample", "z", "cover", "last_cover", "fixed")]),
    ("partners from the task", "a q for a party outside the set fits the sum of a cheater", [cheat(x, out=o) for x in ("extra_q", "extra_opening") for o in (True, False)]),
    ("pairs agree", "a fitted q has no name", [cheat("q"), cheat("opening_q")]),
    ("both ends silent", "two cheaters that differ and open nothing are not silent", both(two_ends(False))),
    ("opener silent", "a cheater that opens a key on which its partner fits is not silent", both(two_ends(True))),
    ("q signed", "a forged answer opens the key of an honest pair", [key_opens("forged")]),
    ("q on the own view", "an answer for another verifier opens the key of an honest pair", [key_opens("view")]),
    ("q differs", "an equal answer opens the key of an honest pair", [key_opens("equal")]),
    ("key on the record", "a false key names an honest party", [false_key(False)]),
    ("other end", "a key under a record of the own making names an honest party", [false_key(True)]),
    ("sums", "a false sum of the coordinator has no name", [false_sum_of(False)]),
    ("sum signed", "a forged sum names an honest coordinator", [false_sum_of("sum")]),
    ("parts under the sum", "a second head of a cheater names an honest coordinator", [false_sum_of("head")]),
    ("hidden in the head", "other returned values name an honest party", [other_hidden]),
    ("after C7", "a square with no root has no name", [lambda n: cleared(no_root(n))]),
    ("never ready", "a session with true squares and no root ends as ready", [zero_slot]),
    ("lanes from the squares", "numbers that are relayed after a miss of C7 name an honest party", [relayed_t]),
    ("own lanes", "a rare long mask has an honest party named", [luck(SLG, 2**15, "done")]),
    ("hash of the product", "low parts that are fitted to the lanes leave a false product with no name", [low_bits] * 3),
    ("listed hash", "second heads with the hashes of fitted shares pass the review at an outsider", [lambda n: low_bits(n, True)] * 3),
    ("own hash", "another hash at the own place names an honest party", [other_product("listed")]),
    ("product at an outsider", "a moved product share names an honest party", [other_product("moved")]),
    ("rounding", "a false top part has no name", [cheat("top")]),
    ("lane bound", "long masks of lanes have no name", [cheat("long_lanes")]),
    ("lane class", "a false product or opening has no name", [cheat("product"), cheat("opening")]),
]
IDLE = [  # the last entry holds the further rules whose drop lets the plays work
    ("depth", "the depth of a path alone", [frame(shallow_tree)], "leaves"),
    ("once", "one answer for each dispute", [again], "formed weights"),
    ("no later step", "the end of the session at an answer", [ahead], "sent, formed weights"),
    ("place of the record", "the place of a record alone", both(lambda out: other_key("pair", out)), "names in the record"),
    ("names in the record", "the names in a record alone", both(lambda out: other_key("pair", out)), "place of the record"),
    ("trees", "the check of trees beside the record", [bad_record("tree")], "record fields"),
    ("sent", "the sent step before an answer", [ahead], "no later step, formed weights"),
    ("sent", "the sent step before a review", [early_review(False), early_review(True)], "q differs"),
    ("answered", "the own answer before a key opens", [key_opens("unasked")], "q differs"),
    ("partner", "a partner from the set when a key opens", [key_opens("stranger")], "q signed"),
    ("one view", "one view in all chains at a judge", [other_view], "answer signed"),
    ("a hash for each member", "one hash for each member", [other_product("empty")], "own hash, product at an outsider"),
]


def main():
    bad = []

    def check(text, ok):
        print("%-4s %s" % ("ok" if ok else "FAIL", text))
        bad.extend([text] * (not ok))
    controls(check, TABLE, [x[:3] for x in IDLE], [honest(S, f, o) for f in ("main", "late") for S, o in (([0, 1, 2], True), (S3, True), (S4, False), ([0, 1, 2, 3, 4], True))] + [listed(False)])
    live = [bool(p(Net(0, [x[0], *x[3].split(", ")]))) and not p(Net(0, x[3].split(", "))) for x in IDLE for p in x[2]]
    check("each of these plays works once further rules are dropped with its own, and fails if only those are dropped: %d of %d" % (sum(live), len(live)), all(live))
    print("     %d rows with %d plays" % (len(TABLE), sum(len(x[2]) for x in TABLE)))
    got = [older_mark(Net(0)), stops_on_mark(Net(1))]
    check("a true and a made-up mark of another session, in place of a step of the session, put the pair apart", got == [{("apart", (0, 4))}, {("apart", (4, 0))}])
    got = partings(Net(0))
    check("under all rules made-up marks end %s sessions of one cheater with no name and no silence, and then it fits no set (N - T + 1 = %d)" % (got, N - T + 1), got == N - T + 1)
    got = [sum(rolled_back(Net(i), x) for i in range(5)) for x in (True, False)]
    check("outside the model, a disk that rolls back after a complaint: a long shift passes in %d of 5, and in %d of 5 with the mark kept" % tuple(got), got == [5, 0])
    got = sum(spoils(x, y, lambda z: z <= {("silent", 1)})(Net(i)) for i, (x, y) in enumerate(SPOILED))  # party 1 is silent if it misses K6
    check("under all rules a spoiled tag whose sender signs its head leaves no name, and neither end silent: %d of %d steps" % (got, len(SPOILED)), got == len(SPOILED))
    runs = [named(x, S, o) for x in CHEATS for S, o in ((S3, True), (S4, False))] + [late(x, o) for x in LATE for o in (True, False)] + [lambda n: alone(no_root(n))] * 2
    got = sum(bool(p(Net(i))) for i, p in enumerate(runs))
    check("cheats beside an honest coordinator leave the cheater alone named or silent, and an outsider gives the same name: %d of %d, on %d kinds" % (got, len(runs), len(CHEATS) + len(LATE) + 1), got == len(runs))
    print("     with signed heads %d, of which %d named and %d silent" % (sum(o for o, _ in SEEN), SEEN.count((True, True)), SEEN.count((True, False))))
    got = sum(np.linalg.eigvalsh(g @ g.T)[-1] > GRAM for g in (gmat(H(i)).astype(float) for i in range(1000)))
    check("K2 misses in %d of 1000 draws, so no play reads it" % got, got == 0)
    runs = [mute(x, S, o, alone) for x in STEPS for S, o in ((S3, True), (S4, False))]
    got = sum(bool(p(Net(i))) for i, p in enumerate(runs))
    check("a cheater that sends nothing is silent alone: %d of %d, at %d steps" % (got, len(runs), len(STEPS)), got == len(runs))
    got = [sum(said(x, x)(Net(i)) for i in range(20)) for x in ("prover", "verifier")]
    check("on samples a moved claim names the prover in %d of 20, and a complaint with no cause names the verifier in %d of 20" % tuple(got), got == [20, 20])
    got = sum(no_name(i) for i in range(3))
    check("late form, a moved share of the square at 0 or at 1: both deals are sharings of the square, all bytes are equal, Check fails and all disputes are clean in %d of 3" % got, got == 3)
    got = sum(no_name_anywhere(i) for i in range(2))
    check("the worlds of Proposition N1: a share that is moved everywhere, or another deal with 1 and all outside the set moved; equal stores and bytes, and nine movers at 17 of 25, in %d of 2" % got, got == 2)
    print("FAILED" if bad else "all checks pass")
    raise SystemExit(int(bool(bad)))


if __name__ == "__main__":
    main()
