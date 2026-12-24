"""A process of resets_links_inputs.py: batches, steps after the message and runs, with the variants of Tables A and B."""
from _resets_links_party import *


def seal_key(net, summed, guards, j, tags, *label):
    """The key of the stream over a sealed message. tags lists one tag for each entry of guards but j."""
    out = H("seal", summed, guards, j, label, sum32(tags) if summed else tags)
    net.rule([t for t in tags if not summed or tags.count(t) % 2], out)
    return out


def plan(pro, prog, prep, guards):
    """For each round the place, its senders and whether it is sealed."""
    few = pro["f"] + 1
    if prog == "key":
        return [("rho", prep, False), ("t", prep[:few], True) if pro["panel"] else ("t", prep, False)]
    return [("D", sorted(set(guards)), False), ("u", sorted(sorted(prep, key=lambda l: l in guards)[:few]), True)]


class Proc(Links):
    def names(s):
        m = s.mem
        return {x["rid"] for x in m["items"].values()} | {r for x in [m["batch"]] if x for r in (x["rid"], x["born"]) if r} | {r for x in [m["run"]] if x for r in x["rids"]}

    def src(s, *label): return sum(phi(U, s.name) * s.net.one(k, U, *label) for U, k in s.store["seeds"].items())
    def share(s, kid): return s.store["shares"].get(kid)
    def same(s, *xs): return all(s.whole(x["kid"]) == x["mark"] for x in xs)   # the print of the store, at each step on a name
    def linked(s, lid, *xs): s.base(not s.net.strict or s.corrupt or lid is None or all(x["link"] == H(s.link_print(lid)) for x in xs if x))
    def approve(s, kid, message): s.mem["approved"].add((kid, message))       # the caller

    def sealed(s, use, lid, guards, senders, term, g, r):
        """The term under its seal, and the own tags."""
        tag = lambda a, b, l: s.mac(use, lid, l, r, g, a, b)
        if term is not None:
            term += s.net.one(seal_key(s.net, s.pro["summed"], guards, s.name, [tag(l, s.name, l) for l in guards if l != s.name], r, g))
        return dict(term=term, tags={j: tag(s.name, j, j) for j in senders if j != s.name} if s.name in guards else {})

    @step("kid", "lid", "draw")
    def salt(s, kid, lid, draw):
        s.base(s.share(kid) or kid == H("profile", s.pro))
        s.need(form_from_profile=(lid is not None) == s.pro["links"])
        if lid is not None:
            r = s.mem["links"].get(lid)
            s.need(held_at_salt=r is not None, setup_of_link=lambda: not r or r["setup"] == s.store["name"])
        mark = H("print", s.whole(kid), s.link_print(lid) if lid is not None else None)
        s.mem["salt"] = dict(salt=s.net.F(s.store["kept"], "salt", s.name, mark, s.count(), draw), kid=kid, lid=lid, mark=s.whole(kid), link=lid and H(s.link_print(lid)))
        return s.mem["salt"]["salt"]

    @step("kid", "lid", "prep", "guards", "prog", "carried", "salts")
    def join(s, kid, lid, prep, guards, prog, carried, salts):
        a, pro = s.mem["salt"], s.pro
        s.base(a and not s.mem["batch"] and salts.get(s.name) == a["salt"] and kid == a["kid"] and s.same(a) and set(salts) == set(prep))
        s.base(rising(prep) and set(prep) <= set(range(s.store["size"])) and set(guards) <= set(prep))
        s.base((prep, guards) == (list(range(s.store["size"])),) * 2 if prog == "key" else s.share(kid) and len(prep) == pro["M"] and len(guards) == pro["T"] and prog in ("attempt", "gate"))
        s.need(guards_once=rising(guards), lid_of_request=lid == a["lid"])
        s.listed(lid, prep)
        item = s.mem["items"].get(carried)
        s.base(carried is None or item and item["kind"] == "nonce" and s.same(item) and (item["kid"], item["prep"], item["guards"]) == (kid, prep, guards))
        s.need(carried_lid=not item or item["lid"] == lid)
        s.linked(lid, a, item)
        rid = H("name", s.store["name"], kid, s.part("lid in name", lid), prep, guards, prog, carried, salts)
        macs = {v: s.mac("join", lid, v, rid, s.name, v) for v in prep if v != s.name}
        if item:
            s.mem["items"] = {k: x for k, x in s.mem["items"].items() if k != carried and x.get("nonce") != carried}
        s.mem.update(salt=None, batch=dict(rid=rid, kid=kid, lid=lid, prep=prep, guards=guards, prog=prog, g=rid, r=0, got=[], mark=a["mark"], link=a.get("link"), xi=item and item["xi"], born=item and item["rid"]))
        s.net.names[rid] = prep, set(guards)
        s.net.hold(s, rid)
        if lid is None or s.mem["links"].get(lid, {}).get("secret"):
            s.net.formed[s.name, s.pid, rid] = s.pid, lid
        return dict(macs=macs, note=None if s.forms("note after join") else s.note())

    def note(s): return s.net.F(s.store["kept"], "joined", s.name, s.store["name"], s.mem["batch"]["rid"], size=64) if s.pro["noted"] else None

    def wire_of(s, b, r):
        """The point of what round r opens."""
        rid, a = b["rid"], number(b["got"][:1])
        if b["prog"] == "key":
            return s.src("rho", rid) if r == 1 else a * s.src("s", rid) + s.src("e", rid)
        xi = b["xi"] or s.src("xi", rid)
        return xi - s.src("m", rid) if r == 1 else a * xi + s.src("m2", rid)

    def send(s, b):
        b["r"] += 1
        place, senders, seal = plan(s.pro, b["prog"], b["prep"], b["guards"])[b["r"] - 1]
        term = lagrange(senders, s.name) * s.wire_of(b, b["r"]) + s.pad("pad", b["lid"], senders, b["r"], b["g"]) if s.name in senders else None
        out = s.sealed("tag", b["lid"], b["guards"], senders, term, b["g"], b["r"]) if seal else dict(term=term, tags={})
        return dict(out, note=s.note() if b["r"] == 1 else None)

    def verdict_terms(s, lid, who, g, lines, *blind):
        gap = sum(number("weight", g, i) * x for i, x in enumerate(lines))
        return {v: lagrange(who, s.name) * s.net.times(s.src("blind", v, *blind), gap) + s.pad("verdict", lid, who, v, g) for v in who}

    @step("total")
    @closes("batch")
    def joined(s, total):
        b = s.mem["batch"]
        s.base(b and b["r"] == 0 and s.same(b) and total == sum32(s.mac("join", b["lid"], l, b["rid"], l, s.name) for l in b["prep"] if l != s.name))
        return s.send(b)

    @step("value", "notes")
    @closes("batch")
    def reply(s, value, notes):
        b = s.mem["batch"]
        s.base(b and 1 <= b["r"] <= 2 and len(b["got"]) < b["r"] and s.same(b))
        if s.pro["noted"] and b["r"] == 1:
            s.base(set(notes) | {s.name} == set(b["prep"]) and all(len(x) == 64 for x in notes.values()))
            notes = {**notes, s.name: s.note()} if s.keeps("own note") else notes
        b["got"].append(value)
        b["g"] = H("chain", b["r"], b["g"], value, s.part("notes in chain", notes))
        if b["r"] == 1:
            return s.send(b)
        out = s.verdict_terms(b["lid"], b["prep"], b["g"], [s.wire_of(b, r) - b["got"][r - 1] for r in (1, 2)], b["rid"])
        b["own"] = out.pop(s.name)
        return out

    @step("total")
    @closes("batch")
    def verdict(s, total):
        b, m = s.mem["batch"], s.mem
        s.base(b and "own" in b and s.same(b) and total + b["own"] == 0)
        g, rid, keep = b["g"], b["rid"], {k: b.get(k) for k in ("kid", "lid", "prep", "guards", "mark", "link")}
        if b["prog"] == "key":
            s.store["shares"][H("keyname", g)] = dict(s=s.src("s", rid), pro=s.pro)
        elif b["prog"] == "gate":
            m["items"][g, "gate"] = dict(keep, kind="gate", rid=rid, mask=s.src("gate", rid))
        else:
            m["items"][g, "nonce"] = dict(keep, kind="nonce", rid=b["born"] or rid, xi=b["xi"] or s.src("xi", rid))
            m["items"][g, "attempt"] = dict(keep, kind="attempt", rid=rid, nonce=(g, "nonce"), state="ready")
        m["batch"] = None
        return g

    # Steps after the message on cores: all of S send under pads from layer keys.
    def core(s, at, wire_, d):
        S = at["guards"]
        return lagrange(S, s.name) * wire_ + sum((1 if s.name < l else -1) * s.net.one(s.layer(at["use"], at["kid"], l), "step", at["kid"], s.part("labels lid", at["use"]), d) for l in S if l != s.name)

    @step("attempt", "message", "lid?")
    def top(s, attempt, message, lid=None):
        at = s.mem["items"].get(attempt)
        s.base(at and at.get("state") == "ready" and s.same(at) and s.name in at["guards"] and (at["kid"], message) in s.mem["approved"] and s.pro["kind"] == "cores")
        at.update(state="top", message=message, use=at["lid"] if lid is None or s.keeps("step lid") else lid, d=H("view", attempt, message))
        s.linked(at["use"], at)
        return s.core(at, s.src("top", at["rid"]), at["d"])

    @step("attempt", "top")
    def nonce(s, attempt, top):
        at = s.mem["items"].get(attempt)
        s.base(at and at.get("state") == "top" and s.same(at) and at["nonce"] in s.mem["items"])
        xi = s.mem["items"].pop(at["nonce"])["xi"]
        del s.mem["items"][attempt]
        return s.core(at, xi + number("c", at["message"], top) * s.share(at["kid"])["s"], H("reply", at["d"], top))

    # A run among O: approval, Top and Shift on each attempt, and for the first one a check, Low and Release, the last two on a panel.
    @step("kid", "online", "signers", "again", "mu", "items", "lid?")
    @closes("run")
    def start(s, kid, online, signers, again, mu, items, lid=None):
        m, pro = s.mem, s.pro
        m["run"] = None
        got = [m["items"].get(x) for x in items]
        ats = [x for x in got if x and x["kind"] == "attempt"]
        s.base(pro["kind"] == "runs" and s.name in online and all(got) and ats and [x["kind"] for x in got if x["kind"] != "attempt"] == ["gate"] and len(set(items)) == len(items))
        s.base(all((x["kid"], x["guards"]) == (kid, online) for x in got))
        s.base(rising(signers) and len(signers) == pro["f"] + 1 and set(signers) <= set(online) and (s.name not in signers or (kid, mu) in m["approved"]))
        s.base(all(x["state"] == "ready" for x in ats) and s.same(*got) and (not again or pro["approval"]))
        s.need(run_one_lid=len({x["lid"] for x in got}) == 1)
        use = ats[0]["lid"] if lid is None or s.keeps("step lid") else lid      # a run reads the keys of one link, by (L2)
        s.linked(use, *got)
        kept = m["kept"] or {}
        if again:
            s.need(kept_approval=bool(kept), kept_kid=lambda: kept.get("kid", kid) == kid, kept_mu=lambda: kept.get("mu", mu) == mu, kept_sets=lambda: kept.get("sets", (online, signers)) == (online, signers))
        for x in ats:
            x["state"] = "run"
        g = H("run", s.store["name"], kid, online, signers, mu, again, kept.get("g") if again else None, items)
        m["run"] = dict(kid=kid, O=sorted(set(online)), guards=online, S=signers, mu=mu, g=g, g0=g, at=ats[0], ats=ats, gate=[x for x in items if x[1] == "gate"][0], lid=use,
                        rids=[x["rid"] for x in got], got=[], stage="approve" if pro["approval"] and not again else "top", items=items)
        if s.name in signers and s.name not in s.net.fallen:
            s.net.started.setdefault((kid, mu, tuple(signers), g), set()).add(s.name)
        if m["run"]["stage"] == "top":
            return s.run_top()
        macs = {v: s.vote(s.name, v) for v in set(online) if v != s.name} if s.name in signers else {}
        return dict(macs=macs, early=None if s.keeps("top after test") else s.run_top(True))

    def vote(s, a, v): return s.net.F(s.lasting(v if a == s.name else a), "approve", s.store["name"], s.part("vote on name", s.mem["run"]["g0"]), s.part("vote ends", (a, v)))

    @step("total")
    @closes("run")
    def approvals(s, total):
        r = s.mem["run"]
        s.base(r and r["stage"] == "approve" and s.same(r["at"]))
        s.need(approvals_test=total == sum32(s.vote(l, s.name) for l in r["S"] if l != s.name))
        s.mem["kept"] = dict(g=r["g0"], kid=r["kid"], mu=r["mu"], sets=(r["guards"], r["S"]))
        return s.run_top()

    def run_term(s, r, who, x, place): return lagrange(who, s.name) * x + s.pad("pad", r["lid"], who, len(r["got"]) + 1, r["g"], place) if s.name in who else None

    def run_top(s, early=False):
        r, n = s.mem["run"], s.net
        if not early:
            r["stage"] = "shift"
        if not s.corrupt and not n.signed(r["kid"], r["mu"]):
            n.unsigned.append((r["kid"], r["mu"]))
        who = r["S"] if s.pro["panel"] else r["O"]
        terms = [s.run_term(r, who, s.src("top", at["rid"]), i) for i, at in enumerate(r["ats"])]
        return [s.sealed("tag", r["lid"], r["guards"], who, x, r["g"], (1, i)) if s.pro["panel"] and s.forms("top gated") else dict(term=x, tags={}) for i, x in enumerate(terms)]

    @step("value")
    @closes("run")
    def run_reply(s, value):
        r = s.mem["run"]
        s.base(r and r["stage"] in ("shift", "check") and s.same(*r["ats"]) and len(value) == len(r["ats"]))
        r["got"].append(value)
        r["g"] = H("chain", len(r["got"]), r["g"], value)
        rid, cs = r["at"]["rid"], [number("c", r["mu"], top) * s.share(r["kid"])["s"] for top in r["got"][0]]
        if r["stage"] == "shift":
            r["stage"] = "check"
            return [s.run_term(r, r["O"], x + s.src("zeta", at["rid"]), i) for i, (at, x) in enumerate(zip(r["ats"], cs))]
        out = s.verdict_terms(r["lid"], r["O"], r["g"], [s.src("top", rid) - r["got"][0][0], cs[0] + s.src("zeta", rid) - r["got"][1][0]], "run", rid)
        z = cs[0] + [s.mem["items"].pop(at["nonce"])["xi"] for at in r["ats"]][0]
        r.update(stage="pass", own=out.pop(s.name), low=z + s.mem["items"].pop(r["gate"])["mask"], z=z)      # the low part of A y - c s2 fixes the response, and follows from it
        return out

    def opened(s, r, x):
        who = r["O"][-s.pro["f"] - 1:]
        return [s.run_term(r, who, r[x], x)] if s.name in who else []

    @step("total")
    @closes("run")
    def run_low(s, total):
        r = s.mem["run"]
        s.base(r and r["stage"] == "pass" and s.same(r["at"]) and total + r["own"] == 0)
        r["stage"] = "release"
        return s.opened(r, "low")

    @step()
    @closes("run")
    def run_release(s):
        r = s.mem["run"]
        s.base(r and r["stage"] == "release" and s.same(r["at"]))
        if not s.corrupt:
            s.net.released.add(r["at"]["rid"])
        s.mem.update(run=None, kept=None)
        s.mem["items"] = {k: x for k, x in s.mem["items"].items() if k not in r["items"]}
        return s.opened(r, "z")
