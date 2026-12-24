"""Parties for varve_missing_inputs.py: the two rounds for missing parts (proofs/varve.md, Table A)."""
from _varve_forms_run import *

BASE = {"answer part", "members count", "empty place refused", "own listing", "erase the bytes", "seed labels", "jid formed", "no file for an empty place"}
STEPS = ("join", "deal", "ask", "publish", "says", "answers", "file", "echo", "coin", "entries", "sign")
BATCH = STEPS[:5] + ("decide", "seed")
DUE = {k: 10 * (i + 1) for i, k in enumerate(STEPS)} | {"decide": 60, "seed": 70, "root": 110}


class Links(World):
    def on(n, rule): return True if rule in BASE else super().on(rule)


class Reads:
    """What dealers, members and judges read of the two rounds. waits is set under the plan that trusts no deadline."""
    waits = False

    def keeps(s, rule): return s.net.on(rule) or s.corrupt  # A cheater departs from the steps only by the moves of a play.

    def signed(s, kind, name, by, head):
        if kind in ("ask", "publish"):
            name = name if s.net.on("run in " + kind) else 0
            kind = kind if s.net.on("two step bytes") else "either"
        return super().signed(kind, name, by, head)

    def valid(s, p, name, keys):
        if p["kind"] in ("ask", "publish") and not s.keeps("signature on " + p["kind"]):
            return p["by"] in keys
        return super().valid(p, name, keys)

    def cut(s, view, kind, rule=None): return [p for p in view if p["kind"] == kind and (s.waits or p["at"] <= DUE[kind] or rule and not s.keeps(rule))]
    def read(s, view, x, kind, rule=None, keys="pk"): return s.first(s.cut(view, kind, rule), kind, x["sid"], x[keys])

    def askers(s, view, x, rule, range_=None):
        """For each dealer, the parties that ask it. Without the rules on malformed and absent asks the step refuses such a view."""
        got = s.read(view, x, "ask", rule, "pk" if s.keeps("askers are members") else "all")
        sets = {j: p["head"] for j, p in got.items() if isinstance(p["head"], list) and (max(p["head"], default=0) <= s.N or range_ and not s.keeps(range_))}
        s.must(len(sets) == len(got) or s.keeps("malformed ask"), "malformed ask")
        s.must(x["members"] <= set(got) or s.keeps("absent ask"), "absent ask")
        return {i: [j for j, S in sets.items() if i in S] for i in x["members"]}

    def owed(s, head, who): return {j: d if j in who else s.net.dig(None) for j, d in head["parts"].items()}


class Peer(Reads, Member):
    def begin(s, name, view, now, before):
        """The test on time refuses and changes nothing."""
        s.must(s.mem.get("next") == name, "order")
        x = s.mem["x"]
        s.need(**{"wait_before_" + name: set(s.read(view, x, before)) == x["members"] if s.waits else now >= DUE[before]})
        s.mem["next"] = None
        return x

    def deal(s, view):
        out = super().deal(view=view)
        s.mem.update(dict(next="ask", held={}) if out else {})
        return out

    @step("to")
    def send(s, to): return s.mem["parts"].get(to)

    @step("view", "by", "part", "digest?")
    def take(s, view, by, part, digest=None):
        s.must(not s.long(part), "too long for a link")
        at = s.net.dig(part) if s.keeps("digest formed") else digest
        if not s.keeps("filed under the digest") and (p := s.read(view, s.mem["x"], "deal").get(by)) and p["head"]["parts"].get(s.me) == at:
            at = by
        s.mem["held"][at] = part

    def long(s, part): return bool(part) and not part.keys() <= {"ct", "I"}
    def point(s, x, p, j, part, key): return None if s.long(part) else super().point(x, p, j, part, key)

    def part(s, p):
        named, held = p["head"]["parts"], s.mem["held"]
        return [held[d] for d in ([named[s.me]] if s.keeps("own place") else named.values()) if d in held][:1] or [held[k] for k in [p["by"]] if k in held]

    @step("view", "now")
    def ask(s, view, now):
        x = s.begin("ask", view, now, "deal")
        s.mem.update(heads=(heads := s.read(view, x, "deal", "late head")), next="publish")
        return s.post("ask", x["sid"], [i for i, p in heads.items() if i != s.me and s.formed(x, p) and not s.part(p) and s.keeps("all that it lacks")])

    @step("view", "now")
    def publish(s, view, now):
        x = s.begin("publish", view, now, "ask")
        s.mem["asked"] = s.askers(view, x, "late ask at a dealer", "bits up to N")
        who = s.mem["asked"][s.me]
        who = who if len(who) <= s.f or s.keeps("no cap") else []
        s.mem["next"] = "says"
        if who or s.keeps("empty post"):
            out = s.post("publish", x["sid"], s.owed(s.mem["mine"]["head"], who), {j: s.mem["parts"][j] for j in who})
            return out if s.keeps("no coins") else dict(out, coins=[s.mem["shown"].get(j) for j in who])

    def served(s, p, q, who):
        """The test of a publication q on the kept head p."""
        if not set(who) <= set(p["head"]["parts"]):  # A malformed head names no digest for an asker, so the head that is owed cannot be formed.
            s.must(not s.keeps("no digest ends the step"), "no digest")
            return False
        if q is None:
            return not s.keeps("absent publication")
        if not isinstance(q["head"], dict) or q["head"].keys() != p["head"]["parts"].keys():
            return False
        rule = lambda j: "digests of askers" if j in who else "empty elsewhere"
        return all(q["head"][j] == d or not s.keeps(rule(j)) for j, d in s.owed(p["head"], who).items())

    def published(s, p, q):
        """The part for this member in the publication q. It counts under the digest in the kept header. None is the empty part."""
        if not q or not isinstance(q["head"], dict) or s.me not in q["parts"] or not s.keeps("takes the part"):
            return []
        got, named = q["parts"].get(s.me), p["head"]["parts"][s.me] if s.keeps("digest of the header") else q["head"][s.me]
        if s.long(got) and not s.keeps("any length"):
            return []
        return [got] if s.net.dig(got) == named or got and not s.keeps("own bytes") else []

    @step("view", "now")
    def says(s, view, now):
        x, out = s.begin("says", view, now, "publish"), {}
        if not s.keeps("heads kept"):
            s.mem["heads"] = s.first(view, "deal", x["sid"], x["pk"])
        asked = s.mem["asked"]
        if not s.keeps("asks kept"):
            if s.waits and s.keeps("second reading waits") and set(s.read(view, x, "ask")) != x["members"]:
                s.mem["next"] = "says"
                raise Refused("second reading waits")
            asked = s.askers([dict(p, at=0) for p in view], x, None, "bits up to N")
        posts, pts = s.read(view, x, "publish", "late publication"), {}
        for i, p in s.mem["heads"].items():
            q = posts.get(i)
            if i == s.me:
                out[i] = "good", s.pi(x, p)
            elif not s.formed(x, p) and (not asked[i] or s.keeps("bits of formed heads")):
                continue
            elif not asked[i] or s.served(p, q, asked[i]):
                part = s.part(p) or s.published(p, q)
                if not part and s.waits and s.keeps("wait for the part"):
                    s.mem["next"] = "says"
                    raise Refused("wait for the part")
                if part:
                    v = s.point(x, p, s.me, part[0], part[0] and s.key_for(i, part[0]) or None)
                    out[i] = "good" if v is not None else "complaint", s.pi(x, p)
                    pts.update({i: v} if v is not None else {})
        s.mem["pts"].update(pts)
        s.mem.update(good={i: pi for i, (w, pi) in out.items() if w == "good"}, next=s.then)
        return s.post("says", x["sid"], out)

    then = "answers"
    def counted(s, view, x): return super().counted([p for p in view if p["kind"] != "deal"] + list(s.mem["heads"].values()), x)


def twice(s, view, x, kinds):
    """Senders with two contents of one kind in the record."""
    seen, out = {}, set()
    for p in (p for k in kinds for p in s.cut(view, k) if s.valid(p, x["sid"], x["pk"])):
        out |= {p["by"]} if seen.setdefault((p["kind"], p["by"]), plain(p["head"])) != plain(p["head"]) else set()
    return out


class Judge(Reads, Reader):
    @step("view", "listed?")
    def session(s, view, listed=None):
        """A judge of the session. It gives the parties that the two rounds name."""
        x = s.run(s.joins(s.cut(view, "join")) if s.keeps("keys from joins") or not listed else listed)
        asked, posts, named = s.askers(view, x, None, "bits at judges"), s.read(view, x, "publish"), twice(s, view, x, ("ask", "publish"))
        for i, p in s.read(view, x, "deal").items():
            whole = i in posts and posts[i]["head"] == s.owed(p["head"], asked[i])
            named |= {i} if not whole and not s.keeps("no name for silence") else set()
            named |= set(asked[i]) if whole and not s.keeps("no name for asking") else set()
        return named


class InBatch:
    """A batch of the keys: members A, phase keys that last over all batches, and coins from a seed that a void shows."""

    def plan(s, dsc, b, X):
        s.describe(dsc)
        s.A, s.name_, s.waits = sorted(set(dsc["keys"]) - set(X)), H("batch", dsc, b, X), not dsc["timely"]
        return s

    def jid(s, J): return H("run", s.name_, J)

    def listed_in(s, view):
        J = {j: dict(p["head"], pk=s.vk[j]) for j, p in s.first(s.cut(view, "join"), "join", s.name_, s.vk).items() if j in s.A}
        s.must(sorted(J) == s.A)
        return J

    def run(s, J): return dict(super().run(J), all=s.vk)


class Batch(InBatch, Peer):
    then = "decide"

    def enter(s, b, X, seed=None):
        s.plan(s.dsc, b, X)
        s.mem = dict(seed=seed or s.net.F(s.disk["bundle"]["sec"], "batch", s.name_), sk=s.disk["bundle"]["sk"], next="join")
        s.mem["dk"] = s.draw("kem")
        return s

    @once()
    def join(s): return s.post("join", s.name_, dict(ek=s.net.keys("kem", s.mem["dk"])))

    def values(s, sid): return s.net.stream(s.draw("values", sid, size=64), U + 1, "values")

    @step("view")
    def decide(s, view):
        x = s.mem["x"]
        s.must(s.mem["next"] == "decide", "order")
        says = s.read(view, x, "says")
        s.must(not s.waits or sorted(says) == s.A, "waits for all statements")
        go = all(i in s.mem["heads"] and all(j in says and says[j]["head"].get(i) == ("good", s.pi(x, s.mem["heads"][i])) for j in s.A) for i in s.A)
        s.mem["next"] = "seed"
        return s.post("decide", s.name_, go)

    @step("view")
    def seed(s, view):
        s.must(sum(p["head"] is False for p in s.first(view, "decide", s.name_, s.vk).values()) >= s.T)
        return s.post("seed", s.name_, s.mem["seed"])


class Replay(InBatch, Reads, Reader):
    @step("view")
    def names(s, view):
        """The replay of a void batch, up to the statements."""
        J, timely = s.listed_in(view), not s.waits
        x, seeds = s.run(J), s.first(s.cut(view, "seed"), "seed", s.name_, s.vk)
        shadow = {j: Batch(s.net, s.dsc, j, dict(bundle=dict(sk=b"none")), False).enter(s.b, s.X, p["head"]) for j, p in seeds.items() if j in s.A}
        named = twice(s, view, x, ("deal", "ask", "publish", "says")) | {j for j in s.A if (shadow[j].join()["head"]["ek"] != J[j]["ek"] if j in shadow else timely)}
        if named or len(shadow) < len(s.A):
            return named
        heads, posts = s.read(view, x, "deal"), s.read(view, x, "publish")
        made = {j: p.deal(view=view) for j, p in shadow.items()}
        differ = lambda got, want: {j for j in s.A if (plain(s.net.val(got[j]["head"])) != plain(s.net.val(want(j))) if j in got else timely)}

        def statements():
            out, says = set(), s.read(view, x, "says")
            for j in s.A:
                for i in s.A:
                    said = says[j]["head"].get(i, (None, None)) if j in says else (None, None)
                    said = said[0] if said[1] == s.pi(x, heads[i]) else None
                    part = made[i]["parts"][j] if s.keeps("parts from seeds") else posts[i]["parts"].get(j) if i in posts else None
                    want = "good" if i == j or part and s.point(x, heads[i], j, part, shadow[j].key_for(i, part)) is not None else "complaint" if part else None
                    out |= {j} if said != want and (said or timely) else set()
            return out
        stages = [lambda: differ(heads, lambda j: made[j]["head"])]
        stages += [] if s.keeps("asks not replayed") else [lambda: differ(s.read(view, x, "ask"), lambda j: [])]
        if (timely or not s.keeps("timely logs only")) and s.keeps("stage of publications"):
            stages += [lambda: differ(posts, lambda j: s.owed(made[j]["head"], s.askers(view, x, "late ask at a replay", "bits at judges")[j]))]
        stages = stages[:1] if sorted(heads) != s.A else stages + [statements]
        named = next((out for f in stages if (out := f())), set())
        s.must(timely or set(s.A) - set(heads) <= named, "waits for a head")
        return named


def put(log, posts, at, timely, net):
    """The log takes heads of dealings with no parts and, if it is timely, publications only whole."""
    for p in posts:
        whole = p["kind"] != "publish" or not isinstance(p["head"], dict) or all(net.dig(p["parts"].get(j)) == d for j, d in p["head"].items())
        if whole or not timely:
            log.append({"at": at, **p, **(dict(parts={}) if p["kind"] == "deal" else {})})
    log.sort(key=lambda p: p["at"])


def flow_(net, ps, steps=STEPS, edit=None, view=None, link=None, early=(), later=(), timely=True):
    """Each step in turn. Honest posts stand 5 places before their deadline. early and later hold pairs of step and party that act 3 places before or 2 after the deadline of the step before.
    link gives the messages that reach j for the part of i, edit changes or adds posts, and view changes what a log that is not timely shows."""
    log = []
    for k, name in enumerate(steps):
        new, due = [], DUE[steps[k - 1]] if k else 0
        for j, p in ps.items():
            see = lambda now: (view or (lambda a, b, c: c))(name, j, [q for q in log if q["at"] <= now])
            if name in ("ask", "publish", "says"):
                out = getattr(p, name)(view=see(due - 3), now=due - 3) if (name, j) in early else None
                now = due + 2 * ((name, j) in later)
                out = out or getattr(p, name)(view=see(now), now=now)
            else:
                out = p.join() if name == "join" else getattr(p, name)(view=[q for q in see(due) if q["at"] <= DUE[q["kind"]]])
            out = edit(name, j, out, new) if edit else out
            new += [x for x in (out if isinstance(out, list) else [out]) if x]
        put(log, net.show(new), DUE[name] - 5, timely, net)
        for i in ps if name == "deal" else ():
            for j in ps:
                part = ps[i].send(to=j) if i != j and "parts" in ps[i].mem else None
                for m in (link(i, j, part, log) if link else [{}]) if part and "held" in ps[j].mem else ():
                    ps[j].take(**{**dict(view=log, by=i, part=part, digest=net.dig(part)), **m})
    return log
