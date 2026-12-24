"""The coordinator for robust_keygen_inputs.py: a run with honest defaults, the rules of an honest coordinator, and the last tests of plays."""
from _robust_keygen_party import *


class Stop(Exception):
    """A play cannot go on."""


def must(x):
    if not x: raise Stop
    return x


class Committee:
    def __init__(c, net, T=3, f=1, N=4, bad=(4,), U=None, old=None, approve=True, label=1):
        c.net, c.T, c.f, c.bad = net, T, f, bad
        c.hosts = {i: Host(net, i, i in bad) for i in range(1, N + 1)}
        keys = {i: net.pair("sig") for i in c.hosts}
        c.record = dict(label=label, old=old, T=T, f=f, vks=[keys[i][1] for i in c.hosts])
        c.purpose = purpose_of(c.record)
        for i, h in c.hosts.items(): h.seeds[c.purpose] = dict(sk=keys[i][0], link=h.fresh(), i=i, rec=None, dead=False)
        c.sk = {i: keys[i][0] for i in bad}
        c.task = dict(kind="generate", record=c.record, U=U or sorted([1] + list(bad[-f:]) if 1 not in bad else range(1, f + 2)))
        for h in c.hosts.values() if approve else (): h.tasks.append(c.task)

    def ask(c, name, who, **m): return {i: x for i in who for x in [getattr(c.hosts[i], name)(purpose=c.purpose, **m)] if x}
    def held(c): return {i: d["rec"] for i, h in c.hosts.items() for d in h.seeds.values() if d["rec"] and i not in c.bad}
    def holders(c, name): return [i for i, x in c.held().items() if x["name"] == name and x["entries"][i - 1] == entry_of(x)]
    def trusted(c, reports, **m): return reports and User(c.net, c.record).trust(reports=list(reports.values()), **m)


class Run:
    """One run. A cheater's process follows the program on what it is sent, and plays change its inputs and messages."""

    def __init__(r, c, M=None, D=None, inputs=None, greeted=None, via="coordinator"):
        r.c, r.net, r.M = c, c.net, M or sorted(sorted(c.hosts, key=lambda i: i not in c.task["U"])[:c.T + c.f])
        r.last, r.kept, r.via, r.quiet = {}, {}, via, ()      # quiet: cheaters that have fallen silent
        hellos = [must(greeted.get(i) if greeted else c.hosts[i].hello(via=via, task=c.task)) for i in r.M]
        r.p = {i: c.hosts[i].procs[-1] for i in r.M}
        for i in r.M: must(r.ask(i, "start", M=r.M, hellos=hellos))
        r.sid, r.D = H("sid", c.task, [(h["i"], h["nonce"]) for h in hellos]), D or r.M
        for j in c.bad if inputs else ():
            if (r.sid, j) in r.net.dealt: r.net.dealt[r.sid, j] = inputs(r, j, r.net.dealt[r.sid, j])
        said = {i: must(r.ask(i, "test", D=r.D)) for i in r.D}
        for i in r.D: r.ask(i, "echoed", sigs=[(l, m["sig"]) for l, m in said.items()])
        r.truth = r.net.truth[r.sid, tuple(r.D)]

    def ask(r, i, name, **m):
        out = getattr(r.p[i], name)(via=r.via, **m)
        if out is not None: r.last[i] = out
        return out

    def step(r, to, until):
        said, moved = {i: m for i, m in r.last.items() if "name" in m and i in to}, False
        for name in {m["name"] for m in said.values()} - {until}:
            mates = {i: m for i, m in said.items() if m["name"] == name}
            sigs, first = [(i, m["sig"]) for i, m in mates.items()], next(iter(mates.values()))["body"]
            fit = isinstance(first, dict) and decode([(i, m["body"]) for i, m in mates.items()], r.c.f, 2 * r.c.f + 1)
            good = [i for i, m in mates.items() if fit and (i in fit[0] or same(at(*fit, i), m["body"]))]
            if fit: r.kept[name] = at(*fit, 0)
            for l in mates:
                if not isinstance(first, dict): moved |= r.ask(l, "passed", sigs=sigs) is not None
                elif fit:
                    base = [i for i in good if i != l][:r.c.f]
                    moved |= r.ask(l, "take", senders=base, vectors=[mates[i]["body"] for i in base], sigs=sigs) is not None
        return moved

    def run(r, to=None, until=None):
        while r.step(to or r.D, until): pass
        return r

    def peek(r, name, l):
        """What one honest vector shows beside the vectors of f cheaters."""
        xs = [l] + list(r.c.bad)[:r.c.f]
        if any(r.last.get(i, {}).get("name") != name for i in xs): raise Stop
        return at(xs, [r.last[i]["body"] for i in xs], 0)

    def gather(r, step, field, change=None, silent=()):
        got = {j: m for j in r.c.task["U"] if j in r.D and j not in silent for m in [getattr(r.p[j], step)(via=r.via)] if m}
        for j in got:
            if change and j in r.c.bad: got[j] = dict(got[j], **{field: change(j, got[j][field])})
        r.kept[field] = {j: m[field] for j, m in got.items()}
        return sum(got[j][field] for j in r.c.task["U"] if j in got)

    def upload(r, change=None, add=0, to=None, until=None, silent=()):
        r.run()
        r.rows = (r.gather("upload", "rows", change, silent) + add) % np.array(PR)[:, None]
        for l in to or r.D: r.ask(l, "rows", rows=must([r.rows] if np.ndim(r.rows) == 3 else None)[0])
        return r.run(to, until)

    def project(r, change=None, add=0, to=None, until=None, cut=3):
        r.pr = r.gather("project", "pr", change) + add
        for l in to or r.D: r.ask(l, "sums", pr=must([r.pr] if np.ndim(r.pr) == 2 else None)[0][:cut])
        return r.run(to, until)

    def entries(r, who=None):
        got = {i: m for i in who or r.D for m in [r.p[i].entry(via=r.via)] if m}
        return [got[i]["entry"] if i in got else ZERO for i in r.c.hosts], [got[i]["sig"] if i in got else ZERO for i in r.c.hosts]

    def settle(r, who=None, to=None, passing=None, lists=None):
        """Entries of who, the list to the members of to, and the tags on the name to those of passing."""
        entries, sigs = lists or r.entries(who)
        said = {l: m for l in to or r.D for m in [r.ask(l, "take_list", entries=entries, sigs=sigs)] if m}
        r.tags = [(l, m["sig"]) for l, m in said.items() if "sig" in m]
        return r.passing(passing or said)

    def passing(r, who):
        for l in who:
            if r.last[l].get("name") == "name": r.ask(l, "passed", sigs=r.tags)
        return r
    def accepts(r): return [(i, m["accept"]) for i, m in r.last.items() if "accept" in m and i not in r.quiet]
    def fields(r):
        """The fields after the agreement on the table, from what the coordinator has relayed."""
        seed = H("seed", r.kept["masked"]["m"][-3:])
        return dict(task=r.c.task, sid=r.sid, V=H("view", r.sid, r.D), table=H("table", seed, (table(halves(seed), r.o()) + r.rows) % np.array(PR)[:, None]), D=r.D)
    def forge(r, word, who): return [(i, r.net.sign(r.c.sk[i], *outcome(r.net, word, r.fields()))) for i in who]
    def deads(r, who, via="coordinator"): return [(i, m["dead"]) for i in who if i not in r.quiet for m in [r.p[i].dead(via=via)] if m]
    def opens(r, who, sigs, **m): return {i: x["points"] for i in who if i not in r.quiet for x in [r.p[i].opened(via="coordinator", sigs=sigs, **m)] if x}
    def reports(r, sigs, who, **m):
        who = [i for i in who if i not in r.quiet]
        r.c.ask("mark", who, sigs=sigs, **m)
        return r.c.ask("report", who)
    def lie(r, reports, who=None):
        """Reports of cheaters on the fields of the first report."""
        body = {k: must(reports)[min(reports)][k] for k in ("task", "pk", "table", "name")}
        return {**reports, **{i: dict(body, i=i, sig=r.net.sign(r.c.sk[i], "report", body)) for i in who or r.c.bad}}
    def tests(r, **m): return r.upload(**m.get("up", {})).project(**m.get("pr", {}))
    def finish(r, who=None):
        r.settle(who, who)
        return r.c.trusted(r.reports(r.accepts(), who or r.D))

    def masks(r, points):
        """The inputs of all uploaders, from honest messages and the points that cheaters of D got in the dealing."""
        got = {**{i: r.net.points(r.sid, r.D, r.c.f, i)[1] for i in r.c.bad if i in r.D}, **must(points)}
        xs = must(len(got) > r.c.f and list(got)[:r.c.f + 1])
        return {j: at(xs, [got[i][j] for i in xs], 0) for j in got[xs[0]]}
    def key(r, inputs): return r.o() + sum(small(centred(inputs[j]["m"][A_], PM)) for j in r.c.task["U"] if j in inputs)
    def o(r): return small(centred(r.kept["masked"]["m"][:NX], PM))
    def own(r): return {j: r.net.dealt[r.sid, j] for j in r.c.bad if (r.sid, j) in r.net.dealt}

    # Last tests of plays
    def shows(r, x, part="ok"): return (np.array(x) == r.truth[AT[part]][:len(x)]).all()
    def false(r):
        """True if honest members hold a false table, false points or a false t."""
        p = next(r.p[i] for i in r.c.held())
        e, held = errors(p.tseed, p.tab, r.truth), r.c.held()
        want = {F: big(r.truth[128:200 if F == "q" else 192]) % MOD[F] for F in "qab"}
        return bool((e[:, 0] != e[:, 1]).any() or (e[:, 0].astype(float)**2).sum(1).max() > 8 * K1 / KR or not same(at(list(held)[:r.c.f + 1], [x["pts"] for x in held.values()][:r.c.f + 1], 0), want)
                    or (matrix(p.rho) @ r.truth[AT["s"]] % q != small(p.t)).any())


class Lead(Role):
    """An honest coordinator. It holds no secret and reads messages only."""

    def drive(s, c, mute=(), inputs=None, up={}, pr={}, spoil=None, fuss=None, aside={}):
        """Gives the key that a user trusts, or the set of named parties, or None if neither count forms.
        The arguments are moves of cheaters. mute sends no hello. With fuss they complain once the first member has its tags on this name, and then fall silent. aside acts past the coordinator, before the step that it names."""
        U = c.task["U"]
        greeted = {i: m for i, h in c.hosts.items() if i not in mute for m in [h.hello(via="coordinator", task=c.task)] if m}
        named = set(c.hosts) - set(greeted) if s.keeps("names silence at the hello") else set()
        M = sorted(sorted(greeted, key=lambda i: i not in U and s.keeps("lists the uploaders first"))[:c.T + c.f])
        if not set(U) <= set(M): return named
        r = s.r = Run(c, M, inputs=inputs, greeted=greeted)
        waits = lambda name: sum(m.get("wait") == name for m in r.last.values()) >= c.T
        act = lambda name: aside[name](r) or True if name in aside else True
        try:
            if r.run() and waits("rows") and act("rows") and r.upload(**up, until="table" if fuss == "table" else None):
                if fuss == "table": s.amid(r)
                elif waits("sums") and act("sums"): r.project(**pr)
        except Stop: pass
        if waits("list") and act("list"): r.settle(passing=M[:1] if fuss == "name" or "name" in aside else None)
        r.quiet = c.bad if fuss or "name" in aside else ()      # the move of the cheaters, which the coordinator does not read
        if hasattr(r, "tags"):
            act("name")
            if fuss == "name" and not s.keeps("no dead after tags on the name"): r.deads(M[1:])
            return c.trusted(r.passing(M).reports(r.accepts(), M)) or None
        pts = r.opens(M, r.deads(M))
        for i in pts:
            if spoil and i in c.bad: pts[i] = spoil(pts[i])      # a move of the cheaters
        return named | set(s.names(U=U, f=c.f, sid=r.sid, points=pts, kept=r.kept)) if len(pts) > 2 * c.f else None

    def amid(s, r):
        """The first member gets the tags on the table, and from then on the cheaters are silent. Under the rule the others get the tags too, and the run goes on until a projection is missing."""
        sigs, rest = [(i, m["sig"]) for i, m in r.last.items()], [i for i in r.M if i not in r.c.bad]
        r.ask(rest[0], "passed", sigs=sigs)
        for i in r.c.bad: r.last.pop(i, None)
        if s.keeps("no dead amid tags on the table"):
            for l in rest[1:]: r.ask(l, "passed", sigs=sigs)
            r.run(rest).gather("project", "pr", silent=r.c.bad)

    @step("U", "f", "sid", "points", "kept")
    def names(s, U, f, sid, points, kept):
        named, x, err = set(), {}, {}
        def test(j, **tests):
            for rule, ok in tests.items():
                if s.keeps(rule.replace("_", " ")) and not ok: named.add(j)
        for j in U:
            fit = decode([(i, p[j]) for i, p in points.items()], f, 2 * f + 1 if s.keeps("names on decoded inputs") else f + 1)
            got = at(*fit, 0)
            x[j] = small(centred(got["m"], PM))
            n = x[j][N_]
            test(j, names_fields=same(fields(x[j]), got), names_digit_masks=all(join(n[CUT[c]:CUT[c + 1]]) % p == 0 for c, (kind, p) in enumerate(CLAIMS) if kind == "rows"),
                 names_long_values=all(abs(x[j][part]).max() <= 7.5 * w for part, w in ((A_, MASK), (M_, W), (N_, MASK))), names_long_m2=abs(x[j][M2_]).max() <= 7.5 * W2,
                 names_long_masks=(x[j][M_].reshape(3, KR).astype(float)**2).sum(1).max() <= 1.45**2 * KR * W**2, names_silence=j in kept.get("rows", U) and j in kept.get("pr", U))
            if j in kept.get("rows", ()):
                e = errors(H("seed", kept["masked"]["m"][-3:]), kept["rows"][j], x[j])
                err[j] = e[:, 0].astype(float)
                test(j, names_rows=(e[:, 0] == e[:, 1]).all(), names_long_errors=(err[j]**2).sum(1).max() <= 1.45**2 * 64 * SIG**2)
                if j in kept.get("pr", ()):
                    coin = H(kept["coin 2"]["m"])
                    at_, sign = shuffle(s.net, sid, coin, j)
                    test(j, names_projections=(kept["pr"][j] == e[:, 0] @ projection(sid, coin)[:, :64].T + (x[j][M_][at_] * sign).reshape(3, KR)).all())
        for j in err:
            rest = sum((e for i, e in err.items() if i != j), np.zeros((3, 64)))
            test(j, names_aligned_errors=(abs((err[j] * rest).sum(1)) <= 4.5 * SIG * (rest**2).sum(1)**0.5 + 1e-9).all())
        return sorted(named)
