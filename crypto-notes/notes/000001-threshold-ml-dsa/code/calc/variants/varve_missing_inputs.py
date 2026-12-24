"""The two rounds of Varve for parts that travel from peer to peer, as messages between parties, with the tests of Table A in proofs/varve.md.

Run: python3 varve_missing_inputs.py
Each row of TABLE is one part of Table 1 there, in its order. Its move runs among four and among seven parties, under all rules and with the rule of the row dropped at honest parties, judges and replays.
Real: the steps, tests and deadlines of dealers, members, judges and replays, the sharing, the degree check and the decoding.
Ideal: the KEM, signatures and hashes. A seed shows if the rank of the adversary's view fixes it.
Small: a pad, a mask and the coin are one value of a small field, the degree check has one row, a table has two, and each opening takes one round.
A batch of Varve keys deals one sharing and runs up to go, or to void and the replay of its statements.
"""
from _varve_missing import *


def check(text, ok): print(("ok   " if ok else "FAILED ") + text, flush=True)
def both(f, *a): return [lambda net, N=N: f(net, N, *a) for N in (4, 7)]
def lose(pairs): return lambda i, j, part, log: [] if pairs(i, j) else [{}]
def at(p, kind, d): return dict(p, at=DUE[kind] + d)
def of(log, kind, by): return next(p for p in log if (p["kind"], p["by"]) == (kind, by))
def honest(ps): return [j for j, p in ps.items() if not p.corrupt]
def silent(ps, name, j): return ps[j].corrupt and STEPS.index(name) >= STEPS.index("echo")


def calm(net, N, how):
    """Honest parties end with a sound table."""
    ps = seat(net, N, "peer", few(N), Peer)
    f, last = ps[1].f, range(N - ps[1].f + 1, N + 1)
    if how == "empty":
        ps[1].cheat = lambda x, key, parts, shown: ps[1].share(x, {j: k for j, k in key.items() if j != N}, parts)
    link = lose({"none": lambda i, j: False, "all": lambda i, j: True}.get(how, lambda i, j: i <= f and j in last))

    def edit(name, j, out, new):
        if ps[j].corrupt and how == "asks" and name == "ask":
            return ps[j].post("ask", ps[j].mem["x"]["sid"], list(ps))
        return None if ps[j].corrupt and (how, name) in (("drops", "publish"), ("empty", "answers")) or how in ("serves", "drops", "empty") and silent(ps, name, j) else out
    return sound(net, ps, fixed(net, ps, flow_(net, ps, edit=edit, link=link)))


def stall(net, N, how):
    """f cheaters on a timely log, and links that lose parts. The cheaters say good on the dealing of cheater 1 and are silent from the echo on. True if no table is made."""
    ps = seat(net, N, "peer", few(N), Peer)
    f, good = ps[1].f, honest(ps)
    last, sid, asks = good[-f:], lambda: ps[1].mem["x"]["sid"], {}
    held = lambda i, j: i == 1 and j in last
    link, early, later = lose(held), (), ()
    place = {"in time": ("deal", -1), "late head": ("deal", 1), "after asks": ("deal", 11), "late publication": ("publish", 1)}.get(how)
    if how == "in time":
        early = [("ask", j) for j in last]
    if how in ("late head", "late publication"):
        later = [("ask" if how == "late head" else "says", j) for j in ps if j not in last]
    if how in ("ask in time", "late ask at dealers", "late ask at members", "step", "false publication", "malformed", "absent", "no digests"):
        link = None
        early = [("publish", good[0])] if how == "ask in time" else ()
        later = [("publish", good[0])] if "dealers" in how else [("says", j) for j in good] if "late" in how else ()
    if how == "long":
        link = None
        ps[1].cheat = lambda x, key, parts, shown: ps[1].share(x, key, {j: dict(p, more=0) if j in last else p for j, p in parts.items()})
    if how == "says early":
        place, early = ("publish", -1), [("says", j) for j in last]
    if how in ("cap", "late ask at dealers"):
        link = lose(lambda i, j: j == N)

    def edit(name, j, out, new):
        c = ps[j]
        if name == "ask":
            asks[j] = out
        if name == "says" and c.corrupt:
            return c.post("says", sid(), {**out["head"], 1: ("good", c.pi(c.mem["x"], ps[1].mem["mine"]))})
        if how in ("ask in time", "late ask at dealers") and name == "deal" and j in few(N):
            return None
        if (how, name, j) == ("no digests", "deal", 1):
            return c.post("deal", sid(), dict(out["head"], parts={}))
        if (how, name, j) == ("no digests", "ask", 1):
            return c.post("ask", sid(), [1])
        if j == 1 and place and name == place[0]:
            return at(out, *place)
        if j in few(N) and name == "ask" and how != "long" and (link is None or how in ("cap", "late ask at dealers")):
            d = 1 if "late" in how else -1
            return None if how == "absent" else at(c.post("ask", sid(), "junk" if how == "malformed" else good), "ask", d)
        if how == "false ask" and name == "ask" and j in last:
            return [at(dict(out, head=[], sig=bytes(32)), "ask", -9), out]
        if name == "publish" and j in good and how in ("step", "false publication"):
            return [at(dict(asks[j], kind="publish") if how == "step" else dict(out, head={k: net.dig(None) for k in ps}, parts={}, sig=bytes(32)), "publish", -9), out]
        if name == "publish" and j == 1 and how in ("no publication", "false ask", "junk", "other place", "some", "more"):
            parts = {k: dict(c.mem["parts"][k], ct=net.rng.bytes(32)) if how == "junk" else c.mem["parts"][good[0] if how == "other place" else k] for k in {"some": last[1:], "more": good}.get(how, last)}
            return None if how in ("no publication", "false ask") else c.post("publish", sid(), {k: net.dig(parts.get(k)) for k in ps}, parts)
        return None if silent(ps, name, j) else out
    return not fixed(net, ps, flow_(net, ps, edit=edit, link=link, early=early, later=later))


def shown(net, ps, log, coins=1):
    """True if the view fixes P(0) of the counted dealers with no vote. Voters must then accept a table on these dealers, and honest parties hold this many coins."""
    m = next((ps[j].mem for j in honest(ps) if "D" in ps[j].mem), None)
    if not (m and len(net.C) <= ps[1].f and net.opens(net.secret_of(dict(D=m["D"], T=ps[1].T, sid=m["x"]["sid"]), 0))):
        return False
    assert fixed(net, ps, log)["head"]["D"] == m["D"] and len({ps[j].mem["coin"] for j in honest(ps)}) == coins
    return True


def leak(net, N, how):
    """f cheaters, the links and a log that is not timely make honest dealers show one more point. True if a seed shows with no vote."""
    ps = seat(net, N, "peer", few(N), Peer)
    junk = lambda part: dict(part, ct=net.rng.bytes(32))

    def link(i, j, part, log):
        if j != N:
            return [{}]
        return [dict(part=junk(part))] if how == "junk" else [dict(part=(o := ps[i].send(to=N - 1 - (i == N - 1))), digest=net.dig(o))] if how == "other place" else []

    def frame(p):
        """The log swaps the published part for the last party, or brings it an empty frame."""
        if p["kind"] != "publish":
            return p
        return dict(p, parts={N: junk(p["parts"][N])}) if how == "swap" and N in p["parts"] else dict(p, parts={N: None, **p["parts"]}) if how in ("hidden", "late") else p
    edit = lambda name, j, out, new: at(out, "ask", 1) if (name, j, how) == ("ask", N, "late") else out
    view = lambda name, j, log: [frame(p) for p in log if (p["kind"], p["by"], how) != ("ask", N, "hidden")]
    return shown(net, ps, flow_(net, ps, edit=edit, link=link, view=view, timely=False))


def coins(net, N, how):
    """A dealer fits the part of one member to the weights of its own header. True if two coins open, and a seed shows with no vote."""
    ps = seat(net, N, "peer", few(N), Peer)
    c, good, v, keep = ps[1], honest(ps), N, {}
    g = lambda k: through({v: 1, **{h: 0 for h in good[:c.f]}}, k)

    def fitted():
        d, part = np.zeros(U + 1, object), c.mem["parts"][v]
        d[U - 1], d[U] = 1, -net.weights(c.mem["x"]["sid"], 1, c.mem["mine"]["head"]["parts"])[U - 1]
        return dict(part, I=part["I"] + d)

    def link(i, j, part, log):
        if (i, j) != (1, v):
            return [{}]
        head = c.mem["mine"]["head"]
        twin = c.post("deal", c.mem["x"]["sid"], dict(head, parts={**head["parts"], v: net.dig(fitted())}))
        return [dict(view=[at(twin, "deal", -9)], part=fitted())] if how == "two heads" else []

    def edit(name, j, out, new):
        if (name, j, how) == ("publish", 1, "published"):
            return c.post("publish", c.mem["x"]["sid"], {k: net.dig(fitted() if k == v else None) for k in ps}, {v: fitted()})
        if name == "coin" and j in few(N) and out:
            keep[j] = at(ps[j].post("coin", ps[j].mem["ctx"], {0: out["head"][0] + g(j)}), "coin", -9)
        return out

    def view(name, j, log):
        log = [p for p in log if (p["kind"], p["by"]) != ("ask", v)]
        return list(keep.values()) + log if (name, j) == ("entries", good[0]) else log
    return shown(net, ps, flow_(net, ps, edit=edit, link=link, view=view, timely=False), 2)


def judged(net, N, how):
    """The links lose one part between honest parties, and the log may hold a publication back. True if a judge names an honest party."""
    ps = seat(net, N, "peer", (), Peer)
    log = flow_(net, ps, STEPS[:5], link=lose(lambda i, j: (i, j) == (1, 2)), timely=False)
    return bool(Judge(net, 0).describe(ps[1].dsc).session(view=[p for p in log if (p["kind"], p["by"], how) != ("publish", 1, "held")]))


def listed(net, N):
    """An accuser hands in a list with its own session key at an honest place, and two asks under it."""
    ps = seat(net, N, "peer", (1,), Peer)
    log, c = flow_(net, ps, STEPS[:5]), ps[1]
    J = {**c.mem["x"]["J"], N: c.mem["x"]["J"][1]}
    asks = [dict(kind="ask", by=N, head=S, parts={}, at=0, sig=net.sign(c.mem["sk"], *c.signed("ask", c.jid(J), N, S))) for S in ([], [1])]
    return N in (Judge(net, 0).describe(c.dsc).session(view=log + asks, listed=J) or ())


def doubled(net, N):
    """A cheater signs two asks under its own session key. True if a judge names it alone."""
    ps = seat(net, N, "peer", (1,), Peer)
    log = flow_(net, ps, STEPS[:5], edit=lambda name, j, out, new: [out, ps[1].post("ask", ps[1].mem["x"]["sid"], [N])] if (name, j) == ("ask", 1) else out)
    return Judge(net, 0).describe(ps[1].dsc).session(view=log) == {1}


def phase(net, N, bad, timely=True):
    disks = {j: dict(bundle=bundle(net)) for j in range(1, N + 1)}
    dsc = dict(form="peer", timely=timely, keys={j: net.public(d["bundle"]) for j, d in disks.items()})
    return {j: Batch(net, dsc, j, d, j in bad) for j, d in disks.items()}


def replay(net, ps, b, X, record):
    r = Replay(net, 0).plan(ps[1].dsc, b, X)
    r.b, r.X = b, X
    return r.names(view=record)


def batch(net, ps, b=1, X=(), record=None, **k):
    """One batch. All honest members must sign go, or all void. It gives the log, which of the two, and the parties that a replay names."""
    on = {j: p.enter(b, X) for j, p in ps.items()}
    log = flow_(net, {j: p for j, p in on.items() if j not in X}, BATCH, timely=ps[1].dsc["timely"], **k)
    go = [p["head"] for p in log if p["kind"] == "decide" and not ps[p["by"]].corrupt]
    assert len(go) == len(set(honest(ps)) - set(X)) and len(set(go)) == 1
    return log, go[0], set() if go[0] else replay(net, ps, b, X, record(log) if record else log)


def complains(ps):
    """Cheater 1 voids the batch by a false complaint on the last party."""
    def edit(name, j, out, new):
        return ps[1].post("says", ps[1].mem["x"]["sid"], {**out["head"], len(ps): ("complaint", out["head"][len(ps)][1])}) if (name, j) == ("says", 1) and len(ps) in out["head"] else out
    return edit


def framed(net, N, how):
    """True if the replay of a batch names an honest party."""
    ps = phase(net, N, few(N), how != "two asks")
    void, k, b, X = complains(ps), {}, 1, ()
    sid = lambda: ps[few(N)[-1]].mem["x"]["sid"]
    if how in ("ask of batch 1", "publication of batch 1", "left out"):
        log, _, X = batch(net, ps, edit=void)
        b, X, (kind, by) = 2, tuple(X), ("ask", N) if how == "ask of batch 1" else ("publish", N - 1)
        again, k["link"] = at(of(log, kind, by), kind, -9), lose(lambda i, j: (i, j) == (N - 1, N))
        void = lambda name, j, out, new: [again, out] if (name, j) == (kind, by) else out
    if how == "left out":
        void = lambda name, j, out, new: [out, ps[1].post("ask", sid(), list(ps))] if (name, j) == ("ask", N) else None if (name, j) == ("says", 2) else out
    if how in ("parts", "lost"):
        k["link"] = lose((lambda i, j: j != N) if how == "parts" else lambda i, j: (i, j) == (N - 1, N))
    if how == "high bit":
        void = lambda name, j, out, new, first=void: ps[1].post("ask", sid(), [N, N + 1]) if (name, j) == ("ask", 1) else first(name, j, out, new)
    if how == "withheld":
        k["link"], void = lose(lambda i, j: (i, j) == (1, N)), lambda name, j, out, new: None if (name, j) == ("publish", 1) else out
    if how in ("late ask", "seen late", "ask in time", "two asks"):
        first = void
        ask = lambda j, out: at(ps[1].post("ask", sid(), [N]), "ask", -1 if how in ("ask in time", "two asks") else 1)
        void = lambda name, j, out, new: ([out] * (how == "two asks") + [ask(j, out)]) if (name, j) == ("ask", 1) else first(name, j, out, new)
        k.update(dict(later=[("publish", N)]) if how == "seen late" else dict(early=[("publish", N)]) if how == "ask in time" else {})
    if how == "two asks":
        hide = lambda log: [p for p in log if (p["kind"], p["by"], p["head"]) != ("ask", 1, [])]
        k.update(view=lambda name, j, log: log if j == N else hide(log), record=hide)
    named = batch(net, ps, b, X, edit=void, **k)[2]
    return bool(named and named & set(honest(ps)))


def wasted(net, N, how):
    """No cheater, a plan that trusts no deadline, and one lost part. True if the log alone voids the batch."""
    ps, seen = phase(net, N, (), False), []
    slow, first = {"ask": (("ask", N), ("publish", 1)), "head": (("deal", 1), ("ask", N)), "publication": (("publish", 1), ("says", 2)), "asks again": (None, ("says", 2))}.get(how, (None, ("says", N)))

    def view(name, j, log):
        if how in ("part", "asks again") and (name, j) == first and not seen:
            seen.append(1)
            return [dict(p, parts={}) for p in log] if how == "part" else [p for p in log if (p["kind"], p["by"]) != ("ask", N)]
        return log
    lost = lambda i, j: (i, j) == (1, N) or (how, i, j) == ("asks again", 1, N - 1)
    return not batch(net, ps, link=lose(lost), edit=lambda name, j, out, new: at(out, name, -1) if (name, j) == slow else out, early=[first], view=view)[1]


def keys(net, N, how, timely):
    """How a batch ends under all rules: go with all parts lost, or a void that names the cheater alone, or nobody where no deadline is trusted."""
    ps = phase(net, N, few(N), timely)
    if how == "go":
        return batch(net, ps, link=lose(lambda i, j: True))[1]
    if how == "no head":
        log, go, named = batch(net, ps, edit=complains(ps), record=lambda log: [p for p in log if (p["kind"], p["by"]) != ("deal", N)])
        return not go and named is None and net.refused[-1] == (0, "names", "waits for a head") and replay(net, ps, 1, (), log) == {1}
    hold = lambda name, j, out, new: ps[1].post("publish", ps[1].mem["x"]["sid"], {k: net.dig(None) for k in ps}) if (name, j) == ("publish", 1) else out
    _, go, named = batch(net, ps, link=lose(lambda i, j: i == 1), edit=hold if how == "holds" else complains(ps))
    return not go and named == ({1} if timely or how != "holds" else set())


SEED, COINS, NONE, JUDGE, REPLAY, VOID = "a seed showed with no vote", "two coins opened, and a seed showed with no vote", "no table", "a judge named an honest party", "a replay named an honest party", "a void with no cheater"
TABLE = [(rule, "%s: %s" % (text, end), plays) for end, rows in (
    (SEED, [
        ("no coins", "no coins in a publication", both(leak, "lost")),
        ("digest formed", "the digest of a part from a link is formed", both(leak, "junk")),
        ("own place", "a part is read at the own place", both(leak, "other place")),
        ("own bytes", "the bytes of a published part have its digest", both(leak, "swap")),
        ("digest of the header", "the digest of the header for a published part, with an ask hidden or late", both(leak, "hidden") + both(leak, "late")),
    ]),
    (COINS, [
        ("filed under the digest", "a part is filed under its digest", both(coins, "two heads")),
        ("digest of the header", "the digest of the header for a published part", both(coins, "published")),
    ]),
    (NONE, [
        ("wait before ask", "an ask waits", both(stall, "in time")),
        ("wait before publish", "a publication waits", both(stall, "ask in time")),
        ("wait before says", "a statement waits", both(stall, "says early")),
        ("late head", "no late head", both(stall, "late head")),
        ("late ask at a dealer", "no late ask", both(stall, "late ask at dealers")),
        ("late publication", "no late publication", both(stall, "late publication")),
        ("heads kept", "heads are kept (read again past their deadline)", both(stall, "after asks")),
        ("asks kept", "asks are kept (read again past their deadline)", both(stall, "late ask at members")),
        ("bits of formed heads", "bits of well-formed heads only", both(stall, "no digests")),
        ("all that it lacks", "all that is lacking is asked", both(stall, "serves")),
        ("signature on ask", "an ask is signed", both(stall, "false ask")),
        ("signature on publish", "a publication is signed", both(stall, "false publication")),
        ("two step bytes", "two step bytes", both(stall, "step")),
        ("malformed ask", "a malformed ask asks nothing", both(stall, "malformed")),
        ("absent ask", "an absent ask asks nothing", both(stall, "absent")),
        ("no cap", "no cap on askers", both(stall, "cap")),
        ("absent publication", "an absent publication drops its dealer", both(stall, "no publication")),
        ("digests of askers", "the digests at the places of askers", both(stall, "junk") + both(stall, "other place") + both(stall, "some")),
        ("takes the part", "the published part is taken", both(stall, "serves")),
        ("any length", "the published part is read whatever its length", both(stall, "long")),
    ]),
    (JUDGE, [
        ("no name for silence", "silence names nobody", both(judged, "held")),
        ("no name for asking", "an ask that was served names nobody", both(judged, "shown")),
        ("keys from joins", "keys come from signed joins", both(listed)),
    ]),
    (REPLAY, [
        ("run in ask", "the batch in the signed string of an ask", both(framed, "ask of batch 1")),
        ("run in publish", "the batch in the signed string of a publication", both(framed, "publication of batch 1")),
        ("empty post", "the empty publication", both(framed, "complaint")),
        ("wait before publish", "the wait for asks", both(framed, "ask in time")),
        ("late ask at a dealer", "no late ask at a dealer", both(framed, "seen late")),
        ("late ask at a replay", "no late ask at a replay", both(framed, "late ask")),
        ("bits up to N", "no bit above N at dealers and members", both(framed, "high bit")),
        ("bits at judges", "no bit above N at a replay", both(framed, "high bit")),
        ("asks not replayed", "asks are not replayed", both(framed, "lost")),
        ("stage of publications", "the stage of publications", both(framed, "withheld")),
        ("parts from seeds", "parts from seeds", both(framed, "parts")),
        ("timely logs only", "a publication names under the timely plan only", both(framed, "two asks")),
    ]),
    (VOID, [
        ("wait before ask", "the wait for all heads", both(wasted, "head")),
        ("wait before publish", "the wait for all asks", both(wasted, "ask")),
        ("wait before says", "the wait for all publications", both(wasted, "publication")),
        ("wait for the part", "the wait for a part", both(wasted, "part")),
        ("asks kept, second reading waits", "the asks are kept (read again with no wait)", both(wasted, "asks again")),
    ]),
) for rule, text, plays in rows]
IDLE = [
    ("askers are members", "the test that an asker is a member", [lambda net: framed(net, 7, "left out")]),
    ("empty elsewhere", "the empty digest at other places", both(stall, "more")),
    ("bits up to N, bits at judges", "the bound on bits at all readers", both(framed, "high bit")),
    ("bits of formed heads, no digest ends the step", "the rule on bits, at members that drop a dealer whose owed head cannot be formed", both(stall, "no digests")),
    ("asks kept", "kept asks, at a second reading that waits for all asks", both(wasted, "asks again")),
]
HONEST = [p for how in ("none", "all", "asks", "serves", "drops", "empty") for p in both(calm, how)]
ENDS = [
    ("a batch goes on with all parts lost on the links, under both plans", both(keys, "go", True) + both(keys, "go", False)),
    ("a void names the cheater alone: a false complaint under both plans, parts held back on a timely log", both(keys, "complains", True) + both(keys, "complains", False) + both(keys, "holds", True)),
    ("a void names nobody: parts held back with no deadline trusted", both(keys, "holds", False)),
    ("with no deadline trusted a replay waits for a head that the record lacks, and then names the cheater", both(keys, "no head", False)),
    ("a judge of the session names the maker of two asks", both(doubled)),
]

if __name__ == "__main__":
    for text, plays in ENDS:
        good = sum(bool(p(Links(i))) for i, p in enumerate(plays))
        check("under all rules %s: %d of %d" % (text, good, len(plays)), good == len(plays))
    controls(check, TABLE, IDLE, HONEST, Links)
