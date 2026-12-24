"""Plays beside an honest coordinator for gyre_twins_inputs.py, on the rules of Table 2 and some of Table 1. Each gives True on a fault: an honest party is named, batches fail, the task is not done, or newcomers hold two names."""
from _gyre_twins_plays import *

JUNK = bytes([7]) * 32


def lie(part=None, tag=None, token=None, sign=None, say={}, deal_=None):
    """A cheater. part: a false part in the first round. tag: a stage and the member that gets a false tag there. say: other answers, by the kind of message and the stage after it."""
    def run(s, kind, x):
        if kind == "attest":
            return x if sign is None else sign
        if kind == "start" and deal_:
            return resealed(s, x, *deal_)
        if (kind, s.stage) in say or kind in say or "all" in say and kind != "start":
            y = say.get((kind, s.stage), say.get(kind, say.get("all")))
            if y == "lack":
                s.seen -= 1
                return "lack", s.seen
            return y
        if x[0] == "lack":
            return x
        if x[0] == "parts" and x[2] and token:
            return x[0], x[1], dict(list(x[2].items())[:1]) if token == "one" else x[2] | ({min(x[2]): JUNK} if kind == "test" else {})
        if x[0] == "parts" and part and kind == "test":
            return x[0], {b: (y + 1) % p for b, y in x[1].items()}, x[2]
        if x[0] == "tags" and tag and s.stage == tag[0]:
            return x[0], x[1] | {tag[1]: JUNK}
        return x
    return run


def stuck(s, kind, x, at):
    """A cheater that takes the message of this kind and stage, and says from then on that it lacks its tags there. It gives no answer to a delivery that only repeats messages that it has taken."""
    if getattr(s, "held", None) is None and (kind, s.stage) == at:
        s.held = s.seen - 1
    return x if getattr(s, "held", None) is None else ("signature", JUNK) if kind == "attest" and at[1] == "second" else x if kind == "attest" else ("lack", s.held)


def served(net, kind, lies, sealed=False, size=(7, 5, 2), e=2, c=2, signed=True, slow=None, shy=None):
    """One task under an honest coordinator. lies holds a cheater for each corrupt member, from the highest number down. Gives committee, coordinator, result and newcomers."""
    K = Com(net, *size, (e, sealed), range(size[0] - c + 1, size[0] + 1))
    K = K if kind == "keygen" else K.born()
    B, lead = kind == "reshare" and Com(net, 5, 5, 2, (0, False), (), K), Lead(net)
    for j, x in zip(K.C[::-1], lies):
        K.at[j].lie = x
    if slow:
        K.at[slow].lie = lie(say={"all": None})
    if kind == "sign" and not signed:
        K.approve(b"m", [j for j in K.at if j != shy])
    t = K.task(kind, new=B or None)
    got = lead.serve(t, K.at, [(b"m", K.approvals(b"m") | ({1: JUNK} if signed == "badly" else {}) if signed else {})] * (kind == "sign"))
    return K, lead, got, B, t


def framed(kind, *lies, **how):
    def play(net):
        K, lead, *_ = served(net, kind, lies, **how)
        return bool(lead.named() & set(K.good) - {how.get("slow")})
    return play


def stalled(kind, *lies, **how):
    """Six batches of six fail, and nobody is named."""
    def play(net):
        K, lead, got, *_ = served(net, kind, lies, **how)
        return not got and lead.failed == 6 and not lead.named()
    return play


def spent(kind, *lies, **how):
    """No key and no gift come out, no honest party of the purpose holds a share, and the coordinator takes no further batch of it."""
    def play(net):
        K, lead, got, B, t = served(net, kind, lies, **how)
        return not got and net.purpose((B or K).r) in lead.spent and not any("share" in (B or K).at[j].disk for j in (B or K).good)
    return play


def dropped(net):
    K, lead, got, *_ = served(net, "sign", (), c=0)
    return not got and lead.gone == set(K.at)


def spoiled(kind, *lies, **how): return lambda net: served(net, kind, lies, **how)[1].failed > 0
def both(**a): return lie(**a), lie(**a)
def lacking(*at): return [lambda s, kind, x: stuck(s, kind, x, at)] * 2


def erased(net):
    """An honest member erases the name during a signing batch, so that its host passes bare ends."""
    K, lead = born(net), Lead(net)
    K.at[7].lie = lambda s, kind, x: (setattr(K.at[1], "gone", K.at[1].gone or kind == "sums"), x)[1]
    lead.serve(K.task("sign"), K.at, [(b"m", K.approvals(b"m"))])
    return 1 in lead.named()


def parted(net, how):
    """A resharing fails at its second echo after six gifts have left, and a further batch gives. Gifts of the first reach newcomers. Gives True if they hold two names."""
    spied, (x, y) = [], both(tag=("use", 5), sign=("signature", JUNK))
    A, lead, got, B, t = served(net, "reshare", (lambda s, kind, z: (z[0] == "gift" and spied.append((s.sid, s.V)), x(s, kind, z))[1], y))
    if how == "kept":
        hand(t, B, got, [1, 2, 3, 4]), hand(t, B, lead.kept[net.purpose(B.r)], [5])
    else:
        gifts = {j: x for j, x in lead.logs[0][-1]["replies"].items() if x[0] == "gift"}
        hand(t, B, (*spied[0], gifts), [1, 2], "network"), hand(t, B, got)
    return len({x.disk["share"]["name"] for x in B.at.values() if "share" in x.disk}) > 1


def masks(net):
    """At 5 of 6 with V4 the seal set is the whole list. One dealer gives one false mask in each batch."""
    K, lead, left = Com(net, 6, 5, 2, (2, True), (6,)).born(), Lead(net), [1, 2, 3, 4, 5]
    K.at[6].lie = lambda s, kind, x: resealed(s, x, [left.pop(0)]) if kind == "start" and left else x
    lead.serve(K.task("sign"), K.at, [(b"m", K.approvals(b"m"))], 8)
    return lead.failed == 5 and not lead.named()


def restarted(net):
    """Gifts reach two newcomers, and the coordinator restarts. Nobody is corrupt."""
    A, lead, got, B, t = served(net, "reshare", (), c=0)
    hand(t, B, got, [1, 2]), lead.restart()
    hand(t, B, lead.serve(t, A.at) or lead.kept[net.purpose(B.r)])
    return len({x.disk["share"]["name"] for x in B.at.values() if "share" in x.disk}) > 1


def second(net):
    """Key generation fails at the echo of its use. The cheaters pass on its two openings on another link. Gives True if four honest parties hold a key and no batch follows."""
    K, lead, procs = Com(net, 7, 5, 2, (2, False), (6, 7)), Lead(net), {}
    K.at[6].lie, K.at[7].lie = both(tag=("use", 1), sign=JUNKED)
    for j, x in K.at.items():
        x.join = lambda t, draw, j=j, f=x.join: (y := f(t, draw)) and (procs.setdefault(j, y[0]), y)[1]
    t = K.task("keygen")
    lead.serve(t, K.at, limit=1)
    got, K.at[6].lie, K.at[7].lie = lead.logs[0][-1]["replies"], None, None
    for k in (0, 1):
        who = sorted(j for j, x in got.items() if x and x[0] == "shares")
        body = lambda l, rest: dict(vectors={j: got[j][1] for j in rest[:2]}, senders=rest, proofs=[got[j][2][l] for j in rest], signed=False)
        got = {l: procs[l].deliver(row=[(len(lead.logs[0]) + k, "opened", body(l, [j for j in who if j != l]))], via="network") for l in who if len(who) > 2}
    return not lead.serve(t, K.at) and sum("share" in K.at[j].disk for j in K.good) == 4


def objecting(to, then=None):
    def run(s, kind, x):
        if kind == "test":
            return "objections", [(s.j, i, s.place.sign(*s.net.objection(s.r, s.j, i))) for i in to if i in s.P and (s.j, i) not in s.listed] or [(s.j, 1, JUNK)]
        return then if kind == "answered" and then else x
    return run


def answering(y): return lambda s, kind, x: resealed(s, x, [4]) if kind == "start" else x if kind != "objected" else ("answers", {l: (a[0], JUNK) for l, a in x[1].items()}) if y == "false" else y


def returning(*at):
    """Silence at a message with tags, then a true count, then a lack at that old message."""
    def run(s, kind, x):
        if kind == "attest" or not hasattr(s, "old") and (kind, s.stage) != at:
            return x
        s.old, s.calls = getattr(s, "old", s.seen - 1), getattr(s, "calls", -1) + 1
        return None if s.calls == 0 else ("count" if s.calls == 1 and x[0] == "count" else "lack", s.old)
    return run


def gift(s, kind, x):
    out = [(ct, (e + 1) % p) for ct, e in x[3]] if x[0] == "gift" else ()
    return ("gift", d := [H(*y) for y in out], s.place.sign("given", s.net.task(s.t), s.sid, s.V, d), out) if out else x


JUNKED = ("signature", JUNK)
def false(kinds): return lambda s, kind, x: (x[0], (x[1] + 1) % p, *x[2:]) if x[0] in kinds else ("seed", JUNK, None) if x[0] == "seed" and "seeds" in kinds else x
def after(at, y): return lambda s, kind, x: y if (kind, s.stage) == at or kind == at else x
def join(a, b): return lambda s, kind, x: (y := a(s, kind, x)) and b(s, kind, y)


WAYS = [lie(), lie(part=True), lie(token="false"), lie(token="one"), lie(deal_=([4],)), lie(deal_=([4], True)), false(("shares",)), false(("mask",)), join(lie(part=True), false(("seeds",))),
        *[lie(tag=(at, 1), sign=y, part=at == "voted") for at in ("view", "use", "voted") for y in (None, JUNKED, END)],
        *[lacking(*at)[0] for at in (("echoed", "use"), ("echoed", "ends"), ("echoed", "first"), ("opened", "use"), ("opened", "locked"), ("opened", "second"), ("sign", "use"))],
        *[after(at, y) for at in ("start", "test", "sums", "echoed", "opened", "sign", "vote", "voted") for y in (None, END, ("complaint",))],
        objecting([1]), objecting([1, 2]), objecting([1], ("complaint",)), objecting([1], END), *[answering(y) for y in (None, END, ("complaint",), "false")],
        *[lambda s, kind, x, at=at: (x[0], x[1], x[2] | {1: JUNK}) if x[0] == "shares" and s.stage == at else x for at in ("ends", "first", "second")],
        lacking("opened", "over")[0], lacking("echoed", "over")[0], join(lie(part=True), lacking("voted", "over")[0]),
        *[returning(*at) for at in (("echoed", "ends"), ("echoed", "first"), ("opened", "locked"), ("echoed", "use"), ("opened", "use"))],
        *[after(("opened", "locked"), y) for y in (("complaint",), ("count", 0), None)], after(("echoed", "first"), ("lack", 0)), after(("echoed", "first"), ("lack", 99)),
        lambda s, kind, x: (*x[:2], None) if x[0] == "parts" else x, lambda s, kind, x: (*x[:2], x[2] | {min(x[2]): JUNK}) if x[0] == "parts" and x[2] and s.stage == "fold" else x,
        lambda s, kind, x: (x[0], {b: (y + 1) % p for b, y in x[1].items()}, x[2]) if x[0] == "parts" and s.stage == "fold" else x,
        lambda s, kind, x: ("certificate", JUNK) if x[0] == "certificate" else x, lambda s, kind, x: (*x[:2], JUNK, x[3]) if x[0] == "gift" else x, gift]


def pairs_(step_):
    """Each step_-th pair of ways to cheat. A fault is an honest member named, more than two failed batches, or a task that is not done."""
    def run(net):
        cases = [(k, e, a, b) for k in ("keygen", "sign", "reshare") for e in ((1, False), (2, False), (2, True)) for a, b in itertools.combinations_with_replacement(range(len(WAYS)), 2)][::step_]
        worst, wrong = 0, []
        for k, (e, sealed), a, b in cases:
            K, lead, got, B, t = served(net, k, (WAYS[a], WAYS[b]), e=e, sealed=sealed)
            if not got or lead.named() & set(K.good) or lead.failed > 2 or B and not all(hand(t, B, got).values()):
                wrong.append((k, e, sealed, a, b, bool(got), sorted(lead.lied), sorted(lead.silent), lead.failed))
            worst = max(worst, lead.failed)
        print("     %d runs, each %dth case on pairs of %d ways, of which the first does not cheat: at most %d failed batches, %d runs with a fault" % (len(cases), step_, len(WAYS), worst, len(wrong)), flush=True)
        return bool(wrong)
    return run


NAMES = [
    ("step count", "counts with the quorum of the step: an honest member is named", [framed("keygen", lie(tag=("view", 1), sign=JUNKED))]),
    ("opening count", "2f + 1 signatures for an opening: the purpose is spent with no key", [spent("keygen", *lacking("opened", "second"))]),
    ("S unnamed", "a seal set of members that are not named: a batch fails beside one silent member", [spoiled("sign", lie(), lie(say={"all": None}), sealed=True)]),
    ("S undropped", "a seal set with no dropped member: a batch fails beside one bare end", [spoiled("sign", lie(), lie(say={"all": END}), sealed=True)]),
    ("S may repeat", "the same seal set after an objection: five batches fail with no name", [masks]),
    ("token count", "one token for each other member: no round ends, and nobody is named", [stalled("sign", *both(token="one"), sealed=True)]),
    ("tokens always", "tokens also with no part: an honest member is named", [framed("sign", lie(say={"all": None}), sealed=True, size=(7, 6, 1), e=0, c=1)]),
    ("tokens in rounds", "tokens in rounds of B.3 only: the same", [framed("keygen", sealed=True, c=0)]),
    ("seal spares objections", "no name for an objection in place of tokens: the same", [framed("sign", lie(deal_=([4],)), sealed=True)]),
    ("seal spares complaint", "no name for a complaint in place of tokens: the same", [framed("sign", lie(deal_=([4], True)), sealed=True)]),
    ("asks at once", "signatures at the first lack: each batch fails with no name", [stalled("reshare", *lacking("echoed", "use"))]),
    ("last lack only", "an older lack draws nothing: the purpose is spent with no key", [spent("keygen", returning("opened", "use"), c=1, e=1)]),
    ("lives on", "a process signs after its last reply: honest members are named", [framed("keygen", lacking("opened", "over")[0], c=1), framed("reshare", lacking("echoed", "over")[0], c=1)]),
    ("reads ends", "replies to the lock are read: each batch fails with no name", [stalled("sign", *lacking("opened", "locked"))]),
    ("end at lock", "a bare end there is an answer: all members leave the list", [dropped]),
    ("holds", "no relay beside a lack: the purpose is spent with no key", [spent("keygen", *both(tag=("use", 1), sign=JUNKED))]),
    ("names unsigned", "a name for a false signature: each batch fails with no name", [stalled("keygen", lie(tag=("view", 1), sign=JUNKED))]),
    ("end in keygen", "a name for a bare end in key generation: the same", [stalled("keygen", lie(tag=("view", 1), sign=END))]),
    ("end excused", "no name for a bare end in a signing: an honest member is named", [erased]),
    ("names at vote", "a name for a vote with no tags: each batch fails with no name", [stalled("sign", *both(part=True, say={"vote": ("complaint",)}))]),
    ("names at echo", "a name for an echo with no tags: the same", [stalled("sign", *both(say={"sign": ("complaint",)}))]),
    ("names decline", "a name for declining an approved message: the same", [stalled("sign", *lacking("sign", "use"))]),
    ("approval tested", "the coordinator tests an approval: honest members are named", [framed("sign", signed="badly", c=0)]),
    ("echo spares objections", "no name for an objection at the test: the same", [framed("reshare", lie(deal_=([4],)))]),
    ("echo spares complaint", "no name for a complaint at the first echo: the same", [framed("reshare", lie(deal_=([4], True)))]),
    ("spares lack", "no name for a lack, beside one slow member: the same", [framed("reshare", *both(tag=("view", 1)), slow=2)]),
    ("spares decline", "no name for declining a message with no such approval: the same", [framed("sign", signed=False, shy=1, c=0)]),
    ("further batch", "a further batch past the lock: the purpose is spent with no key", [spent("keygen", *both(say={("opened", "use"): None})), spent("reshare", *both(say={("echoed", "use"): None}))]),
    ("drops", "gifts of the failed batch are dropped: newcomers hold two names", [lambda net: parted(net, "kept")]),
    ("one link", "gifts on one link only: the same", [lambda net: parted(net, "seen")]),
    ("marks stored", "the mark of a relayed share outlasts a restart: the same", [restarted]),
    ("member link", "deliveries on one link only: four honest parties hold a key, and no batch follows", [second]),
    ("answers first", "answers to objections are tested before a replay: an honest member is named", [framed("sign", answering("false"))]),
    ("no tags", "a replay leaves out tags: honest members are named", [framed("sign", lie(part=True))]),
    ("quorum met", "a replay takes quorums as met: the same", [framed("sign", lie(part=True))]),
    ("no lack", "a replay leaves out a lack: the same", [framed("sign", lie(part=True, tag=("view", 1)))]),
    ("replays tokens", "a replay compares tokens: each batch fails with no name", [stalled("sign", lie(), lie(token="false"), sealed=True)]),
    ("asks at once, names at vote, names at echo, names decline, further batch", "the three rules together: pairs of cheaters cause faults", [pairs_(59)]),
]
