"""A beacon on a chain (Table B of proofs/adaptive-robust.md), for adaptive_robust_inputs.py. Consensus is ideal: the leader picks items, a node tests them, and the play says when a block is final."""
from _adaptive_robust_moves import *

CTX, LAST = b"beacon", 2**32 - 1


def schedule(gen, blocks):
    """Round -> the triggers below its newest request."""
    trs, out = [gen["first"]], {}
    for b in blocks:
        for x in b["items"]:
            if x["kind"] == "trigger":
                trs = trs + [dict(desc=H(x["tr"]["desc"]), name=x["tr"]["name"], order=x["tr"]["desc"]["order"])]
            elif x["kind"] == "request":
                out[x["round"]] = trs
    return out, trs


class Verifier(Reader):
    def __init__(s, net, gen):
        Party.__init__(s, net, "verifier")
        s.gen = gen

    def value(s, blocks, round, sig, order=None, late=False):
        sch = schedule(s.gen, blocks)[0]
        s.form(round in sch)
        trs = sch[round][:-1] if late and not s.keeps("no fallback") else sch[round]
        o = trs[-1]["order"] if order is None or s.keeps("schedule") else order
        s.form(verify(s.net, s.gen["t"], (CTX, o, round), sig, s.keeps("strict decoder")))
        return H("value", sig if forms(s, "value of the whole signature") else sig["w"])

    @step("blocks", "round", "sig", "order?", "late?")
    def check(s, **m): return s.value(**m)


class Node(Verifier):
    @step("path", "items")
    def test(s, path, items):
        for n, x in enumerate(items):
            below = path + [dict(items=items[:n])]
            flat, (sch, trs) = [y for b in below for y in b["items"]], schedule(s.gen, below)
            if x["kind"] == "request":
                last = [y["round"] for y in flat if y["kind"] == "request"]
                s.form(0 <= x["round"] <= LAST)
                nxt = max(last) + 1 if last else s.gen["round"]
                s.need(rounds_rise=x["round"] >= nxt, no_round_is_skipped=x["round"] <= nxt, due=x["round"] <= s.net.clock)
            elif x["kind"] == "signature":
                s.keeps("signature in a block") and s.value(below, x["round"], x["sig"])
            else:
                tr, recs = x["tr"], [s.gen["rec"]] + [dict(y["tr"]["desc"]) for y in flat if y["kind"] == "trigger"]
                s.form(any(whole(s.net, tr, r) for r in recs + ([] if s.keeps("dealers on the path") else [x["rec"]])))
                s.need(order_rises=tr["desc"]["order"] > trs[-1]["order"])
                s.form(forms(s, "a trigger waits for no round") or set(sch) <= {y["round"] for y in flat if y["kind"] == "signature"})
        return True


class Beacon(Mover):
    def __init__(s, net, d, corrupt=False):
        super().__init__(net, d, corrupt)
        s.view = []

    def may(s, mu): s.form(s.corrupt or mu in s.ok or mu[0] == CTX)      # rounds run ahead freely

    @step("mu")
    def word(s, mu):
        s.need(context_of_the_beacon=mu[0] != CTX)
        s.ok.add(mu)
        return True

    @step("mu", "a", "cookies")
    def last(s, mu, a, cookies):
        s.live(), s.form(s.corrupt or mu in s.ok)
        return s.release(mu, a, cookies)

    @step("block", "final")
    def see_block(s, block, final):
        """From its node."""
        s.need(final_blocks=final, no_gap=block["h"] == len(s.view))
        s.view.append(block)
        return True

    @step("round", "a", "cookies", "order?", "version?", "late?")
    def open(s, round, a, cookies, order=None, version=None, late=False):
        s.live()
        sch, trs = schedule(s.net.gen, s.view)
        s.need(request_in_the_view=round in sch)
        trs = sch.get(round, trs)
        trs = trs[:-1] if late and not s.keeps("no fallback") else trs
        s.need(own_committee=trs[-1]["desc"] == s.rec["desc"], named_sharing=trs[-1]["name"] == s.rec["digest"], version=s.version == s.rec["version"])
        return s.release((CTX, s.rec["order"] if order is None or s.keeps("own order number") else order, round), a, cookies)

    @step("trigger")
    def erase(s, trigger):
        s.live(), s.form(any(whole(s.net, trigger, r) for r in [s.rec, *s.source.values()]) and trigger["desc"]["order"] > s.rec["order"])
        sch, trs = schedule(s.net.gen, s.view)
        s.need(erasure_from_the_view=trigger["name"] in [t["name"] for t in trs],
               open_rounds={r for r, t in sch.items() if t[-1]["desc"] == s.rec["desc"]} <= {y["round"] for b in s.view for y in b["items"] if y["kind"] == "signature"})
        s.wipe()
        return True


class Chain:
    def __init__(c, net, f=1):
        c.net, c.f, c.K = net, f, first(net, f, cls=Beacon)
        r = rec(c.K)
        net.gen, net.clock = dict(t=r["t"], round=1, rec=r, first=dict(desc=r["desc"], name=r["digest"], order=r["order"])), 9
        c.node, c.v, c.blocks, c.all = Node(net, net.gen), Verifier(net, net.gen), [], [c.K]

    def post(c, *items, final=True, miss=()):
        """A block that passes the test of a node goes to all places but those of the committees in miss."""
        if not c.node.test(path=c.blocks, items=list(items)):
            return False
        b = dict(h=len(c.blocks), items=list(items))
        [ask(K, "see_block", block=b, final=final) for K in c.all if not any(K is M for M in miss)]
        c.blocks += [b] * final
        return True

    def join(c, new):
        c.all.append(new)
        [ask(new, "see_block", block=b, final=True) for b in c.blocks]

    def move(c, K, **kw):
        new, desc = born(c.net, K, bad=range(1, c.f + 1), **kw)
        c.join(new)
        return new, move(K, new, desc)

    def retry(c, K, new, tr):
        two = again(c.net, K, new[1].keys, tr["desc"], range(1, c.f + 1), Beacon)
        c.join(two)
        return two, move(K, two, tr["desc"])

    def value(c, K, r, order=None, who=None, **m):
        """The signature that the places of K give for round r. By default only honest places answer in the last step."""
        R = ahead(K, (CTX, order or rec(K)["order"], r))
        m.update(dict(order=order) if order else {})
        return R and finish(R, R["a"], ask(K, "open", who or good(K), lambda j: dict(cookies=R["cookies"][j]), round=r, a=R["a"], **m), c.f)

    def two(c, r, one, two, **m):
        """True if verifiers take two values for round r. Each entry is a signature, the chain of its verifier and an order number."""
        v = [x and c.v.check(blocks=b, round=r, sig=x, **(dict(order=o) if o else {}), **m) or x and c.v.check(blocks=b, round=r, sig=x) for x, b, o in (one, two)]
        return all(v) and v[0] != v[1]

    def dead(c, r):
        """True if round r is requested and no committee gives a value that a verifier takes."""
        return r in schedule(c.net.gen, c.blocks)[0] and not any((x := c.value(K, r)) and c.v.check(blocks=c.blocks, round=r, sig=x) for K in c.all)

    def wipe(c, K, tr): ask(K, "erase", trigger=tr)


req = lambda r: dict(kind="request", round=r)
sgn = lambda r, x: dict(kind="signature", round=r, sig=x)
trg = lambda tr, rec=None: dict(kind="trigger", tr=tr, rec=rec)
def both(play, *a): return [lambda n, f=f: play(Chain(n, f), *a) for f in (1, 2)]


def honest(c):
    K, ok, r = c.K, True, 0
    for turn in range(2):
        for _ in range(2):
            r += 1
            ok &= c.post(req(r)) and c.post(sgn(r, c.value(K, r)))
        new, tr = c.move(K)
        ok &= c.post(trg(tr))
        c.wipe(K, tr)
        ok &= all(K[j].d.get("erased") for j in good(K))
        K = new
    return ok and c.post(req(5)) and c.post(sgn(5, c.value(K, 5))) and not knows(c.net, *c.net.keys[c.net.gen["t"]])


def again_round(c):
    c.post(req(1))
    one, early = c.value(c.K, 1), list(c.blocks)
    c.post(sgn(1, one))
    new, tr = c.move(c.K)
    c.post(trg(tr)), c.post(req(1))
    return c.two(1, (one, early, None), (c.value(new, 1), c.blocks, None))


def jump(c):
    c.net.clock = LAST      # a clock that has run on, so that only the test on the number stands in the way
    c.post(req(LAST))
    return not any(c.post(req(r)) for r in (1, 2, LAST, LAST + 1))


def early(c, how):
    c.net.clock = 0
    if how == "request":
        c.post(req(1))
    if how == "word":
        ask(c.K, "word", mu=(CTX, 1, 1))
        return verify(c.net, c.net.gen["t"], (CTX, 1, 1), sign(c.K, (CTX, 1, 1), good(c.K)))
    return verify(c.net, c.net.gen["t"], (CTX, 1, 1), c.value(c.K, 1))


def lost(c, how):
    """The network reads the value of round 1 and holds it back. Or it shows a trigger that no block holds, and round 1 is asked next."""
    new, tr = c.move(c.K)
    if how == "shown":
        c.wipe(c.K, tr), c.post(req(1))
        return c.dead(1)
    c.post(req(1))
    one = c.value(c.K, 1)
    how == "false" and c.post(sgn(1, dict(one, w=H(0))))
    c.post(trg(tr)), c.wipe(c.K, tr)
    return bool(one) and c.dead(1)


def skipped(c):
    """The old committee misses the block of a request and sees the block of the trigger. After the word to erase it sees all blocks in order."""
    new, tr = c.move(c.K)
    c.post(req(1), miss=[c.K]), c.post(trg(tr)), c.wipe(c.K, tr)
    [ask(c.K, "see_block", block=b, final=True) for b in c.blocks]
    return c.dead(1)


def known_ahead(c):
    """The commitment of the attempt that signs opens before the request."""
    R = ahead(c.K, (CTX, 1, 1))
    guess = H("value", R["runs"][R["a"]]["w"])
    c.post(req(1))
    return c.v.check(blocks=c.blocks, round=1, sig=c.value(c.K, 1)) == guess


def busy(c):
    """Each block asks a round, and signatures come two blocks later. The trigger stands at once, and the old places erase after their last round."""
    new, tr = c.move(c.K)
    ok = c.post(req(1)) and c.post(req(2)) and c.post(trg(tr), req(3))
    c.wipe(c.K, tr)
    ok &= c.post(sgn(1, c.value(c.K, 1)), req(4)) and c.post(sgn(2, c.value(c.K, 2)), sgn(3, c.value(new, 3)))
    c.wipe(c.K, tr)
    return ok and all(c.K[j].d.get("erased") for j in good(c.K))


def barred(c, lag):
    """A round is due at each height, each block asks it, and a signature comes lag blocks after its request. At each height the trigger is offered first, behind all signatures that have come. The move works if twelve blocks pass without it."""
    new, tr = c.move(c.K)
    c.post(req(1))
    for r in range(2, 14):
        c.net.clock, come = r, [sgn(r - lag, c.value(c.K, r - lag))] if r > lag else []
        if c.post(*come, trg(tr)) or not c.post(*come, req(r)):
            return False
    return True


def strangers(c):
    Z = outsiders(c.net, c.f, cls=Beacon)
    new, desc = born(c.net, Z, bad=Z, t=c.net.gen["t"], order=5)
    c.post(trg(move(Z, new, desc), dict(rec(Z), t=c.net.gen["t"]))), c.post(req(1))
    return c.dead(1)


def retried(c):
    new, tr = c.move(c.K)
    two, tr2 = c.retry(c.K, new, tr)
    c.post(trg(tr)), c.post(req(1))
    return bool(tr2) and c.two(1, (c.value(new, 1), c.blocks, None), (c.value(two, 1), c.blocks, None))


def one_number(c):
    """Two descriptions stand under one order number, and the chain holds the trigger of the first."""
    (one, t1), (two, t2) = c.move(c.K), c.move(c.K)
    c.post(trg(t1)), c.post(req(1))
    return bool(t2) and c.two(1, (c.value(one, 1), c.blocks, None), (c.value(two, 1), c.blocks, None))


def lower(c):
    low, t2 = c.move(c.K)
    high, t3 = c.move(c.K, order=3)
    c.post(trg(t3))
    c.wipe(low, t3), c.post(trg(t2)), c.post(req(1))
    return c.dead(1)


def forked(c):
    new, tr = c.move(c.K)
    c.post(req(1), final=False, miss=[new])
    one = c.value(c.K, 1)
    c.post(trg(tr), req(1))
    return c.two(1, (one, [dict(items=[req(1)])], None), (c.value(new, 1), c.blocks, None))


def old_too(c, how):
    """The old committee is asked after the trigger, on its own order number or on the new one, or it has missed the block of the trigger."""
    new, tr = c.move(c.K)
    c.post(trg(tr), miss=[c.K] * (how == "gap order")), c.post(req(1))
    o = 2 if "order" in how else None
    one = c.value(c.K, 1, order=o, **dict(late=True) if how == "late" else {})
    return c.two(1, (one, c.blocks, 1 if how == "own" else None), (c.value(new, 1), c.blocks, None), **dict(late=True) if how == "late" else {})


def versions(c):
    c.post(req(1))
    one = c.value(c.K, 1)
    for p in c.K.values():
        p.version = 2
    return c.two(1, (one, c.blocks, None), (c.value(c.K, 1), c.blocks, None))


def encodings(c):
    c.post(req(1))
    one = c.value(c.K, 1)
    return c.two(1, (one, c.blocks, None), (dict(one, z=[one["z"][0] + P, one["z"][1]]), c.blocks, None))


ROWS = [
    ("rounds rise", "rounds rise: two values of a round", both(again_round)), ("no round is skipped", "no round is skipped, where all rounds are due: no further round can be asked", both(jump)),
    ("due", "a request is due: the value shows early", both(early, "request")),
    ("signature in a block", "a signature in a block is tested: a round is read and lost", both(lost, "false")),
    ("dealers on the path", "dealers lie on the path: no value comes", both(strangers)),
    ("order rises", "order numbers rise: no value comes", both(lower)),
    ("open rounds", "erasure waits for open rounds: a round is read and lost", both(lost, "posted")),
    ("final blocks", "blocks are final: a value shows that the chain then replaces", both(forked)),
    ("request in the view", "the request stands in the view: the value shows early", both(early, "none")),
    ("named sharing, mark of step 8, one name", "the sharing that the trigger names, where a retry makes a second name: two values", both(retried)),
    ("value of the whole signature", "the value hashes the whole signature: the value shows early", both(known_ahead)),
    ("version", "the version of the description: two values", both(versions)),
    ("own committee, named sharing, schedule", "the own committee and the named sharing, with the schedule at the verifier: two values", both(old_too, "own")),
    ("own committee, named sharing, own order number", "the same two, with the own order number: two values", both(old_too, "order")),
    ("own committee, named sharing", "the same two, with two descriptions under one order number: two values", both(one_number)),
    ("no gap", "no gap: no value comes", both(skipped)),
    ("no gap, own order number", "the same, with the own order number: two values", both(old_too, "gap order")),
    ("context of the beacon", "no other approval under the context: the value shows early", both(early, "word")),
    ("erasure from the view", "erasure on the view only: no value comes", both(lost, "shown")),
    ("no fallback", "no fallback: two values", both(old_too, "late")),
    ("strict decoder", "a strict decoder: two values", both(encodings)),
    ("a trigger waits for no round", "a trigger waits for no round: leaders that ask a round in each block keep it out, where a signature comes two blocks after its request", both(barred, 2)),
]
late_ask = both(old_too, "own") + both(old_too, "order")
IDLE = [("own committee", "the own committee alone", late_ask + both(one_number)), ("named sharing", "the named sharing alone", both(retried) + late_ask + both(one_number)),
        ("own committee, named sharing", "the own committee and the named sharing together, where each order number is given once", both(retried) + late_ask),
        ("schedule", "the schedule alone", both(old_too, "own")), ("own order number", "the own order number alone", both(old_too, "order") + both(old_too, "gap order")),
        ("a trigger waits for no round", "the rule that a trigger waits for no round, where a signature comes in the next block", both(barred, 1))]
HONEST = both(honest) + both(busy)
