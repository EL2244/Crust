"""Parts of certificates_inputs.py: plays on the lock and the load, and the moves that later plays share."""
from functools import partial as P

from _cert_tools import *

JUNK = b"0" * 32


def three(net, bad=(3, C), **kw): return Group(net, 3, 2, 1, bad, **kw)
def unit(p, at=0): return (np.arange(p.k * p.L * p.nb).reshape(p.k, p.L, p.nb) == at).astype(np.int64)
def times(p, c, e): return 8 * (c * from_slot(e, p.n) % Q).ravel() % Q
def shifted(j, e): return lambda x, b: dict(x, M=(x["M"] + times(b.p, x["c"], b.p.lam[j] * e() % Q)) % Q)
def opens(g, r): return r.end is None and g.until(r, lambda: g.released(r))
def names_honest(g, r): return r.end is not None and g.honest(settle(r)[0])
def plain_change(m, **body): return dict(m, body=dict(m["body"], **body))


def row_through(x, b, e, true):
    """A row with the slots of a shifted share that is true at the places in true."""
    xs = b.p.sl + list(true)
    return x[0], coefficients(xs, np.concatenate([(at(x[1], b.p.sl) + weigh(x[0], e)) % Q, at(x[1], true)]))


def false_share(g, j, true, hook={}, S=(1, 3), **kw):
    """Signer j loads a shifted share, signs a row that is true at the places in true, and signs on the shifted share."""
    e = lambda: unit(r.p, 1)
    r = g.run(S, n=12, hook=hook, lie={j: {"delta": lambda x, b: (x + e()) % Q, "row": lambda x, b: row_through(x, b, e(), true), ("row", 2): shifted(j, e)}}, **kw)
    r.ready()
    return r


def cert_share(r, m, att, **more):
    """The certificate of the coordinator on a message of a signer."""
    b, j, a = r.b, m["frm"], m["step"][1]
    return head(r, "key", **dict(kappa=b.kappa, msg=m, t=b.t, t2=b.t2, root=b.lists["root"], cor={y: b.shown["cor", C, j, y] for y in (a, "U")}, delta=b.set["deltas"][j], att=att) | more)


def early_ask(net, forge):
    """Signer 1 locks, helper 2 is asked for its seeds, and 1 goes on without the lock of 2."""
    g = three(net)
    r = g.run([1, 3])
    y = r.co.digest(th=r.th, echoes=r.upto("passed"))
    locks = {e: g.nodes[e].lock(th=r.th, reply=y["reply"], echoes=y["echoes"], values=y["values"][e]) for e in (1, 3)}
    op = g.nodes[2].ask(th=r.th, ask=r.co.say(r.b, "ask", "all", None, None))["opening"]
    r.seen["delta"] = {1: g.nodes[1].go(th=r.th, locks=locks | ({2: resign(r, locks[3], by=3, frm=2)} if forge else {}))}
    return g.found({1: share(r, 1, points(r, keys_of(r, g, op), 1))})


def signer_opens(net):
    """A signer outside the helpers opens its seeds, and the other signer goes on without its lock."""
    g = Group(net, 4, 2, 1, (3, C))
    r = g.run([1, 4], Hs=[1, 2, 3])
    r.upto("passed")
    y = r.co.digest(th=r.th, echoes=r.seen["passed"] | {4: r.seen["kept"][4]})
    locks = {e: g.nodes[e].lock(th=r.th, reply=y["reply"], echoes=y["echoes"], values=y["values"][e]) for e in (1, 2, 3)}
    op = g.nodes[4].ask(th=r.th, ask=r.co.say(r.b, "ask", "all", None, None))["opening"]
    r.seen["delta"] = {1: g.nodes[1].go(th=r.th, locks=locks)}
    return g.found({1: share(r, 1, points(r, keys_of(r, g, op), 1))})


def network(stage, change, net, after=None, **kw):
    """Nobody is corrupt. The network changes what travels at one stage."""
    g = three(net, (), **kw)
    r = g.run([1, 3], n=12, hook={stage: change})
    r.whole()
    if after and r.end is None:
        r.go(lambda _: after(r))
    return g.stuck(r)


def cheat(lie, net, win=None, hook={}, who=3, after=None, **kw):
    """An honest coordinator beside one cheater."""
    g = three(net, (who,), **kw)
    r = g.run([1, 3], n=12, hook=hook, lie={who: lie})
    r.whole()
    if after and r.end is None:
        r.go(lambda _: after(r))
    return (win or Group.stuck)(g, r)


def kernel_set(net, again):
    """The coin shows, and a second set holds a shift in its kernel."""
    g, e = three(net), []

    def swap(x, r):
        e.append(solve(coin(r.p, r.b.dg, {h: m["body"][1] for h, m in x.items()}), np.zeros(r.p.r, np.int64), kernel=True).reshape(1, r.p.L, r.p.nb))
        d = r.b.set["deltas"]
        r.b.set = dict(deltas=d | {3: (d[3] + e[0]) % Q}, delta=(r.b.set["delta"] + r.p.lam[3] * e[0]) % Q)
        [g.nodes[h].piece(th=r.th, set=r.co.say(r.b, "set", "all", r.b.dg, r.b.set)) for h in r.p.H if again or h == 3]
        return x
    r = g.run([1, 3], n=12, hook={"piece": swap}, lie={3: {("row", 2): shifted(3, lambda: e[0])}})
    r.ready()
    return opens(g, r)


def other_pieces(who, x, r): return {e: resign(r, x, body=x["body"] | {3: JUNK}) if e == who else x for e in r.p.all[:-1]}


def row_on_false_coin(net):
    """Signer 1 is no helper."""
    g = Group(net, 4, 2, 1, (4, C))
    r = g.run([1, 4], Hs=[2, 3, 4], hook={"pieces!": P(other_pieces, 1), "row": lambda x, r: x | {2: None}})
    r.ready()
    return "step" in r.seen["row"][1] and g.framed(r, head(r, "coin", row=r.seen["row"][1], pieces=r.b.pieces, t=r.b.t, hashes_=r.b.view["piece hash"]))


def sub_shares(g, r):
    """The share of signer 1 from the point that a complaint opens and the point of holder 3."""
    c = r.end and r.end[0] == "cert" and r.end[2]["cert"]
    if not c or c["kind"] != "complaint" or c["msg"]["to"] != 1:
        return False
    return g.found({1: from_slot(slots(r.p, {c["msg"]["frm"]: c["msg"]["body"]["F"], 3: g.recs[3]["pts"][1]}), r.p.n)})


def only_at_two(make):
    def hook(y, r):
        rows, chi = make(y, r)
        return {1: y, 3: y, 2: dict(y, rows=rows, sig=resign(r, y["sig"], body=loaded(r.p, r.b.dg, y["set"], chi, {j: m["body"][1] for j, m in rows.items()})))}
    return hook


def helper_on_false_coin(net):
    g = three(net)
    r = g.run([1, 3], hook={"pieces!": P(other_pieces, 2), "loaded!": only_at_two(lambda y, r: (y["rows"], coin(r.p, r.b.dg, r.b.pieces | {3: JUNK})))})
    r.ready()
    return sub_shares(g, r) and names_honest(g, r)


def lone_piece(net, past):
    """An honest coordinator, and helper 2 lies alone: to the coordinator, or past it to helper 1. The play wins if an honest helper complains."""
    g = three(net, (2,))
    hook = {"pieces!": lambda x, r: {e: resign(r, x, by=2, body=x["body"] | {2: JUNK}) if e == 1 else x for e in r.p.all[:-1]}}
    r = g.run([1, 3], n=12, hook=hook if past else {}, lie={} if past else {2: {"piece": lambda x, b: (x[0], JUNK)}})
    r.whole()
    return r.end is not None and r.end[0] == "cert" and r.end[2]["cert"]["kind"] == "complaint"


def row_elsewhere(net):
    """Signer 3 signs a false row with true slots under a digest that holds other hashes of its points."""
    g, false = three(net, (3,)), {h: H("false", h) for h in (1, 2, 3)}
    other = lambda r: r.b.t | tree({("key mask", 3): false})
    r = g.run([1, 3], lie={3: {"row": lambda x, b: (x[0], bump(x[1], 1, 0))}}, hook={"row": lambda x, r: x | {3: resign(r, x[3], dg=H(other(r)))}})
    r.ready()
    return "ack" in r.seen and all(verdict(r, dict(r.seen["ack"][h]["cert"], t=other(r), list=false)) == h for h in (1, 2))


def set_and_row(g, r): return g.framed(r, head(r, "set", msg=r.seen["set!"], row=r.seen["row"][3]))


def on_other_coin(x, b):
    """A row that is true on another coin."""
    chi = bump(x[0])
    return chi, coefficients([1, 2], weigh(chi, (b.rec["F"][:2] - b.rho[:2]) % Q))


def true_row_on_other_coin(net):
    """Signer 3 signs a true row on another coin, and the coordinator seals it."""
    g = three(net)
    r = g.run([1, 3], lie={3: {"row": on_other_coin}})
    r.ready()
    return r.end is not None and r.end[0] == "cert" and names_honest(g, r)


def forged_row(net):
    g = three(net)
    r = g.run([1, 3], hook={"loaded!": only_at_two(lambda y, r: (y["rows"] | {1: dict(y["rows"][1], body=(r.b.chi, bump(y["rows"][1]["body"][1], 1, 0)))}, r.b.chi))})
    r.ready()
    return sub_shares(g, r)


def swapped_row(net):
    """The digest holds another row for an honest signer outside the helpers."""
    g = Group(net, 4, 2, 1, (3, C))

    def hook(y, r):
        rows = y["rows"] | {4: dict(y["rows"][4], body=(r.b.chi, bump(y["rows"][4]["body"][1], 1, 0)))}
        r.b.t2 = loaded(r.p, r.b.dg, y["set"], r.b.chi, {j: m["body"][1] for j, m in rows.items()})
        r.b.dg2 = H(r.b.t2)
        return dict(y, rows=rows, sig=resign(r, y["sig"], body=r.b.t2))
    r = g.run([3, 4], Hs=[1, 2, 3], hook={"loaded!": hook})
    return r.whole() is not None or names_honest(g, r)


def long_row(net):
    g = three(net)
    return opens(g, false_share(g, 3, [1, 2]))


def short_row(net):
    g = three(net)
    return opens(g, false_share(g, 3, [3]))


def lost_complaint(net):
    g = three(net)
    return opens(g, false_share(g, 3, [1], hook={"ack": lambda x, r: x | {2: resign(r, x[3], by=3, frm=2)}}))


def long_row_forwarded(net):
    g = three(net, (3,))
    return g.stuck(false_share(g, 3, [1, 2]))


def second_row(net):
    """A second row of signer 5, with true slots and true at helper 4, reaches this helper first."""
    g = Group(net, 5, 3, 1, (5,))

    def hook(y, r):
        m = y["rows"][5]
        return {e: dict(y, rows=y["rows"] | {5: resign(r, m, body=(m["body"][0], (m["body"][1] + np.array([[0], [Q - 4], [1]])) % Q))}) if e == 4 else y for e in r.p.all[:-1]}
    r = g.run([1, 2, 5], hook={"loaded!": hook})
    r.whole()
    return g.stuck(r)


def moved_delta(net):
    g = three(net)

    def lie(x, b):
        e, d = unit(b.p), x["deltas"]
        return dict(x, deltas={1: (d[1] + e) % Q, 3: (d[3] - b.p.lam[1] * pow(int(b.p.lam[3]), -1, Q) % Q * e) % Q})
    r = g.run([1, 3], lie={C: {"set": lie}})
    r.whole(tries=1)
    return "row2" in r.seen and 2 in r.seen["row2"][1] and g.framed(r, cert_share(r, r.seen["row2"][1][2], r.att))


def false_sum_of_deltas(net):
    g = three(net)
    r = g.run([1, 3], n=12, lie={C: {"set": lambda x, b: dict(x, delta=(x["delta"] + unit(b.p)) % Q), ("sum", 2): lambda x, b: dict(x, M=(x["M"] + times(b.p, x["c"], unit(b.p))) % Q)}})
    r.ready()
    return opens(g, r)


def ends_on_certificate(g, r): return g.stuck(r) and r.end[0] == "cert"


KEY, FALSE, FRAME, LEAD, STUCK = "the key", "row 4 opens on false values", "an honest party is named", "an honest coordinator is named", "the batch stops with nobody named and no cheater in debt"
LOAD = [
    ("locks of helpers", KEY, [P(early_ask, forge=False), P(early_ask, forge=True)]),
    ("locks at the coordinator", STUCK, [P(network, "lock", lambda x, r: x | {2: dict(x[2], sig=JUNK)})]),
    ("signed set", STUCK, [P(network, "set!", lambda m, r: plain_change(m, delta=bump(m["body"]["delta"])))]),
    ("piece once", FALSE, [P(kernel_set, again=True)]),
    ("kept set", FALSE, [P(kernel_set, again=False)]),
    ("signed pieces", STUCK, [P(network, "pieces!", lambda m, r: dict(m, body=m["body"] | {2: JUNK}))]),
    ("pieces at a signer", FRAME, [row_on_false_coin]),
    ("pieces at a helper, own coin", KEY + ", and the helper is named", [helper_on_false_coin]),
    ("own coin", FRAME, [true_row_on_other_coin]),
    ("pieces at the coordinator", LEAD, [P(cheat, {"piece": lambda x, b: (x[0], JUNK)}, win=names_honest)]),
    ("degree at the coordinator", STUCK, [long_row_forwarded]),
    ("coin at the coordinator", STUCK, [P(cheat, {"row": on_other_coin}, win=ends_on_certificate)]),
    ("slots of rows", LEAD, [P(cheat, {"delta": lambda x, b: bump(x)}, win=names_honest)]),
    ("row degree", FALSE, [long_row]),
    ("rows under signature", STUCK, [second_row]),
    ("own delta", FRAME, [moved_delta]),
    ("signed row", KEY, [forged_row]),
    ("row test", FALSE, [short_row]),
    ("weighted slots", FALSE, [false_sum_of_deltas]),
    ("all acknowledge", FALSE, [lost_complaint]),
    ("judged complaint", STUCK, [P(cheat, {"complain": 1, "complaint": lambda x, b: dict(x, row=(x["row"][0], bump(x["row"][1])))})]),
    ("acknowledged at the coordinator", STUCK, [P(cheat, {"loaded": lambda x, b: x | {"chi": JUNK}}, who=2)]),
]
RULES_LOAD = [
    ("no rule on the set", "rule 5: a rule on the signature on the set; an honest coordinator is named", [P(cheat, {"delta": lambda x, b: bump(x)}, win=set_and_row)]),
    ("own digest, one digest", "rule 13: a false row under another digest; both honest helpers are named", [row_elsewhere]),
]
IDLE_LOAD = [
    ("pieces at a helper, pieces at a signer, pieces at the coordinator, own coin", "the tests of pieces and of the coin, if one helper lies beside an honest coordinator", [P(lone_piece, past=False), P(lone_piece, past=True)]),
    ("locks of signers", "the locks of signers", [signer_opens]),
    ("pieces at a helper", "the test of pieces at a helper", [helper_on_false_coin]),
    ("piece on set", "the set of a piece at the coordinator", [P(cheat, {"piece": lambda x, b: (JUNK, x[1])}, win=lambda g, r: g.stuck(r) or names_honest(g, r))]),
    ("own row", "the own row", [swapped_row]),
]
