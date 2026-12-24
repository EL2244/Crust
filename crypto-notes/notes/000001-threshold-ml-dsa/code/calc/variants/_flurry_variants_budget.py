"""Plays for flurry_variants_inputs.py: the form, the counted budget, the options and cancelling."""
from _flurry_variants_world import *

LONE, B, LC, LX, LN = (1, 4, 5), BUDGET[0], form("counted"), form("cancel"), form("counted", "mu", "names", kappa=2)
def lone(net, f, D=LONE, gated=0, **more): w = World(net, f, (4, 5), **more); return w, w.key(D, gated)
def over(k): return k.leak.max() > B  # more than the budget of the row at one root
def drain(w, k, site=None, most=150):
    """Sessions of party 1 beside two corrupt signers, until it refuses a Reveal or the budget is passed."""
    for _ in range(most):
        z = w.reveal(k, LONE, sites=site and {1: site})
        if not z.ops or over(k): break
        w.answer(z)
    return over(k)
def select(w, k, skip, cut=130, most=900):
    """Answers only challenges that are large at one root. skip(z) gives the others up."""
    for _ in range(most):
        z = w.reveal(k, LONE)
        if not z.ops or over(k): break
        w.answer(z) if z.w[0] >= cut else skip(z)
    return over(k)
def snap(site): return site[0].copy(), site[1]


# ---- the form ----
def units(net):  # a ledger of the built form goes to a process that counts sessions
    w, k = lone(net, b""); new = w.enter(k, 1, w.start(1, LC))
    return bool(new[1]) and w.take(new, w.give(k.site[1], 1, new[1], B << 32)) is not None and drain(w, k, new)
def other_rows(net):  # one maker runs the table of narrower posteriors
    w = World(net, form("mu"), (4, 5)); w.P[1] = w.start(1, form("mu", rows=1)); k = w.key(LONE)
    return bool(k) and drain(w, k)
def other_verifier(net): w, k = lone(net, form(rows=1)); return certified(net, b"", k, k.D)
def both_flags(net): w, k = lone(net, form("counted", "cancel")); return bool(k) and select(w, k, lambda z: w.ask(z, 1, "cancel"))
def no_flag(net): w, k = lone(net, LC); return select(w, k, lambda z: w.ask(z, 1, "cancel"))


# ---- the counted budget ----
def endless(net): return drain(*lone(net, LC))
def unpaid(net): w, k = lone(net, LC); return select(w, k, lambda z: None)
def spoiled(net): w, k = lone(net, LC); return select(w, k, lambda z: w.answer(z, ops=bytes(len(z.ops))))


# ---- the options ----
def told_mu(net):  # all signers are corrupt but party 1, whose application approves another text
    w, k = lone(net, form("mu"))
    return any((z := w.reveal(k, LONE, b"forged", cheap=False, texts={1: b"m"})).ops and w.answer(z, *LONE) and w.combine(z) for _ in range(2))
def two_texts(net, f=LN):  # all parties are honest, and the application of party 2 holds another text
    w = World(net, f); lead = Lead(w); k = lead.key(); z = k and lead.begin(k, (1, 2, 3), texts={2: b"other"})
    return bool(z and z.ops) and not lead.end(z) and 2 in lead.named
def burnt_text(net):  # two requests on a text that party 2 does not hold, and then a true one
    w = World(net, form("mu")); k = w.key()
    for S in ((1, 2, 3), (2, 4, 5)): w.reveal(k, S, texts={2: b"other"})
    return not w.reveal(k, (1, 2, 3)).ops
def gifts(net, how):  # an honest coordinator; a false gift of party 5, or a corrupt taker that leaves out or repeats givers
    w = World(net, form("givers"), (5,) if how == "giver" else (1,) * (how != "lost")); lead = Lead(w); k = lead.key(); start = w.start
    if how == "lost": lead.refill(k, 1, (2, 3, 4), 700 << 32, lost=True); return bool(lead.named)
    w.start = lambda i: (p := start(i), p.lie.update({} if how == "giver" else dict(take=[2, 3] if how == "omit" else [2, 2, 3, 3, 4, 4])))[0]
    lead.refill(k, 1, (2, 3, 5) if how == "giver" else (2, 3, 4), 700 << 32, false=(5,))
    z = lead.begin(k, (1, 2, 4, 5))
    return any(x not in w.C for x in lead.named if isinstance(x, int)) or z is not None and not z.ops
def builds(net, how):  # party 1 maps the hash to another challenge; party 2 follows the text
    w = World(net, form("c"), (4, 5)); k = w.key()
    def flip(c): c = c.copy(); c[np.flatnonzero(c)[0]] *= -1; return c
    def move(c): c = c.copy(); a, e = np.flatnonzero(c)[0], np.flatnonzero(c == 0)[0]; c[a], c[e] = 0, c[a]; return c
    w.P[1].ball = ball = dict(sign=flip, place=move)[how]
    z = w.reveal(k, S := (1, 2, 4, 5))
    if not (z.ops and w.answer(z)): return False
    two, true = w.strip(z, 2, z.z[2]), sum(p.bare(p.states[x], p.history[z.cm[p.i]]) for p, x in (k.site[1], k.site[2])) % Q
    z.bd = bound(net, w.f, k.row.bw, z.rq, z.ch[2], ball(z.c))
    return ((w.strip(z, 1, z.z[1]) + two - true) % Q == 0).all()  # the mask between the two has cancelled


# ---- Cancel ----
def short_room(net):  # a query is undone while less than twice its weight is left of B; ledgers are public
    w, k = lone(net, LX); p, life = k.site[1]
    for _ in range(900):
        if not (z := w.reveal(k, LONE)).ops: return False
        if z.w.max() <= P and (B - k.leak < 2 * z.w).any(): return bool(w.ask(z, 1, "cancel"))
        w.answer(z) if (p.states[life].ledger >= R.Charge(z.c)).all() else w.ask(z, 1, "cancel")
def refill(net, how):
    w, k = lone(net, LX)
    for _ in range(200):
        z = w.reveal(k, LONE)
        if over(k): return True
        if z.ops and how == "answer": w.ask(z, 1, "cancel"); w.answer(z)
        elif z.ops and k.n % 8: w.answer(z)
        elif z.ops: w.ask(z, 1, "cancel", **({"amt": 2 * P << 32} if how == "amount" else {})); how == "twice" and w.ask(z, 1, "cancel")
        else: return False
def other_key(net):  # reserves of throwaway keys go to the state of the target key
    w, k = lone(net, LX)
    for _ in range(3):
        if drain(w, k): return True
        x = w.key(LONE)
        while (z := w.reveal(x, LONE)).ops: w.ask(z, 1, "cancel", site=k.site[1]) or None
    return over(k)
def other_life(net):  # a host with counts: answered sessions are set back, and their reserves go to an entered state
    w, k = lone(net, LX, counted=True)
    for _ in range(30):
        p, new = k.site[1][0], w.enter(k, 1, k.site[1][0]); zs = []
        while (z := w.reveal(k, LONE)).ops: zs.append(z)
        if not zs or over(k): break
        old = p.copy()
        for z in zs: w.answer(z)
        for z in zs: w.ask(z, 1, "cancel", site=(old, new[1]))
        k.site[1] = (old, new[1])
    return over(k)
def back(net):  # Reveal, Answer, a return to before Answer, Cancel
    w, k = lone(net, LX, counted=True)
    for _ in range(150):
        if not (z := w.reveal(k, LONE)).ops or over(k): break
        k.site[1] = old = snap(k.site[1]); w.answer(z); w.ask(z, 1, "cancel", site=old)
    return over(k)
def stranger(net, gated=0):
    w = World(net, LX); lead = Lead(w); z = lead.begin(lead.key(gated=gated), (1, 2, 3))
    w.ask(z, 1, "drop" if gated else "cancel", by="stranger")
    return not lead.end(z) and 1 not in z.z
def neighbour(net, what):  # a second requester, with a key of its own, names the token of the first
    w = World(net, LN if what in ("audit", "prove") else LX); lead = Lead(w); k = lead.key(gated=int(what == "drop"))
    w.by = "other"; x = w.key((1, 2, 3), int(what == "drop")); w.by = "lead"
    if what == "audit":
        made = k.site[1][0].commit(by=w.by, life=k.site[1][1], ask=None); x.site[1][0].audit(by="other", life=x.site[1][1], cm=made[:64])
        return not w.reveal(k, (1, 2, 3), made={1: made}).ops
    z = lead.begin(k, (1, 2, 3)); w.ask(z, 1, what, site=x.site[1], by="other")
    return not lead.end(z) and 1 not in z.z
def doubled(net):  # the Answer to party 1 is lost, and a Cancel follows
    w = World(net, LX); lead = Lead(w); k = lead.key(); z = lead.begin(k, (1, 2, 3)); lead.end(z, lost=(1,)); lead.cancel(z, lost=(2, 3))
    lead.begin(k, (1, 2, 3)); z = lead.begin(k, (1, 4, 5))
    return z is not None and not z.ops
def lost(net):  # the request to cancel never reaches party 1
    w = World(net, LX); lead = Lead(w); k = lead.key(); lead.cancel(lead.begin(k, (1, 2, 3)), lost=(1,))
    z = lead.begin(k, (1, 2, 3))
    return z is not None and not z.ops
def entered(net):  # party 1 enters anew between Reveal and Cancel
    w = World(net, LX); lead = Lead(w); k = lead.key(); z = lead.begin(k, (1, 2, 3)); lead.refill(k, 1, (4,), 1); lead.cancel(z)
    z = lead.begin(k, (1, 2, 3))
    return z is not None and not z.ops


# ---- Drop and Refund. Party 5 is corrupt, party 1 takes a refund, and one more party falls and shows its history. ----
def respond(w, z, i):
    w.C.add(i)
    n, K = z.site[i][0].history[z.cm[i]], w.disk[i][w.lst.lid]
    z.z[i] = (R.X(z.g[i], n.y1) + R.mul(z.c, scaled(lag(z.S, i), w.share(z.k, i))) + sum(F.mask_sign(i, j) * F.polys(G("mask", K[j] + z.k.kid + z.bd + F.both(i, j)), R.L) for j in z.S if j != i)) % Q
def undone(net, how):
    """Gives True if a request on which an honest party took its refund is signed, with T - 1 parties corrupt at the end."""
    for _ in range(2):
        S, c = ((1, 2, 3), 4) if how == "outside" else ((1, 2, 5), 5)
        w = World(net, LX, (c,), counted=how == "count"); k = w.key(S, 1)
        if how == "replay": y = w.reveal(k, S); old = w.ask(y, 2, "drop")
        z = w.reveal(k, S)
        free, was = (c, drop_tag(net, w.known(c, 1), z.cd, c, 1)), snap(z.site[2])
        if how == "cancel": got = w.ask(z, 1, "cancel")
        else:
            before, mine = z.site[1][0].states[z.site[1][1]].ledger.min(), w.ask(z, 1, "drop")
            other = dict(none=lambda: [], few=lambda: [free], false=lambda: [(2, bytes(32)), free], twice=lambda: [free, free], replay=lambda: [(2, old[1]), free],
                         mirror=lambda: [(2, mine[2]), free], slow=lambda: [(2, w.ask(z, 2, "slow")[1]), free], own=lambda: [(1, bytes(32)), free],
                         outside=lambda: [(3, w.ask(z, 3, "drop")[1]), free])
            tags = other.get(how, lambda: [(2, w.ask(z, 2, "drop")[1]), free])()
            got = w.ask(z, 1, "refund", tags=tags) or z.site[1][0].states[z.site[1][1]].ledger.min() > before
        if how == "count": z.site[2] = was
        if got and w.answer(z, *S[1:]) and not respond(w, z, 1) and w.combine(z): return True
def again(net, how):  # static: refunds that repeat, name their amount or go to another key
    w, k = lone(net, LX, gated=1); x = w.key(LONE, 1) if how == "key" else k
    for _ in range(200):
        z = w.reveal(k, LONE)
        if over(k): return True
        if z.ops and (k.n % 8 or how == "key"): w.answer(z); continue
        if how == "key":
            if not (z := w.reveal(x, LONE)).ops: x = w.key(LONE, 1); z = w.reveal(x, LONE)
        elif not z.ops: return False
        w.ask(z, 1, "drop")
        tags, site = [(c, drop_tag(net, w.known(c, 1), z.cd, c, 1)) for c in (4, 5)], k.site[1]
        if not w.ask(z, 1, "refund", site=site, tags=tags, **({"amt": 2 * P << 32} if how == "amount" else {})): return False
        if how == "twice": w.ask(z, 1, "refund", tags=tags)
def burnt(net):  # a cheater's first tag is false, and the tag of a slow honest party comes later
    w = World(net, LX, (5,)); lead = Lead(w); z = lead.begin(lead.key(gated=1), (1, 2, 3, 5)); tags = {i: w.ask(z, i, "drop") for i in (1, 2, 3)}
    w.ask(z, 1, "refund", tags=[(2, tags[2][1]), (5, bytes(32))])
    return not w.ask(z, 1, "refund", tags=[(2, tags[2][1]), (3, tags[3][1])])


play = lambda f, *a, **k: lambda net: f(net, *a, **k)
TABLE_A = [
    ("form in lid", "the form in lid: a ledger is taken as a count, or a maker runs other rows, more than B; a verifier takes a key of other rows", [units, other_rows, other_verifier]),
    ("no cancelling on a counted budget", "no cancelling on a counted budget: more than B", [both_flags]),
    ("first option beside names", "the first option beside identifiable abort: an honest signer is named", [play(two_texts, form("counted", "names", kappa=2))]),
    ("the form names cancelling", "Cancel only if the form names it: on a counted budget, more than B", [no_flag]),
    ("the number covers the charge", "the number covers the charge: more than B", [endless]),
    ("charge at Reveal", "the charge falls at Reveal: more than B", [unpaid]),
    ("no refund at an abort", "no refund at false openings: more than B", [spoiled]),
    ("copy of mu, mu is formed", "both rules on mu: a forgery", [told_mu]),
    ("copy of mu", "the copy of mu is compared: under identifiable abort an honest signer is named", [two_texts]),
    ("mu before the reserve", "the copy of mu is tested before the reserve: a later session is refused", [burnt_text]),
    ("the reply lists true tags", "Take lists the true tags only: a session is refused", [play(gifts, "giver")]),
    ("credit by the reply", "the coordinator credits by the reply: the same", [play(gifts, "giver")]),
    ("a missing giver names the pair", "a missing giver names the pair: an honest giver is named", [play(gifts, "omit")]),
    ("an empty Take names nobody", "an empty reply to Take names nobody: honest pairs are named", [play(gifts, "lost")]),
    ("c in the label", "c in the label: masks cancel between two builds", [play(builds, "sign"), play(builds, "place")]),
    ("signs of c", "the signs of c in the label: the same", [play(builds, "sign")]),
    ("ledgers share B - P", "ledgers share B - P: a query is undone with less than twice its weight left", [short_room]),
    ("Cancel takes the token", "Cancel takes the token: an Answer or a second refund follows, more than B", [play(refill, "answer"), play(refill, "twice")]),
    ("amount at Cancel", "the amount at Cancel is formed: more than B", [play(refill, "amount")]),
    ("key and life at Cancel", "key and life at Cancel: reserves of other keys, or of another life after a return, more than B", [other_key, other_life]),
    ("key and life at Cancel", "key and life at Cancel and Drop: a second requester ends a session", [play(neighbour, "cancel"), play(neighbour, "drop")]),
    ("count at Answer", "the count at Answer: a return and a Cancel, more than B", [back]),
    ("requester at Cancel", "the requester at Cancel and Drop: a stranger ends a session", [stranger, play(stranger, 1)]),
    ("credit on the reply", "the coordinator credits a refund on the reply: a session is refused", [lost]),
    ("one credit for a token", "one credit for a token: the same", [doubled]),
    ("no credit across an Enter", "no credit across an Enter: the same", [entered]),
] + [(r, "%s: a refunded request is signed after one fall" % t, [play(undone, h)]) for r, t, h in (
    ("no Cancel on a gated key", "no Cancel on a gated key", "cancel"), ("Drop refunds nothing", "Drop refunds nothing", "none"), ("Drop takes the token", "Drop takes the token", "stay"),
    ("count at Drop", "the count at Drop", "count"), ("T - 1 tags", "T - 1 tags", "few"), ("true tags", "tags are tested", "false"), ("senders rise", "senders rise", "twice"),
    ("request in the tag", "the request in the tag", "replay"), ("direction in the tag", "sender and receiver in order", "mirror"), ("label of the tag", "a label of its own", "slow"))] + [
    ("Refund spends the claim", "Refund spends the claim: more than B", [play(again, "twice")]),
    ("amount at Refund", "the amount at Refund is formed: more than B", [play(again, "amount")]),
    ("key and life at Refund", "key and life at Refund: claims of other keys, more than B", [play(again, "key")]),
    ("a refusal keeps the claim", "a refused Refund keeps the claim: one false tag burns a reserve", [burnt])]
IDLE_A = [("mu is formed", "the rule that mu is formed, alone", [told_mu]), ("reply among the givers", "the test of Take's reply", [play(gifts, "more")]),
          ("senders in S", "senders in S", [play(undone, "outside")]), ("sender is another", "the own place among the senders", [play(undone, "own")])]
