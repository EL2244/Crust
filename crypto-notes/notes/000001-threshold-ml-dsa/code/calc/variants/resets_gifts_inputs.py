"""Flurry's rules on gifts (proofs/resets-short-keys.md, section 5): processes that take messages, and plays on the rules of Table B.

Run:  python3 resets_gifts_inputs.py   (about a minute)

Five makers, T = 3, on the reference code. The processes are in _resets_gifts_parties.py. Honest runs sign for the reference's ML-DSA verifier.
In a play the coordinator lies, gives each approval that it likes unless the play says otherwise, and resumes snapshots. Amounts are in first ledgers, B / nu_D.
A play reads messages and the pair keys of corrupt parties, and ledgers and marks only to judge. Unless it says otherwise it runs B1 with beta = 1 and lists of four, so h = 3.
A label ends with the gain. There count means more ledger than the premises allow, and the line gives the ledgers without the rule, those under it and the bound of each play.
Real: keys, shares, sessions, Enter, vouches and signatures. Ideal: G, drawn pair keys, and a store of counts that no copy reaches. No play goes on from ledgers to a share or a forgery.
"""
import sys

from _resets_gifts_parties import *

M = 4  # resumptions of one snapshot
snap = lambda site: (site[0].copy(), site[1])
honest = lambda w, j, sites=None: [s for i, s in sorted((sites or w.site).items()) if i != j and i not in w.C]


class Account:
    """What the coordinator knows of a state that can give."""
    def __init__(a, w, site, W): a.site, a.W, a.name, a.j = site, W, account(w.net, w.kid, site[0].i, site[1], W), site[0].i
def first(w, j=1): return Account(w, w.site[j], w.others(j))
def move(w, src, amt, W=None, a=0, helpers=None, p=None, rule=None, i=None, more=(), **how):
    """A witnessed gift to a new state, which takes it. Gives this state as an account."""
    i = i or src.j
    new, W = w.enter(i, p, rule), W or w.others(i)
    to = w.name(new, W)
    got = w.give(src.site, i, to, amt, a=a, entries=w.tags(honest(w, src.j) if helpers is None else helpers, src.W, src.j, src.name, a, amt, i, to, **how))
    w.take(new, W, got + list(more) or [(i, 0, bytes(32))])
    return Account(w, new, W)
def twin(src): t = copy.copy(src); t.site = snap(src.site); return t
def launder(w, src, each, times=M):
    """Resumes a snapshot of the giver. each(twin, new site, to, r) gives the entries of Take. Returns what the new states hold."""
    frozen, got = twin(src), []
    for r in range(times):
        new, W = w.enter(src.j), w.others(src.j)
        if new[1]:
            w.take(new, W, each(twin(frozen), new, w.name(new, W), r) or [(src.j, 0, bytes(32))])
            got.append(new)
    return w.ledger(*got)
def plain(w, helpers=None, a=lambda r: 0, before=lambda t, to, r: None, **how):
    def each(t, new, to, r):
        before(t, to, r)
        hs = helpers(r) if helpers else honest(w, t.j)
        return w.give(t.site, t.j, to, w.unit, a=a(r), entries=w.tags(hs, t.W, t.j, t.name, a(r), w.unit, t.j, to, **how))
    return each
SEEN = []  # (ledgers, bound) of each play since the last printed line
def more_than(x, bound=1): SEEN.append((x, bound)); return x > bound + 1e-6


# ---- lists and terms ----
def mixed_own(net):  # a snapshot under A funds new processes under B1, which count an own gift in full
    w = World(net, "A"); frozen, got = snap(w.site[1]), []
    for _ in range(M):
        new = w.enter(1, rule="B1")
        if new[1]: W = w.others(1); w.take(new, W, w.give(snap(frozen), 1, w.name(new, W), w.unit)); got.append(new)
    return more_than(w.ledger(*got))
def waiting(w, givers, witnessed=False, helpers=None):  # states of party 4 enter and wait; snapshots of the givers give to all of them in turn
    wait = [(s := w.enter(4), W := w.others(4), w.name(s, W), []) for _ in range(M)]
    for g in givers:
        frozen = twin(g)
        for r, (s, W, to, got) in enumerate(wait):
            t = twin(frozen); more = dict(a=0, entries=w.tags(helpers(g, r) if helpers else honest(w, g.j), t.W, g.j, t.name, 0, w.unit, 4, to)) if witnessed else {}
            got += w.give(t.site, 4, to, w.unit, **more)
    for s, W, to, got in wait: w.take(s, W, got or [(1, 0, bytes(32))])
    return w.ledger(*[s for s, *_ in wait])
def mixed_all(net):  # a key under B2 with beta = 2; three ledgers move to processes under B1, whose gifts to others need no witness
    w = World(net, "B2", 2); moved = []
    for j in (1, 2, 3):
        if not w.enter(j, rule="B1")[1]: return more_than(0)
        moved.append(move(w, first(w, j), w.unit, rule="B1"))
    return more_than(waiting(w, moved))
def other_verifier(net): return check_certificate(net, "B2", World(net, "A").cert())
class Mixed(World):  # the application of party 1 asks for beta = 0 and a least size of 1, and the others for 1 and 4
    def start(w, i, rule=None): return Process(w.net, i, w.disk[i], rule or w.rule, *((0, 1) if i == 1 else (1, 4)), i in w.C, i in w.counted)
def own_terms(net, how=None):  # the coordinator proposes beta = 0 and a least size of 1, and names one corrupt witness
    w = World(net, "B1", 0, 1, corrupt=(5,)) if how == "raised" else (Mixed if how == "mixed" else World)(net, corrupt=(5,), terms=terms_of(0, 1))
    w.beta, w.least = 1, 4  # raised: the key was made at the low values, and new processes ask for more; the judge reads their values, and limits() plays the old process
    if not w.made or not w.enter(1)[1]: return more_than(0)
    src = move(w, first(w), w.unit, W=w.others(1)[3:])
    return more_than(launder(w, src, plain(w, lambda r: [])))
def low_beta(net):  # B2 with beta = 2 at the applications and 0 in the terms, beside two corrupt witnesses
    w = World(net, "B2", 2, corrupt=(4, 5), terms=terms_of(0, 4))
    return more_than(w.made and launder(w, first(w), plain(w, lambda r: honest(w, 1)[r % 2:], want=3)))
def low_least(net): return more_than(short_list(net, terms=terms_of(1, 2)), 2)
def short_list(net, least=4, terms=None):  # B2: a true gift moves a ledger to a list of the two corrupt places; Lemma S (a) allows r = 2 on a list of four
    w = World(net, "B2", 1, least, corrupt=(4, 5), terms=terms)
    if not w.made or not (new := w.enter(1))[1]: return 0
    old, W = first(w), w.others(1)[2:]; to = w.name(new, W)
    if not w.take(snap(new), W, [(1, 0, bytes(32))]):
        return launder(w, old, plain(w, lambda r: honest(w, 1)[r % 2:], want=3))
    w.take(new, W, w.give(old.site, 1, to, w.unit, a=0, entries=w.tags(honest(w, 1), old.W, 1, old.name, 0, w.unit, 1, to, want=3)))
    return launder(w, Account(w, new, W), plain(w, lambda r: []))
def finish_twice(net):  # an opened state is copied, and each copy finishes on a list of new states
    w = World(net, late=(1,)); frozen, got = w.P[1].copy(), []
    for _ in range(M):
        sites = {j: w.enter(j) for j in (2, 3, 4, 5)}; p, W = frozen.copy(), w.others(1, sites)
        w.finish(1, p, W=W)
        for lst, hs in ((W, sites), (w.others(1), w.site)):
            got.append(move(w, Account(w, (p, w.first[1][1]), lst), w.unit, helpers=honest(w, 1, hs)).site)
    return more_than(w.ledger(*got))


# ---- Witness ----
def early(net):  # 2, 3 and 4 tag before their Finish, which sets no mark
    w = World(net, late=(2, 3, 4))
    return more_than(launder(w, first(w), plain(w, before=lambda t, to, r: r == 1 and [w.finish(j) for j in (2, 3, 4)]), 2))
def before_take(net):  # entered states are named, tag, take, and tag again
    w = World(net); sites = {j: w.enter(j) for j in (2, 3, 4, 5)}; src = move(w, first(w), w.unit, W=w.others(1, sites))
    burn = lambda t, to, r: r == 1 and [w.take(s, w.others(j), [(j, 0, bytes(32))]) for j, s in sites.items()]
    return more_than(launder(w, src, plain(w, lambda r: list(sites.values()), before=burn), 2))
def again(net, **world): w = World(net, **world); return more_than(launder(w, first(w), plain(w)))
def renew(net): w = World(net); lead = Lead(w); return not (lead.hand(1) and lead.hand(1))
def flood(w, j, n, approve=True): return [w.ask(s, j, w.net.rng.bytes(64), 0, 1, j, bytes(64), approve=approve) for s in honest(w, j) for _ in range(n)]
def evict(net): w = World(net); return more_than(launder(w, first(w), plain(w, before=lambda t, to, r: r and flood(w, 1, CAP))))
def fill(net): w = World(net); flood(w, 1, 2 * CAP); p, x = w.site[2]; return len(p.states[x].marks) > CAP
def fill_unasked(net): w = World(net); flood(w, 1, CAP, False); return not Lead(w).hand(1)
def reset(net, field):  # an interval whose end wraps to 0 sets the mark back
    w = World(net); a, amt = (w.unit, TOP - w.unit) if field == "amt" else (TOP - 1, 1)
    return more_than(launder(w, first(w), plain(w, before=lambda t, to, r: r and [w.ask(s, 1, t.name, a, amt, 1, to) for s in honest(w, 1)])))
def wrap(net):  # no copy: a + amt wraps, so the gap gives the amount back
    w = World(net); src = first(w)
    return more_than(w.ledger(src.site, *[move(w, src, w.unit, a=TOP - w.unit).site for _ in range(M)]))
def bought(net, how):  # no copy: h corrupt witnesses tag the wrap, on a list of the two corrupt places after a true gift, or from Finish among three makers
    w = World(net, "B1", 1, 2, corrupt=(4, 5), D=(1, 4, 5) if how == "three" else (1, 2, 3, 4, 5))
    src = first(w) if how == "three" else move(w, first(w), w.unit, W=w.others(1)[2:])
    return more_than(w.ledger(src.site, *[move(w, src, w.unit, a=TOP - w.unit, helpers=[]).site for _ in range(M)]))
def own_witness(net):  # the list holds the old state of the giver, in the same process, so one snapshot copies both
    w = World(net, corrupt=(5,)); old = w.site[1]; W = [(1, old[1])] + w.others(1)[1:]
    src = move(w, first(w), w.unit, W=W, p=old[0])
    each = lambda t, new, to, r: w.give(t.site, 1, to, w.unit, a=0, entries=w.tags([(t.site[0], old[1]), w.site[3 + r]], W, 1, t.name, 0, w.unit, 1, to))
    return more_than(launder(w, src, each, 2))
def stranger(net):
    w = World(net); src = first(w)
    for s in honest(w, 1): w.ask(s, 1, src.name, 1 << 62, w.unit, 1, bytes(64), by="stranger")
    return not Lead(w).hand(1)
def rolled(net, counted=(2, 3, 4, 5)):  # the witnesses are resumed from snapshots too
    w = World(net, counted=counted); frozen = [snap(s) for s in honest(w, 1)]
    return launder(w, first(w), plain(w, lambda r: [snap(s) for s in frozen]))
def halted(net): net.halts = True; return more_than(rolled(net))  # each resumed witness is halted once its tag has left
def inside(net):  # snapshots of the witnesses are taken inside their first step, and are sent other requests
    w = World(net, counted=(2, 3, 4, 5)); net.paused = {}
    return more_than(launder(w, first(w), plain(w, lambda r: [(p.copy(), x) for (_, x), p in list(net.paused.items())] if r else honest(w, 1))))
def outsider(net):  # tags for a giver outside D
    w = World(net, D=(1, 2, 3, 4), least=3); src = first(w)
    return more_than(launder(w, src, plain(w, before=lambda t, to, r: [w.ask(s, 5, t.name, 0, w.unit, 1, to) for s in honest(w, 1)])))
def zero(net):
    w = World(net)
    return more_than(launder(w, first(w), plain(w, before=lambda t, to, r: [w.ask(s, 1, t.name, 0, 0, 1, to) for s in honest(w, 1)])))


# ---- the tag of a witness ----
def field(net, name):  # tags on other values of one field are offered for the gift
    w = World(net); kept = {}
    if name == "kid": other = dict(w.site); w.make(w.terms)
    def each(t, new, to, r):
        ask = dict(acct=t.name, a=0, amt=w.unit, i=1, to=to); use = dict(ask); sites = honest(w, 1)
        if name == "life": sites = [w.enter(j) for j in (2, 3, 4)]
        if name == "kid" and r: sites = honest(w, 1, other)
        if name == "acct": ask["acct"] = net.rng.bytes(64)
        if name == "a": ask["a"] = r * w.unit
        if name == "amt": ask.update(a=r, amt=1); use.update(a=r, amt=w.unit - r)
        if name == "i": ask["i"] = 2
        got = w.tags(sites, [], 1, **ask) if name != "to" or not kept else kept["tags"]
        kept["tags"] = got
        return w.give(t.site, 1, to, use["amt"], a=use["a"], entries=got)
    return more_than(launder(w, first(w), each))


# ---- Give ----
def omit(net): w = World(net); return more_than(launder(w, first(w), lambda t, new, to, r: w.give(t.site, 1, to, w.unit)))
def told_h(net):
    w = World(net, corrupt=(5,))
    return more_than(launder(w, first(w), lambda t, new, to, r: w.give(t.site, 1, to, w.unit, a=0, h=1, entries=w.tags([], t.W, 1, t.name, 0, w.unit, 1, to))))
def few(net): w = World(net); return more_than(launder(w, first(w), lambda t, new, to, r: w.give(t.site, 1, to, w.unit, a=0, entries=[])))
def thrice(net):
    w = World(net, corrupt=(5,))
    return more_than(launder(w, first(w), lambda t, new, to, r: w.give(t.site, 1, to, w.unit, a=0, entries=3 * w.tags([], t.W, 1, t.name, 0, w.unit, 1, to))))
def unnamed(net): w = World(net); return more_than(launder(w, first(w), plain(w, lambda r: [w.enter(j) for j in (2, 3, 4)], lives=True)))
def old_gift(net):  # no copy: the first of two gifts is asked again on its stored tags
    w = World(net); src, x, new = first(w), w.unit // 4, w.enter(1); to = w.name(new, w.others(1))
    tags = w.tags(honest(w, 1), src.W, 1, src.name, 0, x, 1, to)
    w.take(new, w.others(1), w.give(src.site, 1, to, x, a=0, entries=tags)); two = move(w, src, x, a=x)
    w.give(src.site, 1, to, x, a=0, entries=tags)
    return more_than(w.ledger(src.site, new, two.site))
def higher(net): w = World(net); return more_than(launder(w, first(w), plain(w, a=lambda r: r * w.unit)))
def free_gap(net):  # one version gives the lower half, another the upper half and then more
    w = World(net); src, x = first(w), w.unit // 2; t = twin(src)
    return more_than(w.ledger(move(w, src, x).site, move(w, t, x, a=x).site, move(w, t, x, a=2 * x).site))
def search(net):  # random versions of one giver, new and stored gifts, approved or not, beside one corrupt witness; gives the verdict and the number of Gives that passed
    w = World(net, corrupt=(5,)); src, end, old, passed, pick = first(w), 0, [], 0, lambda xs: xs[net.rng.integers(len(xs))]
    versions = [(src.site, 0, 0)]  # each with given and the highest end on its chain, as the coordinator reads them off the replies
    for _ in range(80):
        v, given, top = pick(versions[-6:]); v = snap(v)
        if not old or net.rng.integers(2):
            new, a, amt = w.enter(1), pick([given, end]), w.unit // pick([8, 16, 32]); to = w.name(new, src.W)
            tags = w.tags([pick(honest(w, 1)) for _ in range(3)], src.W, 1, src.name, a, amt, 1, to)
            old.append((new, to, a, amt, tags)); end = max(end, a + amt) if len(tags) > 1 else end
        new, to, a, amt, tags = pick(old[-3:])
        if got := w.give(v, 1, to, amt, bool(net.rng.integers(4)), a=a, entries=tags): w.take(new, src.W, got); given, top, passed = a + amt, max(top, a + amt), passed + 1
        versions.append((v, given, top))
    highest = max(top for *_, top in versions)
    trunk = max(w.ledger(v) for v, _, top in versions if top == highest)  # the richest version whose chain passed the gift with the highest end
    return more_than(trunk + w.ledger(*[o[0] for o in old])), passed
def two_halves(net):
    w = World(net); lead, src = Lead(w), w.site[1]
    return not all(lead.gift(src, lead.invite(1), w.unit // 2) for _ in range(2))
def refusals(net, rule="B1", parties=(1,), times=M):  # a resumed snapshot is sent the old gifts while its application refuses them
    w = World(net, rule)
    def each(t, new, to, r):
        for a, to0, tags in old: w.give(t.site, t.j, to0, w.unit, False, a=a, entries=tags)
        old.append((r * w.unit, to, w.tags(honest(w, t.j), t.W, t.j, t.name, r * w.unit, w.unit, t.j, to)))
        return w.give(t.site, t.j, to, w.unit, a=r * w.unit, entries=old[-1][2])
    got = 0
    for j in parties: old = []; got += launder(w, first(w, j), each, times)
    return got
def refused(net): return more_than(refusals(net))


# ---- Take ----
def take_twice(net):  # an entered state is copied before Take, and each copy takes the same gift on a list of new states
    w = World(net); src, new, got = first(w), w.enter(1), []
    lists = [{j: w.enter(j) for j in (2, 3, 4, 5)} for _ in range(M)]; to = w.name(new, w.others(1, lists[0]))
    gift = w.give(src.site, 1, to, w.unit, a=0, entries=w.tags(honest(w, 1), src.W, 1, src.name, 0, w.unit, 1, to))
    for sites in lists:
        t, W = snap(new), w.others(1, sites); w.take(t, W, gift)
        got.append(move(w, Account(w, t, W), w.unit, helpers=list(sites.values())).site)
    return more_than(w.ledger(*got))
def same_gift(net):  # no copy: several new states take one gift on one list
    w = World(net); src, W, news = first(w), w.others(1), [w.enter(1) for _ in range(M)]; to = w.name(news[0], W)
    gift = w.give(src.site, 1, to, w.unit, a=0, entries=w.tags(honest(w, 1), src.W, 1, src.name, 0, w.unit, 1, to))
    for s in news: w.take(s, W, gift)
    return more_than(w.ledger(*news))
def second_take(net, rule):  # no copy: three givers give half a ledger each, Take is sent M times, and givers and taker hold more than the givers had
    w = World(net, rule); new, W = w.enter(1), w.others(1); to = w.name(new, W)
    gifts = sum((w.give(w.site[j], 1, to, w.unit // 2) for j in (2, 3, 4)), [])
    for _ in range(M): w.take(new, W, gifts)
    return more_than(w.ledger(new, *[w.site[j] for j in (2, 3, 4)]), 3)
def in_full(net): w = World(net, "A"); return more_than(launder(w, first(w), lambda t, new, to, r: w.give(t.site, 1, to, w.unit)))
def odd_list(net, how):  # a corrupt place four times, or two corrupt parties that are no makers
    w = World(net, corrupt=(5,)) if how == "repeat" else World(net, "B1", 1, 2, corrupt=(4, 5), D=(1, 2, 3))
    W = [(5, bytes([k]) * 64) for k in range(4)] if how == "repeat" else [(4, bytes(64)), (5, bytes(64))]
    src = move(w, first(w), w.unit, W=W)
    pick = lambda es: list({e[0]: e for e in es}.values())
    return more_than(launder(w, src, lambda t, new, to, r: w.give(t.site, 1, to, w.unit, a=0, entries=pick(w.tags(honest(w, 1), W, 1, t.name, 0, w.unit, 1, to)))))
def reflect(net):  # the lives of W name a state of the giver's own party
    w = World(net); old = w.site[1]; src = move(w, first(w), w.unit, W=[(j, old[1]) for j in (2, 3, 4, 5)], p=old[0])
    each = lambda t, new, to, r: w.give(t.site, 1, to, w.unit, a=0, entries=[(j, x) for j in (2, 3, 4, 5) if (x := w.ask((t.site[0], old[1]), j, t.name, 0, w.unit, 1, to))])
    return more_than(launder(w, src, each))
def four_makers(net): w = World(net, D=(1, 2, 3, 4)); old = w.site[1]; Lead(w).hand(1); return w.ledger(*{old[1]: old, w.site[1][1]: w.site[1]}.values()) < 1
def one_down(net): w = World(net); lead = Lead(w); lead.where.pop(w.site[2][1]); return not lead.hand(1)
def all_hand(net): return Lead(World(net)).hand_all() < 5


# ---- the honest coordinator ----
def lost_give(net): w = World(net); lead = Lead(w); x = w.unit // 4; lead.gift(w.site[1], lead.invite(1), x, lost=True); return not lead.gift(w.site[1], lead.invite(1), x)
def high_copy(net):  # a gift was tagged and lost, and the next one leaves nothing
    w = World(net); lead, x = Lead(w), w.unit // 2; lead.gift(w.site[1], lead.invite(1), x, lost=True); lead.gift(w.site[1], lead.invite(1), w.unit - x)
    return lead.sign((1, 2, 3)) is False
def open_gap(net): w = World(net); lead = Lead(w); lead.gift(w.site[1], lead.invite(1), w.unit // 4, lost=True); return not lead.hand(1)  # tags were asked for, and Give was never sent
def dead_list(net): lead = Lead(World(net)); lead.hand_all(); return not lead.hand(1)
def moved_list(net):  # party 2 hands over between the gift to the new state of 1 and its Take
    w = World(net); lead = Lead(w); new = lead.invite(1); lead.gift(w.site[1], new, w.unit); lead.hand(2); lead.take(new)
    return w.ledger(new) < 1
def one_false(net): return not Lead(World(net, corrupt=(2,))).hand(1, false=(2,))
def two_false(net): lead = Lead(World(net, corrupt=(2, 3))); lead.hand(1, false=(2, 3)); return 1 in lead.named


play = lambda f, *a, **k: lambda net: f(net, *a, **k)
TABLE = [
    ("rule in lid", "the rule in lid: states under two rules share a key, or a verifier for B2 takes a key made under A", [mixed_own, mixed_all, other_verifier]),
    ("values at Open", "the test on beta and the least size at Open: one application asks for less, count", [play(own_terms, "mixed")]),
    ("values at Enter", "the test at Enter: new processes ask for more than the terms hold, count at their values", [play(own_terms, "raised")]),
    ("values at Open, values at Enter", "both tests on beta and the least size: the terms lower both, beta, or the least size, count", [own_terms, low_beta, low_least]),
    ("W at Finish", "W formed at Finish: copies of an opened state get accounts of their own, count", [finish_twice]),
    ("requester at Witness", "the requester at Witness: a stranger raises the marks, stall", [stranger]),
    ("finished or entered", "finished or entered: Finish clears marks, count", [early]),
    ("j is not w, W leaves out i", "both tests on the own place: one snapshot copies giver and witness, count", [own_witness]),
    ("amt range at Witness", "the range of amt at Witness: a mark wraps, count", [play(reset, "amt")]),
    ("a range at Witness", "the range of a at Witness: a mark wraps, count", [play(reset, "a")]),
    ("a range at Witness, a range at Give", "both ranges of a: free gifts with no copy, count", [wrap]),
    ("a reaches the mark", "a reaches the mark: count", [again, play(again, rule="B2", beta=2)]),
    ("mark rises", "the mark rises: count", [again]),
    ("mark names no taker", "the mark names no taker: count", [again]),
    ("mark names the account", "the mark names the account: a second handover is refused, stall", [renew]),
    ("approval at Witness", "the approval at Witness: the requester fills the cap with made-up accounts, stall", [fill_unasked]),
    ("cap on marks", "the cap on marks: memory", [fill]),
    ("no mark is dropped", "no mark is dropped: made-up accounts push out a mark, count", [evict]),
    ("count at Witness", "the count of the host at Witness, where the giver's host keeps none: witnesses are set back unseen, count", [lambda net: more_than(rolled(net))]),
    ("count is raised last, request in memory first", "the count is raised last, and the request is whole in memory first (Table C), where the giver's host keeps no count: a snapshot inside the step tags again, count", [inside]),
    ("count before the tag leaves", "the count is raised before the tag leaves, where the giver's host keeps no count: each resumed witness is halted once its tag has left, count", [halted]),
] + [(f + " in the tag", "%s in the tag of a witness: count" % f, [play(field, f)]) for f in ("life", "acct", "a", "amt", "to")] + [
    ("places in the tag", "both places in the tag of a witness: a state of the giver's party tags for all places, count", [reflect]),
    ("W within D", "W within D: two corrupt places that are no makers make a list, count", [play(odd_list, "outside")]),
    ("W is filled up", "the coordinator fills W up to the least size: a handover beside a crash, stall", [one_down]),
    ("no gift to a short list", "the coordinator asks for no gift to a short list: four makers at least size 4 lose a ledger", [four_makers]),
    ("the rule asks for witnesses", "the rule asks for witnesses: the request omits them, count", [omit, lambda net: more_than(waiting(w := World(net, "B2", 2), [first(w, j) for j in (1, 2, 3)]))]),
    ("h formed", "h formed: the request names 1, count", [told_h]),
    ("h true tags", "h true tags: count", [few]),
    ("given to a", "given <= a: an old gift again raises the ledger with no copy, count", [old_gift]),
    ("a range at Give", "the range of a at Give: free gifts on the tags of h corrupt witnesses, with no copy, count", [play(bought, "list"), play(bought, "three")]),
    ("ledger covers the gap", "the ledger covers the gap: count", [higher]),
    ("gap charged", "the gap is charged: count", [free_gap]),
    ("given raised", "given is raised: the second half of a ledger cannot go, stall", [two_halves]),
    ("a refused Give changes nothing", "a refused Give changes nothing: count", [refused]),
    ("entries rise", "entries rise: one corrupt tag three times, count", [thrice]),
    ("lives from W", "lives from W: new processes serve as witnesses, count", [unnamed]),
    ("least size", "the least size: two corrupt places make a list, count above r = 2", [lambda net: more_than(short_list(net), 2)]),
    ("gift names the account", "gifts name the account: copies of a taker get accounts of their own, count", [take_twice]),
    ("W in the account", "W in the account: the same, count", [take_twice]),
    ("life in the account", "inv in the account: several new states take one gift with no copy, count", [same_gift]),
    ("Take once", "one Take: count", [play(second_take, "A"), play(second_take, "B1")]),
    ("line 3 of A", "line 3 of A: an own gift counts in full, count", [in_full]),
    ("Take keeps marks", "Take keeps marks: count", [before_take]),
    ("no erasure for budget", "no erasure for budget: later givers lack witnesses, stall", [all_hand]),
    ("W names live states", "the coordinator names live states: stall", [dead_list]),
    ("Take repeats W", "the coordinator repeats W at Take: a ledger is lost, stall", [moved_list]),
    ("highest end", "the coordinator asks from the highest end: stall", [lost_give]),
    ("amt leaves the gap", "the coordinator asks for its copy less the gap: a handover is refused, stall", [open_gap]),
    ("all tags go on", "the coordinator passes all tags on: one false tag stops a gift, stall", [one_false]),
    ("a refused Give names nobody", "a refused Give names nobody: false name", [two_false]),
    ("copy lowered by the gap", "the coordinator lowers its copy by the gap: a session is refused, stall", [high_copy])]
IDLE = [("j in D", "j in D at Witness", [outsider]), ("j is not w", "j != w alone", [own_witness]), ("W leaves out i", "the own place at Take alone", [own_witness]),
        ("amt from 1", "amt of 1 or more", [zero]),
        ("count at Witness", "the count at Witness, where the giver's host keeps the count", [lambda net: more_than(rolled(net, (1, 2, 3, 4, 5)))]),
        ("count is raised last", "the count raised last alone", [inside]), ("request in memory first", "the request whole in memory first alone", [inside]),
        ("count before the tag leaves", "the count raised before the tag leaves, where no witness is halted", [lambda net: more_than(rolled(net))]),
        ("W rises", "rising places in W", [play(odd_list, "repeat")])] + [
        (f + " in the tag", "%s in the tag of a witness" % f, [play(field, f)]) for f in ("kid", "i")]


def runs(rule, beta=1, gated=0):
    def run(net):
        w = World(net, rule, beta, gated=gated); lead = Lead(w); ok = [check_certificate(net, rule, w.cert()), lead.sign((1, 2, 3)), lead.sign((1, 2, 3, 4, 5))]
        def refill(i, givers):
            new = lead.invite(i); done = [lead.gift(w.site[j], new, w.unit // 8) for j in givers]
            return all(done) and lead.take(new)
        ok.append(refill(1, (1, 2, 3, 4, 5)) if rule == "A" else lead.hand(1))  # a planned restart of party 1
        ok.append(lead.sign((1, 2, 4)))
        if rule != "A": ok += [lead.hand_all() == 5, lead.sign((3, 4, 5))]
        lead.end_process(w.site[2][0])  # party 2 crashes
        if rule != "B2" or beta == 1: ok += [refill(2, (1, 3, 4, 5)), lead.sign((2, 3, 5))]
        print("%s, beta = %d%s: %d of %d steps pass, signatures among them; refusals: %s" % (rule, beta, ", gated" * gated, sum(map(bool, ok)), len(ok), sorted({r for _, _, r in net.refused}) or "none"), flush=True)
        return all(ok) and not net.refused
    return run


def limits():
    """Limits under all rules. The first ten lines give ledgers, from M resumptions unless a play says otherwise, in plays outside the premises of Lemma S and in controls inside them. The next counts signatures. The last four are stalls and their controls, as a flag or a count of gifts or handovers."""
    def three_bad(rule, beta=1):  # two corrupt givers and a snapshot of 1 refill party 2
        w = World(Net(1), rule, beta, corrupt=(4, 5)); src, got = first(w), []
        for r in range(M):
            t, new, W = twin(src), w.enter(2), w.others(2); to = w.name(new, W)
            more = dict(a=0, entries=w.tags(honest(w, 1)[r % 2:], t.W, 1, t.name, 0, w.unit, 2, to, want=(4 + beta) // 2 + 1)) if rule == "B2" else {}
            w.take(new, W, w.give(t.site, 2, to, w.unit, **more) + [(c, 1 << 55, F.gift(w.known(c, 2), w.kid, c, 2, to, 1 << 55)) for c in w.C]); got.append(new)
        return w.ledger(*got)
    def turns(rule, beta=1): w = World(Net(2), rule, beta); return waiting(w, [first(w, j) for j in (1, 2, 3)], rule == "B2")
    def signing(w, rows): return w.ledger(*sum(rows, [])), sum(any(w.sign((1, 2, 3), sites={s[0].i: s for s in row}) for _ in range(3)) for row in rows)
    def sets(rule):  # states of 1, 2, 3 wait, and under B1 states of 4 that pass a ledger on to them; snapshots of 1, 2, 3 give in turn; no taker is copied
        w = World(Net(11), rule); four = () if rule == "A" else (4, 4, 4)
        wait = [[(s := w.enter(i), W := w.others(i), w.name(s, W), []) for i in (1, 2, 3) + four] for _ in range(M)]
        for j in (1, 2, 3):
            frozen = snap(w.site[j])
            for s, W, to, got in sum(wait, []):
                if not four or s[0].i != j: got += w.give(snap(frozen), s[0].i, to, w.unit)
        for row in wait:
            for (s, W, to, got), (s4, W4, _, got4) in zip(row, row[3:]): w.take(s4, W4, got4); got += w.give(s4, s[0].i, to, w.unit)
            for s, W, to, got in row[:3]: w.take(s, W, got)
        return signing(w, [[s for s, *_ in row[:3]] for row in wait])
    def stored(n, corrupt=(), givers=(1,)):  # B2, h = 3: snapshots of n witnesses in turn tag M own gifts, the tags are kept, and then a snapshot of the giver gives
        w = World(Net(3), "B2", corrupt=corrupt); need, filled = 3 - len(corrupt) - n, []
        for j in givers:
            src, news = first(w, j), [w.enter(j) for _ in range(M)]; tos = [w.name(s, src.W) for s in news]
            tags = [w.tags([], src.W, j, src.name, 0, w.unit, j, to) for to in tos]
            for k, s in enumerate(honest(w, j)):
                frozen = snap(s)
                for r, to in enumerate(tos):
                    if k < n or need > 0 and r == (k - n) // need: tags[r] += w.tags([snap(frozen) if k < n else s], [], j, src.name, 0, w.unit, j, to)
            for s, to, t in zip(news, tos, tags): w.take(s, src.W, w.give(snap(src.site), j, to, w.unit, a=0, entries=sorted(t)) or [(j, 0, bytes(32))])
            filled.append(news)
        return w.ledger(*news) if len(givers) == 1 else signing(w, [list(row) for row in zip(*filled)])
    def levels():  # B1, h = 3, two corrupt witnesses, so r = 2: each funded account is copied in its turn and resumed twice
        w = World(Net(12), corrupt=(4, 5)); now, out = [first(w)], []
        for _ in range(3):
            now = [move(w, twin(src), w.unit, helpers=[s]) for src in now for s in honest(w, 1)]
            out.append(w.ledger(*[a.site for a in now]))
        return out
    def low_key(old):  # the moves of own_terms("raised"), with each Enter in the old process of party 1, which keeps the low values, or in a new one
        w = World(Net(10), "B1", 0, 1, corrupt=(5,)); w.beta, w.least = 1, 4; p = w.P[1] if old else None
        if not w.enter(1, p)[1]: return 0
        src, each, got = move(w, first(w), w.unit, W=w.others(1)[3:], p=p), plain(w, lambda r: []), []
        frozen = twin(src)
        for r in range(M):
            new, W = w.enter(1, p), w.others(1)
            w.take(new, W, each(twin(frozen), new, w.name(new, W), r) or [(1, 0, bytes(32))]); got.append(new)
        return w.ledger(*got)
    def beside(resume):  # B2, h = 4, f = T - 1: a state that holds the reserve of one session signs beside the two corrupt parties
        w = World(Net(13), "B2", 2, corrupt=(4, 5)); small = move(w, first(w), F.reserve(1))
        return sum(w.sign((1, 4, 5), b(r), w.site | {1: snap(small.site) if resume else small.site}) for r in range(M))
    def frozen():
        w = World(Net(4)); src = first(w)
        for s in honest(w, 1): w.ask(s, 1, src.name, 1 << 62, w.unit, 1, bytes(64))
        return int(not Lead(w).hand(1))
    def crash(beta):
        w = World(Net(5), "B2", beta); lead = Lead(w); lead.where.pop(w.site[2][1]); new = lead.invite(2)
        return sum(lead.gift(w.site[j], new, w.unit // 8) for j in (1, 3, 4, 5))
    def planned(renewals): lead = Lead(World(Net(8), "B2", 2)); lead.hand(1, renewals); return lead.hand_all()
    def spoiled(renewals): lead = Lead(World(Net(9), "B2", 2, corrupt=(5,))); lead.hand(1, renewals); return int(bool(lead.sign((2, 3, 4))))
    return [("two corrupt givers and a snapshot refill party 2 under A; B1; B2 at h = 3; at h = 4", [three_bad("A"), three_bad("B1"), three_bad("B2"), three_bad("B2", 2)], [M, M, 2, 1]),
            ("three snapshots in turn give to waiting states under A; B1; B2 at h = 3; at h = 4", [turns("A"), turns("B1"), turns("B2"), turns("B2", 2)], [M, M, 1, 1]),
            ("the same fills sets of new states of 1, 2, 3 (ledgers; sets that sign) under A; under B1", [*sets("A"), *sets("B1")], [3 * M, M, 3 * M, M]),
            ("B2 at h = 3: snapshots of one; two; three witnesses in turn, then of the giver", [stored(1), stored(2), stored(3)], [1, 2, M]),
            ("the same beside one corrupt witness: snapshots of one; two witnesses", [stored(1, (5,)), stored(2, (5,))], [2, M]),
            ("B2 at h = 3, nobody corrupt, givers 1, 2, 3 in turn (ledgers; sets that sign): with snapshots of three witnesses each; of none", [*stored(3, (), (1, 2, 3)), *stored(0, (), (1, 2, 3))], [3 * M, M, 3, 1]),
            ("B1 at h = 3 beside two corrupt witnesses: each funded account is copied in its turn, at three levels", levels(), [2, 4, 8]),
            ("B1: giver and witnesses are resumed together, on hosts with no count", [rolled(Net(6), ())], [M]),
            ("B2 with a least size of 2; of 4, beside two corrupt places", [short_list(Net(7), 2), short_list(Net(7))], [M, 2]),
            ("B1 on a key made at beta = 0 and a least size of 1, beside one corrupt witness: states enter in an old process; in new ones that ask for more", [low_key(True), low_key(False)], [M, 0]),
            ("B2 at h = 4 beside two corrupt parties: signatures of a state with the reserve of one session, resumed from a snapshot; with no copy", [beside(True), beside(False)], [M, 1]),
            ("the requester stops an account by one approved tag at each witness", [frozen()], [1]),
            ("B2: gifts of four that pass after a crash at h = 3; at h = 4", [crash(1), crash(2)], [4, 0]),
            ("B2 at h = 4: handovers of five that pass after a planned restart, with renewals; with none", [planned({}), planned(None)], [5, 1]),
            ("B2 at h = 4: the honest coordinator gets a signature of three honest parties after renewals with one false witness, which empty its copies; with no renewal", [spoiled(dict(false=(5,))), spoiled(None)], [0, 1])]


good = []
def check(text, ok):
    k, show = len(SEEN) // 2, lambda xs: ", ".join("%.3g" % x for x in xs)  # controls() runs the plays of a row under all rules first
    if k: text += "; ledgers %s against %s, bound %s" % (show(x for x, _ in SEEN[k:]), show(x for x, _ in SEEN[:k]), show(y for _, y in SEEN[:k]))
    print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok); SEEN.clear()
if __name__ == "__main__":
    controls(check, TABLE, IDLE, [runs("printed"), runs("A"), runs("B1"), runs("B2"), runs("B2", 2), runs("B2", 1, 1)])
    over, passed = zip(*[map(sum, zip(*[search(Net(k, drop)) for k in range(12)])) for drop in ((), ("gap charged",), ("a reaches the mark",), ("a refused Give changes nothing",), ("given to a",))])
    SEEN.clear()
    check("random schedules of one copied giver under B1 pass its ledger in %d of 12 under all rules (%d Gives passed), %d with no charge for the gap, %d with no test of marks, %d with given raised in line 0, and %d with no test of given, which this search is too weak to use"
          % (over[0], passed[0], *over[1:]), over[0] == 0 and all(over[1:4]))
    many = [refusals(Net(0, drop), rule, (1, 2, 3), 20) for drop in (("a refused Give changes nothing",), ()) for rule in ("B1", "B2")]
    check("given raised in line 0: 20 resumptions for each of three parties fund %.0f ledgers under B1 and %.0f under B2, against %.0f and %.0f under the rule" % tuple(many), [round(x, 6) for x in many] == [60, 60, 3, 3])
    for text, got, want in limits(): check("limit, under all rules: %s: %s" % (text, "; ".join("%.0f" % x for x in got)), [round(x, 6) for x in got] == want)
    print("%d plays in %d rows that work, on %d rules, and %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), len({x for r in TABLE for x in r[0].split(", ")}), len(IDLE)))
    sys.exit(0 if all(good) else 1)
