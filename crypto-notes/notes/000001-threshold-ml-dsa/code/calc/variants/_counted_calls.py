"""Plays on Table C for glaze_counted_toy.py."""
from _counted_pools import *


def ready(net, T, t=1, wide=True, **more):
    g = Group(net, [WIDE[T] if wide else LATE[T]])
    L = Lead(g, g.set(t), **more)
    L.pool()
    return g, L


def forged(net, T, how):
    g, L = ready(net, T)
    if how == "set":
        L.signs(S=g.set(2))
        return g.seen.signed > 0
    L.signs(**{"none": dict(approve=False), "mu": dict(mu=bytes(64)), "key": dict(key=b"another key")}[how])
    return g.broke("message")


def stock_forged(net, how):
    """Full size, at 4 of 7 with three cheaters. True if the stock verifier accepts a signature on a message that the honest signer did not approve."""
    g = Group(net, [8], real=True)
    L, mu = Lead(g, g.set(1), B=4), ML.message_hash(g.pub[0], b"", b"forged")
    for b in range(L.B) if L.pool() else ():
        if (L.proved(b, b"forged", approve=False) if how == "none" else L.proved(b, b"m", mu=mu)) and L.answer(b):
            x = L.blocks[b]
            if net.ar.combine(g.pub, x["picks"][x["k"]], x["z"].values(), b"forged"):
                return mu not in g.seen.approved


def state(net, T, how):
    """A step on a block in another state."""
    g, L = ready(net, T)
    for b in range(L.B):
        if how == "committed" and L.sign(b):
            L.sign(b, b"other")
        elif how == "fresh" and L.proved(b):
            L.commit(b) and L.proved(b)
        elif how == "bound" and L.scored(b):
            L.score(b)
        elif how == "scored" and L.proved(b):
            L.prove(b, L.blocks[b]["k"])
        elif how == "proved" and L.proved(b):
            L.each("drop", head=L.head, b=b), L.answer(b)
    return g.broke("key") and net.fixes() > 0 if how == "committed" else g.broke("closed" if how == "proved" else "twice")


def waits(net, T, how):
    """Two blocks wait on one lane."""
    g, L = ready(net, T, 2)
    if how == "cycle":
        x, y, bad = *L.good, [j for j in range(T) if j not in L.good]
        L.commit(0), L.commit(2)
        for b, p, q in ((2, x, y), (0, y, x)):
            L.reveal(b, b"m", [p] + bad), L.steer(b), L.score(b, [p] + bad)
            z = L.blocks[b]
            k = next(k for k in range(L.r["K"]) if z["picks"][k])
            z["o"][q] = [(net.ar.level - sum(v[k] for v in z["o"].values())) % P] * L.r["K"]
            L.prove(b, k, [p] + bad, pads=z["pads"]) and L.answer(b, [p])
        L.reveal(0, b"m", [x]), L.reveal(2, b"m", [y])
    else:
        L.commit(0), L.commit(2)
        L.scored(0) if how == "scored" else L.reveal(0, b"m")
        L.reveal(2, b"m", **dict(lane=1) if how == "lane" else {})
    return g.broke("lanes")


def chosen(net, T, how):
    """The coordinator changes the sum, a pad or the challenge after the honest pad has opened, or leaves the honest image out."""
    g, L = ready(net, T)
    for b in range(L.B):
        L.commit(b)
        x, more = L.blocks[b], {}
        if how == "own":
            x["cms"][0] = net.h("pad", L.sid, L.S[0], b, ZERO)
            x["cells"][0] = [net.pads(L.sid, L.S[0], b, ZERO, k) for k in range(L.r["K"])]
            L.bind(b)
        L.reveal(b, b"m")
        seeds = [ZERO if (how, j) in (("own", 0), ("seed", T - 1)) else x["seeds"][j] for j in range(T)]
        if how in ("sum", "root"):
            x["sums"] = [(v + 1) % 2048 for v in x["sums"]]
            x["path"] = x["path"] if how == "sum" else [H("sum", L.sid, b, k, v) for k, v in enumerate(x["sums"])]
        L.steer(b, seeds)
        if how == "pick":
            x["cts"] = x["cts"][::-1]
        L.score(b)
        if (k := L.find(b)) is not None and L.prove(b, k, pads=x["pads"]):
            L.answer(b)
    return g.broke("pick")


def untested(net, T, how):
    """A release of an attempt whose true total misses the window."""
    g = Group(net, [WIDE[T]])
    L, at = Lead(g, g.set(1)), {}
    if how == "leaf":  # both leaves of a block name its first attempt, so the cheater has two directions for it
        L.who[-1].lie["leaves"] = at
    L.pool()
    liar = {"own": 0, "last": 1}.get(how, T - 1)
    for b in range(L.B):
        if not L.scored(b) or (k := 0 if how == "leaf" else L.find(b, False)) is None or not L.blocks[b]["picks"][k]:
            continue
        x = L.blocks[b]
        scores = [x["o"][j][k] for j in range(T)]
        if how == "leaf":
            p = L.who[-1].pools[L.head]
            at[b], o = 1, (p["E"][2 * b] + net.ar.score(0, (p["way"][2 * b + 1], p["toss"], 2 * b), x["cts"][0])) % P
            scores[-1] = p["blocks"][b]["o"][0] = o
        elif how != "window":
            scores[liar] = (scores[liar] + net.ar.level - sum(scores)) % P
        L.prove(b, k, scores=scores) and L.answer(b)
    return g.broke("window")


def charged(net, T, how):
    g, L = ready(net, T, wide=False)
    if how == "stale":
        for b in range(0, L.B, 2):
            [L.answer(x) for x in [x for x in (b, b + 1) if L.proved(x)]]
    elif how == "sent":  # each call names the challenge, among 200, that keeps the largest sum of the charges lowest
        paid, price = 0, {ct: charge(ball(ct)) for ct in (flow(48, n) for n in range(200))}
        for b in (b for b in range(L.B) if L.proved(b)):
            ct = min(price, key=lambda x: (paid + price[x]).max())
            paid = paid + price[ct]
            L.answer(b, ct=ct)
    else:
        L.signs()
    return g.broke("ledger")


def unmasked(net, T):
    """One of two honest signers answers on several blocks."""
    g, L = ready(net, T, 2)
    [L.answer(b, L.good[:1]) for b in range(L.B) if L.proved(b)]
    return g.broke("key")


def table_c(both):
    more = lambda *a: both(*a) * 3
    return (("approval", "the message is approved: a release on a message with no approval", both(forged, "none")),
            ("approval", "the same at full size: the stock verifier accepts a forgery", [lambda n: stock_forged(n, "none")]),
            ("own digest", "a signer forms the digest: a release on another digest", both(forged, "mu")),
            ("own digest", "the same at full size: the stock verifier accepts a forgery", [lambda n: stock_forged(n, "mu")]),
            ("approval fits", "an approval names key and set: a word for another key or set signs", both(forged, "key") + both(forged, "set")),
            ("fresh", "Commit takes a fresh block: two proofs on one block", both(state, "fresh")), ("committed", "Reveal takes a committed block: two responses on one nonce fix the key", both(state, "committed")),
            ("bound", "Score takes a bound block: two scores", both(state, "bound")), ("scored", "Prove takes a scored block: two proofs", both(state, "scored")),
            ("proved", "Answer takes a proved block: a release after a drop", both(state, "proved")),
            ("lane drop", "a binding drops the other block of its lane: two blocks wait", both(waits, "bound")),
            ("all states", "it drops scored and proved blocks too: the same", both(waits, "scored")), ("lane of the block", "the lane follows from the block: the same", both(waits, "lane")),
            ("seeds, proofs", "seeds and proofs are tested: the same, by the cycle of Lemma B1", both(waits, "cycle")),
            ("seeds", "the seeds give the commitments: a release off the pick", both(chosen, "seed")), ("sum in tree", "the sum stands in the tree: the same", both(chosen, "sum")),
            ("bound digest", "both give the bound digest: the same", both(chosen, "root")), ("own seed", "the own seed stands: the same", both(chosen, "own")),
            ("steer again", "the party steers again: the same", both(chosen, "pick")),
            ("window", "the scores sum into the window: a release outside it", more(untested, "window")), ("own score", "the own score stands: the same", more(untested, "own")),
            ("proofs", "each proof holds: the same", more(untested, "any")), ("all proofs", "all T - 1 proofs are checked: the same", more(untested, "last")),
            ("own statement", "the statement is formed: the same", more(untested, "any")), ("leaf place", "the leaf stands at its place: the same", more(untested, "leaf") * 3),
            ("ledger", "the ledger is tested: it passes its bound", more(charged, "plain")), ("kept challenge", "the charge reads the kept challenge: the same", more(charged, "sent")),
            ("each root", "the charge reads each root: the same", more(charged, "plain")), ("one act", "add and test are one act: the same", more(charged, "stale")),
            ("label content, label lists", "each call has a label of its own: the key shows", both(unmasked)))


def idle_c(both):
    return (("charge stays", "a charge that stays after a refusal", both(charged, "plain") * 3),
            ("charge last", "the charge after the tests", both(charged, "plain") + both(charged, "sent") + both(charged, "stale")))
