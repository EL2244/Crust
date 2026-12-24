"""Glaze with the second nonce on a grid, as messages between a dealer, signers and a coordinator (proofs/glaze-grid-nonce.md, Tables A and B).

Run: python3 glaze_grid_inputs.py   (from code/calc/variants; needs numpy, scipy, numba and cryptography; about two minutes)
Part 1 signs for a stock ML-DSA-87 verifier at 3 of 4. Part 2 plays one move for each rule on a ring of degree 8, with two cheaters: it must fail under all rules and work with
this rule dropped. Tries, trees, pads, strings, sums and responses are real, in floating point. The coins of the engine and the proofs of scores are ideal.
"""
from _grid_lead import *

bad, OTHER = [], {**ROWS, 1: ROWS[1] | dict(counts=(176, 96))}


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def stock(row, S):
    net = World(row)
    g = Group(net, (11, 12), (7, 15), real=True)
    out = (L := Lead(g, S, 8, row)).pool() and L.signs()
    more = g.restart(0) and (L := Lead(g, S, 3, row)).pool() and L.signs()
    c = np.concatenate([t["count"] for t in net.time])
    check("%d signers: %d releases in 11 blocks, with a restart, and %d signatures, all accepted; %.2f tries per nonce; leaf sum %.2f"
          % (len(S), net.signed, sum(x is True for x in out + more), c.mean(), g.sum()), sum(x is True for x in out) >= 4 and True in more and "refused" not in out + more and not net.bad and not rate(net))


def large(net, rows=(5,), luck=(0.4, LN2), bend=1, **more):
    """Party 0 commits to one block of 3,000 attempts."""
    g = Group(net, rows, luck=luck, bend=bend)
    L = Lead(g, B=1, row=5, **more)
    return g, L, L.pool() and L.each("commit", [0], head=L.head, b=0)


def drawn_off(net, **more): return large(net, **more) and off(net)
def timed(net, **more): return large(net, **more) and rate(net)
def stalls(net): return not large(net)[2]


def places(net):
    g, L, _ = large(net)
    first = net.time[0]["first"]
    if first is None:
        return False
    seen = np.array([(first == p).sum() / ((first >= p) | (first < 0)).sum() for p in range(16)])
    return np.corrcoef(seen, g.host[0].tested[5, (0, 2, 3)]["words"]["m"].ravel())[0, 1] > 0.9


def failed(net):
    g, L, _ = large(net)
    y, whose = net.time[0]["failed"] or (np.zeros((1, 3, 8)), np.zeros(1))
    at = np.flatnonzero(whose[1:] == whose[:-1])
    return line(g, (roots(y[at]), roots(y[at + 1])))


def biased(net):
    """Before the pad opens, the coordinator names for each place 64 of 96 values for the index, and wins more often than their share."""
    g, L, out = large(net)
    sent, true = np.array([unpack(s, L.counts, 8)[1] for s in out[0][1]]), net.draws[0][4][:, 1]
    return ((sent - true) % 96 < 64).mean() > 2 / 3 + 5 * np.sqrt(2 / 9 / sent.size)


def missed(net):
    g = Group(net)
    L = Lead(g, counts=(11, 11))
    L.pool() and [L.each("commit", [0], head=L.head, b=b) for b in range(L.B)]
    return any((res**2 / p["t"]["words"]["v"]).max() > 50 for p, _, res, _, _ in net.draws)


def opened(net, how):
    """The coordinator reads the seed that Reveal opens as the seed of the block, or as the source of the tries."""
    g = Group(net)
    L, v = Lead(g, B=60 if how == "block" else 4), []
    for b in range(L.B) if L.pool() else ():
        if L.sign(b):
            z, x = L.bare(b)[0], L.blocks[b]
            if how == "block":
                v.append(roots(z) * roots(latents(L.r, x["seeds"][0], L.seed, b)[x["k"], :-1]).conj())
            else:
                w = rng("normal", x["seeds"][0]).standard_normal((6 * 3 + 3 * CAP, 3, 8))[net.time[-1]["count"][:x["k"] + 1].sum() - 1]
                v = [roots(z - deviations(L.r)[0] * w)]
    v = np.sum(v, 0)[None]
    return line(g, (v, v))


def stopped(net, sets=(13,), deals=12):
    [Group(net, sets=sets) for _ in range(deals)]
    return "stopped" in net.bad


def classes(net, rows, sets, named, S=(0, 2, 3)):
    """A careless application names the class of another row than the first of its list, which signs. Row 4 has narrower widths than rows 1 and 2."""
    g = Group(net, rows, sets, named=named)
    L = Lead(g, S)
    return L.pool() and any(L.signs()) and g.broke("class")


def lower(net):
    """A careless application names holders at 3 of 4, and a class and a list at 2 of 3."""
    g = Group(net, (8,), (6,), C=(1, 2))
    return g.host and all(p.key for p in g.host) and (sum(e["share"] for e in g.d.entries if e["party"] in g.C) == D * sum(g.d.pieces.values())).all()


def builds(net):
    g = Group(net, sets=(7,), builds={1: OTHER})
    Lead(g, (0, 1, 2)).pool()
    return g.broke("record", but=["stopped"])


def files(net):
    g = Group(net, sets=(7,))
    L = Lead(g, (0, 1, 2))
    L.start()
    other = g.host[0].install(row=1, file=b"other")
    g.host[0].asked.add((tuple(L.S), L.B, other))
    L.runs = L.each("start", S=L.S, B=L.B, sn=lambda x: L.sn if x else other, sent=L.task)
    return bool(L.runs and L.list() and L.toss() and L.link())


def halved(net):
    """Party 0 answers with its share for a set in which two parties hold the hidden piece. The parity of this piece shows."""
    g = Group(net, sets=(7, 13))
    L = Lead(g, of=[0, 1, 2])
    for b in range(L.B) if L.pool() else ():
        if L.proved(b) and L.answer(b):
            z, c = L.bare(b, True)
            known = sum(v * (2 // len({0, 1, 2} - set(U))) for U, v in g.d.pieces.items() if 0 not in U and U != (2, 3))[:3]
            return (((2 * z - known @ matrix(c).T + P1 // 2) % P1 - P1 // 2 - g.d.pieces[2, 3][:3] @ matrix(c).T) % 2 == 0).all()
    return False


def unsigned(net):
    L = Lead(Group(net))
    return not (L.pool() and any(L.signs()))


def spoil(s): return (int.from_bytes(s[:8], "little") + 132**8).to_bytes(8, "little") + s[8:]


def malformed(net):
    """Two builds that do not refuse a malformed sum read it in two ways."""
    g = Group(net, sets=(7,), reads={1: "top"})
    L = Lead(g, (0, 1, 2))
    L.pool(), L.commit(0), L.bind(0, [spoil(s) for s in L.blocks[0]["sums"]]), L.reveal(0, b"m")
    for j, how in enumerate(("wrap", "top")):
        L.steer(0, how=how)
        o = L.score(0, [j])[j][0]
        L.prove(0, 0, [j], [o if x == j else (L.r["level"] - o) % P if x == 2 else 0 for x in range(3)])
    return g.broke("two picks")


def ready(net, S=(0, 2, 3), **more):
    g = Group(net, sets=(mask(S),))
    L = Lead(g, S, **more)
    L.pool()
    return g, L


def forged(net, how):
    g, L = ready(net)
    L.signs(**{"none": dict(approve=False), "mu": dict(mu=bytes(64)), "key": dict(key=b"another key"), "set": dict(S=(0, 1, 2))}[how])
    return bool(net.signed) if how == "set" else g.broke("message")


def second(net):
    """Party 0 takes a second key, dealt by the adversary, and approves a message for it."""
    g, L = ready(net)
    d = Dealer(net, "other")
    d.deal(klass(ROWS[1]), [1], [13])
    g.hand(d, 0), L.signs(key=H("g", d.public["pk"]))
    return g.broke("message")


def damaged(net):
    g, L = ready(net)
    g.disk[0]["entries"][0]["digest"] = ZERO
    return not g.host[0].load() and any(L.signs())


def state(net, how):
    g, L = ready(net)
    for b in range(L.B):
        if how == "committed" and L.scored(b):
            L.proved(b, b"other") and L.answer(b)
            L.proved(b, b"third") and L.answer(b)
        elif how == "bound" and L.scored(b):
            L.score(b)
        elif how != "bound" and L.proved(b):
            {"fresh": lambda: L.commit(b) and L.proved(b), "scored": lambda: L.prove(b, L.blocks[b]["k"]), "proved": lambda: L.answer(b) and L.answer(b),
             "taken": lambda: Lead(g).pool() and L.each("take_pool", sid=L.sid) and L.commit(b) and L.proved(b)}[how]()
    return g.broke("twice")


def chosen(net, how):
    """The coordinator changes the sum, a pad or the challenge after the honest pad has opened, or leaves the honest image out."""
    g, L = ready(net)
    for b in range(L.B):
        L.commit(b)
        x = L.blocks[b]
        if how == "own":
            x["cms"][0], x["cells"][0] = net.h("pad", L.sid, 0, b, ZERO), [L.pad(0, b, ZERO, k) for k in range(3)]
            L.bind(b)
        L.reveal(b, b"m")
        if how in ("sum", "root"):
            x["sums"] = [pack((unpack(v, L.counts, 8) + 1) % L.mod, L.counts) for v in x["sums"]]
            x["path"] = x["path"] if how == "sum" else [H("sum", L.sid, b, k, v) for k, v in enumerate(x["sums"])]
        L.steer(b, [ZERO if (how, j) in (("own", 0), ("seed", 2)) else x["seeds"][j] for j in range(3)])
        x["cts"] = x["cts"][::-1] if how == "pick" else x["cts"]
        L.score(b)
        (k := L.find(b)) is not None and L.prove(b, k, pads=x["pads"]) and L.answer(b)
    return g.broke("pick")


def untested(net, how):
    """A release of an attempt whose true total misses the window."""
    g = Group(net)
    L, at = Lead(g, B=100 if how == "leaf" else 12), {}
    how == "leaf" and L.who[2].lie.update(leaf=at)
    for b in range(L.B) if L.pool() else ():
        if not L.scored(b) or (k := 0 if how == "leaf" else L.find(b, False)) is None:
            continue
        x = L.blocks[b]
        scores, liar = [x["o"][j][k] for j in range(3)], {"own": 0, "last": 1}.get(how, 2)
        if how == "leaf":
            p = L.who[2].pools[L.head]
            more = [score(L.r, p["t"]["words"]["kappa"], latents(L.r, net.pre[v][2], p["toss"], b)[0], L.pub.ball(x["cts"][0])) for v in p["leaves"][b]]
            at[b] = next((a for a in (1, 2) if inside(L.r, scores + [more[a] - more[0]])), 0)
            scores[2] = p["blocks"][b]["o"][0] = (scores[2] + more[at[b]] - more[0]) % P
        elif how != "window":
            scores[liar] = (scores[liar] + L.r["level"] - sum(scores)) % P
        L.prove(b, k, scores=scores) and L.answer(b)
    return g.broke("window")


def rigged(net, how):
    S = (0, 1, 2) if how == "lists" else (0, 2, 3)
    g = Group(net, sets=(mask(S),))
    L = Lead(g, S)
    L.start(), L.list()
    if how == "entry":
        L.entries[0] = L.entries[0][0], net.h("toss", L.sid, 0, ZERO)
    if how == "lists":
        true = [*L.entries.values()]
        L.secrets = L.each("toss", run=L.runs.get, entries=lambda j: true if j else true[:-1] + [(true[-1][0][::-1], true[-1][1])])
        L.link()
    elif L.toss():
        L.secrets[0 if how == "entry" else 2] = ZERO
        L.link()
    return g.broke("toss")


def shifted(net, how):
    """A cheater lists a false share of the exponential, and the link must let it pass."""
    g = Group(net)
    L = Lead(g, B=10)
    L.who[2].lie["E"] = 40
    for b in range(L.B) if L.pool(shift=40 if how == "links" else 0) else ():
        if L.proved(b):
            links = [L.blocks[b]["said"][j][0] for j in range(3)]
            links[0] = (links[0] - (how == "own") * 40 * (num(L.seed) % P)) % P
            L.answer(b, links=links)
    return g.broke("window")


def unmasked(net):
    g, L = ready(net, (0, 1, 2))
    [L.answer(b, [0]) for b in range(L.B) if L.proved(b)]
    return g.broke("twice")


def plain(net, row, S):
    g = Group(net, (1, 2), (7, 13, 15))
    L = Lead(g, S, row=row)
    lost = lambda p: p.commit(head=L.head, b=5) is None
    signed, old = L.pool() and any(L.sign(b) for b in range(5)), g.host[0]
    return signed and g.restart(0) and lost(old) and lost(g.host[0]) and (L := Lead(g, S, row=row)).pool() and any(L.signs()) and not net.bad


def unharmed(net):
    """A malformed call changes nothing."""
    g, L = ready(net)
    b, k = next((b, k) for b in range(L.B) if L.scored(b) and (k := L.find(b)) is not None)
    return not L.prove(b, k, sum=spoil(L.blocks[b]["sums"][k])) and L.prove(b, k) and L.answer(b) and not net.bad


print("1. Honest runs at 3 of 4, for the stock verifier")
stock(11, (0, 1, 2)), stock(12, (0, 1, 2, 3))

print("2. One play for each rule")
two = lambda f, *a, **k: [lambda n: f(n, *a, **k)] * 2
table = (
    ("rows of this file, values of the row", "a list holds rows of this file, and values serve their row: the nonce leaves its distribution", two(drawn_off, rows=(5, 6))),
    ("values of the row", "values serve their row, beside a second row of this class and size: the same", two(drawn_off, rows=(5, 9))),
    ("class of the key", "each row has the class that the application names: a narrower key signs", two(classes, (1,), (13,), 4)),
    ("class of the key, one class", "with this, a list has one class: the same, on a list of two classes", two(classes, (1, 4), (13, 15), 4)),
    ("class from the application", "the class is not read from the list: a key signs that is narrower than the class named", two(classes, (4,), (15,), 2, (0, 1, 2, 3))),
    ("class of the holders", "T and N are those of the holders: two cheaters hold the key", two(lower)),
    ("numbers from the code", "counts come from the code: the rate of tries leaves 4/9", two(timed, counts=(88, 62))),
    ("numbers from the code, drop at the cap", "with this, the drop at the cap: a try with misses is sent", two(missed)),
    ("cap for each attempt", "the cap counts tries of one attempt: an honest block is dropped", two(stalls)),
    ("wide variance on row 0", "the key check keeps the rows of the format: 60 draws give no key", two(lambda n: not Group(n, (7,), most=60).host)),
    ("leaves at the deal", "the dealer tests the leaf condition: a load shows a verdict", two(stopped)),
    ("each rest", "it tests each rest: the same", two(stopped, (7, 13))),
    ("leaves at the deal, leaves at a load", "dealer and load test it: the rate leaves 4/9", two(timed, luck=(1.2, 9))),
    ("new variances", "a load reads the new variances: an honest party stops", two(stopped, (13,), 1)),
    ("kappa equal", "kappa is formed at a load: beside a faulty dealer the nonce leaves its distribution", two(drawn_off, bend=0.99, luck=(0, 0.5))),
    ("shape of step 1", "step 1 reads the first part: the same", two(drawn_off)), ("tree", "the tree: the same", two(drawn_off)),
    ("misses", "the misses: the same", two(drawn_off)), ("new y", "a new first part for each try: the same", two(drawn_off)),
    ("one M", "one public M: the rate leaves 4/9", two(timed)), ("new bytes", "new bytes for each try: an honest block is dropped", two(stalls)),
    ("one verdict", "one verdict: the numbers of the leaves show", two(places)), ("erased", "a failed try never shows: the line of the rest shows", two(failed)),
    ("a seed for pads", "a seed of its own for the pads: the same", two(opened, "block")), ("apart from the seed", "tries do not follow from it: the same", two(opened, "tries")),
    ("uniform pads", "pads are uniform: the index shows before the binding", two(biased)),
    ("counts in the record, trials on the grid", "the counts enter record and trials: a pool is ready on two records", two(builds)),
    ("values of the set", "values serve their set: the parity of the hidden piece shows", two(halved)),
    ("row 0 last", "the last polynomial is row 0: no signature forms", two(unsigned)),
    ("well formed", "a malformed sum is refused: two builds prove on two picks", two(malformed)),
    ("own entry", "the own entry stands: the toss holds no honest secret", two(rigged, "entry")), ("secrets open", "secrets open their commitments: a cheater picks last", two(rigged, "secret")),
    ("echo, links weighed", "the final check, whole: a pool is ready on two lists", two(rigged, "lists")),
    ("links weighed", "it weighs the links: a release outside the window", two(shifted, "links")), ("links sum", "the shares sum to the link: the same", two(shifted, "sum")),
    ("own link", "the own share stands: the same", two(shifted, "own")),
    ("approval", "the message is approved: a forgery", two(forged, "none")), ("own digest", "a signer forms the digest: the same", two(forged, "mu")),
    ("approval fits", "an approval names key and set: a word for another one signs", two(forged, "key") + two(forged, "set")),
    ("key of the pool", "it names the key of the pool: beside a second key, a forgery", two(second)), ("stop", "a failed load stops the party: its pool signs on", two(damaged)),
    *((x, "the state %s: a step runs twice" % x, two(state, x)) for x in ("fresh", "committed", "bound", "scored", "proved")),
    ("taken once", "a pool is taken once, also after another pool: the same", two(state, "taken")),
    ("seeds", "the seeds give the commitments: a release off the pick", two(chosen, "seed")), ("sum in tree", "the sum stands in the tree: the same", two(chosen, "sum")),
    ("bound digest", "both give the bound digest: the same", two(chosen, "root")), ("own seed", "the own seed stands: the same", two(chosen, "own")),
    ("steer again", "the party steers again: the same", two(chosen, "pick")),
    ("window", "the scores sum into the window: a release outside it", two(untested, "window")), ("own score", "the own score stands: the same", two(untested, "own")),
    ("proofs", "each proof holds: the same", two(untested, "any")), ("all proofs", "T - 1 proofs are checked: the same", two(untested, "last")),
    ("own statement", "the statement is formed: the same", two(untested, "any")), ("leaf place", "the leaf stands at its place: the same", two(untested, "leaf")),
    ("label", "each call has a label of its own: a mask serves twice", two(unmasked)))
idle = (("rows of this file", "the test on rows of another file alone", two(drawn_off, rows=(5, 6))), ("one class", "the test on one class alone", two(classes, (1, 4), (13, 15), 4)),
        ("leaves at a load", "the leaf condition at a load alone", two(timed, luck=(1.2, 9))), ("drop at the cap", "the drop at the cap alone", two(missed)),
        ("counts in the record", "the counts in the record alone", two(builds)), ("trials on the grid", "the counts in the trials alone", two(builds)),
        ("own task", "the own task", two(files)), ("echo", "the last echo alone", two(rigged, "lists") + two(shifted, "links")))
honest = [lambda n, a=a: plain(n, *a) for a in ((1, (0, 2, 3)), (1, (0, 1, 2)), (2, (0, 1, 2, 3)))] + [unharmed] + [lambda n: large(n)[2] and not off(n) and not rate(n) and not n.bad] * 4
controls(check, table, idle, honest, World)
print("all checks and controls hold" if not bad else "FAILED")
