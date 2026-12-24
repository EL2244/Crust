#!/usr/bin/env python3
"""A toy of Table 1 in proofs/glaze-menu-modules.md: parties on messages, a lying coordinator, and plays for its rows.
Run: python3 menu_modules_toy.py   (from code/calc/variants; needs numpy; under a minute)

Q = 2^61 - 1, a key of three numbers, six slots, ten projections, an anchor of eight samples, one digit of six bits for a link. Set-up, anchor run, links and samples are ideal.
A cheater chooses its share and its secret for each link, and the caller of an honest party approves each link. The rules of a host are handed to it, and the place of the key lies under its node, where the text gives it to the other signers.
A toss of a block only fixes the nodes, and no member proves a score. Counters are not sent: a verifier is handed the hint that the proof hands out, on a noise of width 4 that enters no sample, and menu_modules_counters.py plays counters as they are sent.
The rounds that open a value are left out, and the coordinator is handed the true value for Check.
A change of a cheater's secret has no bound here, where the text bounds each entry. The yes on a link that follows the toss rests on this, and it would else need a short solution. Events are read from true values. No instance here is hard, and no play solves one.
Three events that the text prices or bears are likely at these sizes under all rules, and no row counts them: a first guess at a digit (1 in 63), two zero lanes of Check modulo 257 under a false value (2^-16 for a hash call), and a shift by half of Q on a column of even entries (2^-9).
"""
import sys

from _inputs_kit import Net, controls
from _menu_modules_parties import *

BIG = 2 ** 45


class World:
    def __init__(w, net, form="b20", n=5, t=3, bad=(3, 4), version=VERSION, forms=None, members=None, T=None):
        w.net, w.n, w.t, w.bad, net.hints = net, n, t, bad, []
        keys = {(i, j): net.rng.bytes(32) for i in range(n) for j in range(i + 1, n)}
        w.p = [Proc(net, i, {j: keys[min(i, j), max(i, j)] for j in range(n) if j != i}, {}, i in bad) for i in range(n)]
        w.kid = [p.take(desc=dict(version=version, form=(forms or {}).get(p.i, form), T=t, N=n, rows=list(range(t, n + 1)))) for p in w.p]
        w.S0 = list(range(n)) if members is None else members
        degree = [w.p[i].begin(kind="set-up", members=w.S0, **({"T": T} if T else {})) for i in w.S0] if all(w.kid) else [None]
        w.ok = all(degree)
        if not w.ok:
            return
        w.sk = [int(x) for x in net.rng.integers(-9, 10, K)]
        poly = [w.sk] + [res(K, Q, net.rng.bytes(16)) for _ in range(min(d for i, d in zip(w.S0, degree) if i not in bad) - 1)]
        A = mat(NA, K, Q, net.rng.bytes(16))
        w.anchor = (A, add(app(A, w.sk), [int(x) for x in net.rng.integers(-4, 5, NA)]))
        for p in w.p:
            p.disk.update(share=add(*[mul(pow(p.i + 1, e, Q), c) for e, c in enumerate(poly)]), os=(net.rng.bytes(16), [0] * K))
            p.disk["anchors"]["first"] = w.anchor
        for j in w.S0:
            for h in w.S0:
                if j != h:
                    w.link(j, h, tied=True)

    def link(w, j, h, share=None, os_=None, tied=False, at=None):
        """A link from j to h. It takes a word to meet at both ends, but in the set-up."""
        if not tied and not all(w.p[x].begin(kind="meet", members=[j, h]) for x in (j, h)):
            return None
        end = dict(name=w.net.rng.bytes(32), tseed=w.net.rng.bytes(16), os=os_ or w.p[j].disk["os"], share=share or w.p[j].disk["share"], to=h)
        w.p[j].disk["gave"][end["name"]] = end
        (at or w.p[h]).hold(j, dict(end, digit=1 + int(w.net.rng.integers(DIGITS - 1))))
        return end

    def restart(w, i): w.p[i] = Proc(w.net, i, w.p[i].keys, w.p[i].disk, i in w.bad)


class Session:
    def __init__(r, w, S, hashed=False, procs=None, host=None):
        r.w, r.S, r.hashed, r.host = w, S, hashed, S[-1] if host is None else host
        r.p = {i: Run((procs or {}).get(i, w.p[i])) for i in S}
        r.good, r.c = [i for i in S if i not in w.bad], next((r.p[i] for i in S if i in w.bad), None)

    def each(r, name, msg): return {i: getattr(p, name)(**msg(i)) for i, p in r.p.items()}
    box = lambda r, out, i: {j: (out[j][0], *out[j][1][i]) for j in r.S if j != i}

    def go(r, stop=None, extra={}, **lie):
        act = lambda name: lie.get(name, lambda r: None)(r) is not False and name != stop
        every = lambda xs: None not in xs.values()
        r.first = r.each("start", lambda i: dict(task=dict(kid=r.p[i].d["kid"], S=r.S, anchor="first", hashed=r.hashed, host=r.host), **extra))
        if not every(r.first):
            return False
        r.names = {i: {j: r.first[j][1].get(i) for j in r.S if j != i} for i in r.S}
        if not act("started"):
            return False
        r.up = r.each("upload", lambda i: dict(nonces={j: r.first[j][0] for j in r.S}, names=r.names[i]))
        if not every(r.up):
            return False
        r.ct, r.sd = add(*[u["ct"] for u in r.up.values()]), add(*[u["diff"] for u in r.up.values()])
        if not act("uploaded"):
            return False
        x = r.each("listed", lambda i: dict(ct=r.ct, sd=r.sd, lists={j: (r.up[j]["cm"], r.up[j]["com"]) for j in r.S}))
        r.zs = r.each("project", lambda i: dict(pieces={j: x[j][0] for j in r.S}, tags={j: x[j][1][i] for j in r.S if j != i})) if every(x) else {0: None}
        if not every(r.zs):
            return False
        r.Z = add(*r.zs.values())
        if not act("projected"):
            return False
        r.claims = r.each("test", lambda i: dict(Z=r.Z))
        if not (every(r.claims) and act("claimed")):
            return False
        return r.finish()

    def finish(r):
        r.done = r.each("multiply", lambda i: dict(box=r.box(r.claims, i)))
        return all(r.done[i] for i in r.good)

    def check(r, off=0, fit=lambda r: None):
        w = list(range(1, NS + 1))
        t = (sum(c * p.ph[u] for p in r.p.values() for u, c in enumerate(w)) + off) % P
        r.om = r.each("check", lambda i: dict(w=w, t=t))
        if None in r.om.values():
            return False
        fit(r)
        return all(r.p[i].accept(box=r.box(r.om, i)) for i in r.good)

    def lists(r, rules):
        r.nodes = r.each("lists_", lambda i: dict(rules=rules if i == r.host else [0] * LEAVES))
        return None not in r.nodes.values()

    def toss(r, nodes=None):
        tags = r.each("toss", nodes or (lambda i: dict(nodes=r.nodes)))
        return None not in tags.values() and None not in r.each("echo", lambda i: dict(tags={j: tags[j][i] for j in r.S if j != i})).values()

    def hand(r):
        for h in r.p[r.host].ring(1):
            x = r.p[r.host].counters(to=h)
            if not (x and r.p[h].keep(sender=r.host, leaf=x[0], tag=x[1])):
                return False
        return True

    def block(r, rules): return r.lists(rules) and r.toss() and r.hand()

    def call(r, leaf, k=0):
        proofs = r.p[r.host].prove(leaf=leaf, k=k)
        return proofs is not None and all(r.p[i].answer(leaf=leaf, k=k, proof=proofs.get(i)) for i in r.good if i != r.host)

    def resend(r, name, values, rows, *more, under=None):
        """The cheater's message again, on other values or on the ends that it names now. under is the name of an end for the tag toward party 0."""
        c = r.c
        c.bend[name] = lambda _: values
        values, hand = c.opened(rows, name, *more)
        return values, hand | ({0: (hand[0][0], c.tag(0, c.i, "names in tags", name, c.dg, values, hand[0][0], more, out=under))} if under else {})


def honest(form, S, hashed=False, members=None, again=False):
    def run(net):
        w = World(net, form, bad=(), members=members)
        if again:
            w.restart(S[0])
            for j in S[1:]:
                w.link(j, S[0])
        r = Session(w, S, hashed)
        return r.go() and r.check() and r.block([0, 1, 0]) and r.call(1, int(hashed))
    return run


LONE, PAIR = [0, 3, 4], [0, 1, 3, 4]
shift = lambda r: r.ct.__setitem__(0, (r.ct[0] + BIG) % Q)
gap = lambda r: app(r.c.chi, [BIG * g[0] % Q for g in r.c.G])      # what the claims must lose after a shift of the sum
pads = lambda r, i, n, *label: add(*[mul(1 if i < j else -1, res(n, Q, r.w.p[j].keys[i], label)) for j in r.S if j in r.w.bad])      # the parts of the pad of i that the cheaters form


def solve(m, v):
    """One x with m x = v modulo Q, if there is one."""
    a, out, at = [add(list(r) + [y]) for r, y in zip(m, v)], [0] * K, []
    for c in range(K):
        k = next((i for i in range(len(at), len(a)) if a[i][c]), None)
        if k is not None:
            i = len(at)
            a[i], a[k] = a[k], a[i]
            a[i] = mul(pow(a[i][c], -1, Q), a[i])
            a = [r if u == i else add(r, mul(-r[c], a[i])) for u, r in enumerate(a)]
            at.append(c)
    for i, c in enumerate(at):
        out[c] = a[i][K]
    return out


def guess(r, g):
    """False claims that take up the shift, under a hash for the digit g."""
    c, by = r.c, neg(gap(r))
    true = lambda h: [c.claim(c.mine(h), c.i, wf, wx, list(enumerate(c.cm)), False) for wf, wx in c.rows]
    c.bend["claims hash"] = lambda _: (lambda h: H(add(true(h), mul(-g, by))))
    r.claims[c.i] = r.resend("claims", add(r.claims[c.i][0], by), c.rows)


def guesses(between=lambda w: None, fork=False):
    """One guess at the digit in each session. If party 0 refuses to start, the cheaters make new links and call again. A pass counts only on an end that has met a failed guess."""
    def play(net, most=DIGITS - 1):
        w, tried = World(net), set()
        for at in range(most):
            p = w.p[0].fork() if fork else w.p[0]      # a new process for a host
            for again in (False, True):
                r = Session(w, LONE, procs={0: p}, host=0 if fork else None)
                net.passed = r.go(uploaded=shift, claimed=lambda r: guess(r, 1 + at % (DIGITS - 1))) and at + 1
                if again or r.first[0]:
                    break
                [w.link(j, 0, at=p) for j in w.bad]
            if net.passed:
                return r.p[0].pin[3]["name"] in tried
            tried.add(r.p[0].pin[3]["name"])
            between(w)
    return play


def side_by_side(net):
    w = World(net)
    runs = [Session(w, LONE) for _ in range(1, DIGITS)]
    for g, r in enumerate(runs, 1):
        r.go(uploaded=shift, claimed=lambda r: (guess(r, g), False)[1])
    return any([r.finish() for r in runs][1:])


def offset(w, xi=(5, 0, 0), S=LONE, hashed=False):
    """A later link on a share with an offset, which the cheater also uses in its samples."""
    c = w.p[3]
    f = add(c.disk["share"], list(xi))
    if not all([w.link(3, h, share=f) for h in S if h not in w.bad]):
        return None
    r = Session(w, S, hashed)
    r.c.bend["share"] = lambda _: f
    return r
def off_passes(net, form="b20"): r = offset(World(net, form)); return bool(r) and r.go()
def meet_in_a(net): return off_passes(net, "a")
def off_larger(net): return offset(World(net), S=PAIR, hashed=True).go()
def short_z(net):
    r = offset(World(net))
    fit = lambda r: setattr(r, "Z", add(r.Z, app(r.c.G2, app(r.c.A, mul(r.c.lam, [5, 0, 0])))))
    return r.go(projected=fit)
def false_anchor(net):
    w = World(net)
    r = offset(w)
    return r.go(extra=dict(anchor=add(w.anchor[1], app(w.anchor[0], mul(weight(LONE, 3), [5, 0, 0])))))
def wide_size(net):
    r = Session(World(net), LONE)
    return r.go(extra=dict(size=2 ** 80), uploaded=shift, projected=lambda r: setattr(r, "Z", add(r.Z, [BIG * g[0] for g in r.c.G])))


def late_link(net, keep=False):
    """A link that is made once chi is known, on a share for which the needed claims are true. With keep the tag names the older end."""
    w = World(net)
    def fit(r):
        c, old = r.c, r.c.out[0]
        xi = mul(pow(c.lam, -1, Q), solve([neg(wx) for _, wx in c.rows], gap(r)))
        c.out[0] = w.link(3, 0, share=add(c.d["share"], xi))["name"]
        r.claims[3] = r.resend("claims", add(r.claims[3][0], neg(gap(r))), c.rows, under=keep and old)
    return Session(w, LONE).go(uploaded=shift, claimed=fit)
def late_link_kept(net): return late_link(net, True)


def no_end(net):
    w = World(net)
    w.restart(0)
    w.link(4, 0)
    def names(r): r.names[3][0] = next(n for n, e in w.p[3].disk["gave"].items() if e["to"] == 0)[:16]
    def fit(r): r.claims[3] = r.resend("claims", add(r.claims[3][0], neg(gap(r))), r.c.rows)
    return Session(w, LONE).go(started=names, uploaded=shift, claimed=fit)


def after_refusal(net):
    r = Session(World(net), LONE)
    r.go(uploaded=shift)
    return r.p[0].check(w=[1] * NS, t=0) is not None


framed = lambda w, h=0, j=1: w.p[h].ends[j]["name"] in w.p[h].dead
def altered(net):
    w = World(net)
    Session(w, PAIR).go(claimed=lambda r: r.claims.__setitem__(1, (add(r.claims[1][0], [1, 0, 0]), r.claims[1][1])))
    return framed(w)
def old_name(net):
    w = World(net)
    old = w.p[0].ends[1]["name"]
    w.link(1, 0)
    Session(w, PAIR).go(started=lambda r: r.names[1].__setitem__(0, old[:16]))
    return framed(w)


def bare_field(net):
    """The weighted share of party 0 is twice the key plus a sum of the cheaters' shares. The cheaters take this sum off its field, and the key by the anchor."""
    w = World(net)
    r = Session(w, PAIR)
    r.go(stop="projected")
    c, lam, at = r.c, weight(PAIR, 0), lambda j: weight([-1, *w.bad], j, 1)      # -1 is the place of the key
    theirs = add(*[mul(lam * at(j), w.p[j].disk["share"]) for j in w.bad])
    got = add(r.zs[0], app(c.G2, add(app(c.A, theirs), mul(lam * at(-1), c.t))))
    a = r.p[0]
    true = add(a.y, app(a.G, a.ph), mul(2, app(a.G2, add(c.t, neg(app(c.A, w.sk))))))
    return true in (got, add(got, neg(pads(r, 0, M, "project", c.dg))))
def same_place(net):
    w = World(net)
    a, b = Session(w, LONE), Session(w, LONE)
    a.go(stop="uploaded"), b.go(stop="uploaded")
    known = lambda r: add(r.up[0]["diff"], neg(pads(r, 0, PLACES, "difference", r.c.sid)), r.up[0]["cm"])[:M]
    return add(known(a), neg(known(b))) == add(a.p[0].y, neg(b.p[0].y))


def false_check(net): r = Session(World(net), LONE); return r.go() and r.check(off=1)
def late_check(net, keep=False):
    """A link that is made once the lanes are known, on a share that takes up the false value."""
    w = World(net)
    r = Session(w, LONE)
    def fit(r):
        c, old = r.c, r.c.out[0]
        c.out[0] = w.link(3, 0, share=add(c.d["share"], mul(pow(c.lam, -1, Q), solve([wx for _, wx in c.crow], c.lanes))))["name"]
        r.om[3] = r.resend("omega", add(r.om[3][0], c.lanes), c.crow, c.said, under=keep and old)
    return r.go() and r.check(off=1, fit=fit)
def late_check_kept(net): return late_check(net, True)


def second_set(net, exact=False):
    w = World(net)
    r = Session(w, LONE, host=0)
    if not (r.go() and r.block([1, 0, 0])):
        return False
    end = w.link(0, 3)
    r.p[0].counters(to=3, names=end["name"][:16])
    two, digit = [x for x in net.hints if x[1:3] == (0, 3)], {e["name"]: e["digit"] for e in (r.p[3].pin[0], w.p[3].ends[0])}
    if len(two) < 2 or not exact:
        return len(two) == 2
    (d, one), (e, other) = [(digit[x[3]], digit[x[3]] * x[4] + x[5]) for x in two]      # the two hints
    return d != e and (one - other) / (d - e) == r.p[0].er      # equal dithers leave a difference of digits times the noise
def shown_noise(net): return second_set(net, True)
def many_sets(net, most=20000):
    """The corrupt verifier asks for counters again and again. It is handed its digit times the noise plus a dither of 12 bits, and keeps the values of the noise that fit all sets."""
    r = Session(World(net), LONE, host=0)
    if not (r.go() and r.block([1, 0, 0])):
        return False
    digit, low, high = r.p[3].pin[0]["digit"], -Q, Q
    for _ in range(most):
        seen = next(digit * x[4] + x[5] for x in reversed(net.hints) if x[1:3] == (0, 3))
        low, high = max(low, -((2 ** 12 - 1 - seen) // digit)), min(high, seen // digit)
        if low == high:
            return low == r.p[0].er
        if not r.p[0].counters(to=3):
            return False
def older_link(net):
    """The coordinator names an older link to an honest host for its only set of counters toward an honest verifier."""
    w = World(net)
    old = w.p[1].ends[0]["name"]
    w.link(0, 1)
    r = Session(w, PAIR, host=0)
    if not (r.go() and r.lists([1, 0, 0]) and r.toss()):
        return False
    x = r.p[0].counters(to=1, names=old[:16])
    r.p[1].keep(sender=0, leaf=x[0], tag=x[1])
    r.call(0)
    return framed(w, 1, 0)
def second_list(net):
    """An honest host lists twice, and each corrupt verifier takes the hashes of one list."""
    r = Session(World(net), LONE, host=0)
    if not (r.go() and r.lists([1, 0, 0]) and r.toss()):
        return False
    one = r.p[0].counters(to=3)
    two = r.p[0].lists_(rules=[0, 1, 0]) and r.p[0].counters(to=4)
    return bool(one and two) and one[0] != two[0]
def second_proof(net):
    """An honest host proves on both attempts of a block. Both proofs open a sample at the place of the first draw."""
    r = Session(World(net), LONE, host=0)
    if not (r.go() and r.block([1, 0, 0])):
        return False
    one, two, true = r.p[0].prove(leaf=0, k=0), r.p[0].prove(leaf=0, k=1), r.p[0].draws
    return bool(one and two) and true[0][0] != true[1][0] and (two[3][2][0][2] - one[3][2][0][2] - true[1][0] + true[0][0]) % Q == 0
def moved_leaf(net, node=False):
    """The coordinator hands the honest verifier of an honest host a changed leaf under a tag of its own, with the listed node or with one that fits."""
    w = World(net)
    r = Session(w, PAIR, host=0)
    if not (r.go() and r.lists([1, 0, 0])):
        return False
    (salt, x), hashes = r.p[0].parts[0], r.p[0].hashes      # the play is handed these before they leave
    leaf = (salt, x + 1), [H(r.c.sid, 0, 0, (salt, x + 1)), *hashes[1:]]
    r.toss(lambda i: dict(nodes={**r.nodes, 0: H(r.c.sid, 0, leaf[1])} if node and i == 1 else r.nodes))
    r.p[0].counters(to=1)
    r.p[1].keep(sender=0, leaf=leaf, tag=net.rng.bytes(32))
    r.call(0)
    return framed(w, 1, 0)
def moved_node(net): return moved_leaf(net, True)


def false_yes(net):
    """All rules of the corrupt host are no, and it proves a yes. Of the two members after it, the first is honest and the second is corrupt."""
    r = Session(World(net), LONE)
    return r.go() and r.block([0, 0, 0]) and r.call(0)
def other_host(net):
    """All rules of the corrupt host are no. The call names to each honest member a host that it does not test."""
    r = Session(World(net), PAIR)
    return r.go() and r.block([0, 0, 0]) and all([r.p[i].answer(leaf=0, proof=None, host=j) for i, j in ((0, 1), (1, 3))])
def second_toss(net):
    """All listed rules of the corrupt host are no. After the toss it lists a yes, and the coordinator tosses again."""
    r = Session(World(net), LONE)
    if not (r.go() and r.lists([0, 0, 0]) and r.toss()):
        return False
    r.nodes[4] = r.p[4].lists_(rules=[1, 0, 0])
    return r.toss() and r.hand() and r.call(0)
def late_rule(net):
    """All listed rules of the corrupt host are no. After the toss it solves two equations for a change of its secret that keeps the value of the key and turns the first rule into a yes, and makes a link on it."""
    w = World(net)
    r = Session(w, LONE)
    if not (r.go() and r.block([0, 0, 0])):
        return False
    host = r.p[4]
    host.out[0] = w.link(4, 0, os_=(host.d["os"][0], solve([vector(host.label(4, ("block", u))) for u in (0, 1)], [0, -1])))["name"]
    return r.call(0)
def split_values(net):
    """Another secret on the link toward party 0: one listed claim does not fit both links."""
    w = World(net)
    w.link(4, 0, os_=(net.rng.bytes(16), [0] * K))
    return not Session(w, PAIR).go() and framed(w, 0, 4) and not framed(w, 1, 4)


def other_version(net): w = World(net, version=OTHER); return all(w.kid) and bool(w.p[0].begin(kind="engine", members=list(range(5))))
def other_form(net): return World(net, form="b30").ok
def two_forms(net): w = World(net, forms={1: "a"}); return w.kid[0] == w.kid[1]
def few_in_a(net): return World(net, "a", members=LONE).ok
def low_degree(net):
    w = World(net, T=2)
    return w.ok and add(*[mul(weight(w.bad, j), w.p[j].disk["share"]) for j in w.bad]) == add(w.sk)


FOUR = ("counters once", "counters stay with the pin", "fresh bytes for dithers", "dithers name the links")
TABLE = [("version", "a set-up on the engine starts", [other_version]), ("form", "a store on a line that no table prints", [other_form]), ("form in did, form in cd", "one key on two forms", [two_forms]),
         ("all N in a", "a store of three with no anchor", [few_in_a]), ("words in a", "an offset on a later link, with no anchor", [meet_in_a]), ("T from the class", "the engine key", [low_degree]),
         ("anchor from the store", "an offset under a fitted anchor", [false_anchor]), ("ends for all members", "a long sum beside a partner with no end", [no_end]),
         ("pins before Upload", "a long sum on a link that follows the weights", [late_link]), ("anchor in the test", "an offset on later links, at three signers and at four with hashed projections", [off_passes, off_larger]),
         ("K3 on the anchor", "the same under its true projection", [off_passes, off_larger]), ("K4", "an offset under a short sum", [short_z]), ("size from the row", "a long sum under a wider bound", [wide_size]),
         ("pad on step 3", "the mask and phases of one party beside twice the noise of the anchor", [bare_field]), ("labels name the run", "a difference of two masks", [same_place]),
         ("tag first", "an honest link ends on a changed claim", [altered]), ("names in tags", "an honest link ends on an older end", [old_name]),
         ("a failure ends the end", "a false claim on an end that has met a failed guess", [guesses()]), ("a pool ends with its end", "the same in sessions side by side", [side_by_side]),
         ("ends in memory", "the same over restarts", [guesses(between=lambda w: w.restart(0))]), ("own ends for a host", "the same over processes of a host, one for each guess", [guesses(fork=True)]),
         ("K9", "a false opening", [false_check]), ("pins for pool and calls", "a false opening on a link that follows the lanes", [late_check]),
         ("pins for pool and calls", "a yes on a link that follows the toss, on rules that are all no", [late_rule]),
         ("counters once", "a second set of counters on one sample", [second_set]),
         ("counters once", "the noise of this sample, from the hints of many sets under fresh dithers", [many_sets]), (", ".join(FOUR), "the same from two hints, under equal dithers on two links", [shown_noise]),
         ("counters stay with the pin, names in the tag of counters", "an honest link ends on counters from an older link", [older_link]),
         ("each verifier after the host", "a release on a leaf whose rule is no, with a corrupt member as the only verifier", [false_yes]), ("host from the task", "a release with no proof, on rules that are all no", [other_host]),
         ("one proof for a block", "a difference of two secret draws under a rule", [second_proof]), ("Toss once", "a yes that the host listed after the toss", [second_toss]), ("close", "a call after a refusal", [after_refusal])]
IDLE = [("form in did", "the number in did alone (cd hashes it)", [two_forms]), ("form in cd", "the number in cd alone (did hashes it)", [two_forms]),
        ("a pool ends with its end", "the end of a pool with its end, against later links (the tag refuses their names, and the pinned end refuses the digits)", [late_link, late_check, late_rule, late_link_kept, late_check_kept]),
        ("List once", "the single List (by construction: a second one reads the same seed and repeats its samples)", [second_list]),
        ("counters stay with the pin", "the pin of counters alone (they are formed once, and their tag names the links)", [second_set, older_link]),
        ("counters once, fresh bytes for dithers, dithers name the links", "the single set, fresh bytes and names in dithers, for the noise (all sets stand on the pinned link and are equal)", [shown_noise, many_sets]),
        ("counters stay with the pin, fresh bytes for dithers, dithers name the links", "the pin, fresh bytes and names in dithers, for the noise (no second set is formed)", [shown_noise, many_sets]),
        ("tag of counters", "the tag of counters, against a changed leaf (the node binds the leaf, and the echo the node; no counter is sent here)", [moved_leaf, moved_node]),
        ("names in the tag of counters", "names in this tag alone (the echo refuses other names, and counters stay with the pin)", [old_name, older_link])]

if __name__ == "__main__":
    fails = []
    check = lambda text, ok: (print("ok  " if ok else "FAIL", text, flush=True), ok or fails.append(text))
    runs = [honest(f, S, h) for f in FORMS for S in ([0, 1, 2], [0, 1, 2, 4], [0, 1, 2, 3, 4]) for h in (False, True)] + [honest("b20", [0, 2, 3], members=[0, 2, 3]), honest("b10", [0, 1, 2, 3], again=True)]
    controls(check, TABLE, IDLE, runs)
    check("the play on two sets fails while one of its four rules is kept", not any(shown_noise(Net(0, set(FOUR) - {x})) for x in FOUR))
    check("values that differ between verifiers end at the verifier whose link they do not fit", split_values(Net(0)))
    net = Net(0)
    check("limit: under all rules a first guess on a new link passes, and it is not counted", guesses()(net, 400) is False and net.passed)
    print("%d plays (%d programs) in %d rows, and %d idle rows" % (sum(len(p) for *_, p in TABLE), len({x for *_, p in TABLE for x in p}), len(TABLE), len(IDLE)))
    sys.exit(1 if fails else 0)
