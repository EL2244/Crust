"""Parts of certificates_inputs.py: plays on binding and signing, and on the rules that show in signing."""
from _cert_plays_load import *


def unapproved(net, ring):
    """Batches until an attempt passes or a signer refuses. At full size OpenSSL verifies."""
    g = three(net, ring=ring)
    for _ in range(5):
        r = g.run([1, 3], n=12)
        out = r.whole(approve=False)
        if out or r.end:
            return bool(out) and RINGS[ring].verify(net, g.file["pub"], b"m", out[1])
    return False


def split(net, script):
    """Honest signers 1 and 2 are led to send row 1 of attempt 0 under two bindings. The play wins if they answer two challenges.
    A step of the script is (signer, message, counter, first index) for a request, or (signer, message) for the start of attempt 0."""
    g = Group(net, 5, 3, 1, (5, C))
    r = g.run([1, 2, 5])
    r.ready()
    b, bound, sent = r.b, {}, {}
    for j, M, *x in script:
        n = g.nodes[j]
        if x:
            n.approve(g.name, M)
            for e in (j, 5):
                bound.setdefault(M, {})[e] = g.nodes[e].bind(th=r.th, request=r.co.say(b, "request", "all", b.dg2, (M, *x)))
        else:
            y = bound[M][5]["body"]
            sent[j] = (y, n.start(th=r.th, start=r.co.say(b, "start", "all", b.dg2, (0, y)), bindings={e: m for e, m in sorted(bound[M].items()) if m}))
            sent[5] = (y, g.nodes[5].start(th=r.th, start=r.co.say(b, "start", "all", b.dg2, (0, y)), bindings={}))
    if not all(sent.get(j, (0, 0))[1] for j in (1, 2)):
        return False
    b.att[0] = dict(bound=sent[1][0], wait=(1,), X={}, ct=None, c=None)
    y = r.co.adds(th=r.th, att=0, shares={j: sent[j][1] for j in r.p.S})["sums"]
    out = [g.nodes[j].sums(th=r.th, att=0, sums={1: resign(r, y[j][1], body=dict(y[j][1]["body"], names=names(net, sent[j][0], 0, None)))}) for j in (1, 2)]
    return all(x and 2 in x for x in out) and out[0][2]["body"]["names"][2] != out[1][2]["body"]["names"][2]


def from_two(g, r, first, second):
    """The key from row 2 of one attempt under two challenges."""
    (M, c), (M2, c2) = [(sum(m["body"]["M"] for m in x) % Q, x[0]["body"]["c"]) for x in (first, second)]
    return bool((c != c2).all()) and same((M - M2).reshape(r.p.L, r.p.n) * inv(8 * (c - c2) % Q) % Q, g.key)


def start_again(net):
    g = three(net)
    r = g.run([1, 3])
    r.whole(tries=1)
    first = [x[2] for x in r.seen["row2"].values()]
    r.hook["start!"] = lambda y, r: dict(y, att=0, start=resign(r, y["start"], body=(0, r.b.bound)))
    r.b.att[0].update(wait=(1,), ct=None, c=None)

    def again(_):
        x = r.bind(b"other")
        r.b.att[0]["bound"] = r.b.bound
        del r.seen["row2"]
        r.attempt(x)
    r.go(again)
    return all(isinstance(x, dict) and 2 in x for x in r.seen.get("row2", {1: 0}).values()) and from_two(g, r, first, [x[2] for x in r.seen["row2"].values()])


def sum_again(net):
    g = three(net)
    r = g.run([1, 3])
    r.whole(tries=1)
    first = [x[2] for x in r.seen["row2"].values()]
    r.go(lambda _: r.bind(b"other"))
    r.state(3).att[0]["bound"] = r.b.bound
    x = [g.nodes[j].sums(th=r.th, att=0, sums=r.seen["sum1!"]["sums"][j]) for j in (1, 3)]
    return all(y and 2 in y for y in x) and from_two(g, r, first, [y[2] for y in x])


def late_binding(net):
    g = three(net)
    r = g.run([1, 3], hook={"sum1!": lambda y, r: r.bind(b"other") and y})
    r.whole(tries=1)
    A = r.state(1).att[0]
    return 2 in (r.seen["row2"][1] or {}) and r.seen["row2"][1][2]["body"]["names"][2] == r.p.ring.challenge(g.file["pub"], b"other", A["w1"])[0]


def void_start(net):
    g = three(net)
    net.void = {0}
    r = g.run([1, 3])
    r.whole(tries=1)
    if "sum2!" not in r.seen:
        return False
    x = r.seen["sum2!"]["sums"][1][2]["body"]
    return same((x["M"] - words((1, r.p.G, 8), "void", r.b.id)[0, 0]).reshape(2, 4) * inv(8 * x["c"] % Q) % Q, g.key)


def void_honest(net):
    net.void = {0}
    return network("none", None, net)


def false_sum(a, net):
    g = three(net)

    def follow(y, r):
        A = r.b.att[r.att]
        A["ct"], A["c"] = r.p.ring.challenge(g.file["pub"], A["bound"][0], r.p.ring.w1(r.b.D[0, r.att], y["sums"][1][1]["body"]["M"]))
        return y
    r = g.run([1, 3], n=12, hook={"sum1!": follow}, lie={C: {("sum", a): lambda x, b: dict(x, M=bump(x["M"]))}})
    if a < 4:
        r.ready()
        return opens(g, r)
    out = r.whole()
    return bool(out) and not r.p.ring.verify(net, g.file["pub"], b"m", out[1])


def no_test(net):
    g = three(net, ())
    r = g.run([1, 3], n=12)
    r.ready()
    return opens(g, r)


def forge(g, r, K):
    """Sums of row 3 for signer 1 are shifted, with tags from the key K."""
    def hook(y, r):
        m = y["sums"][1][3]
        tags = np.array(m["body"]["tags"])
        tags[0] = (tags[0] + K[:, 0]) % Q
        return dict(sums=y["sums"] | {1: y["sums"][1] | {3: resign(r, m, body=dict(m["body"], M=bump(m["body"]["M"]), tags=tags))}})
    r.end, r.hook["sum2!"] = None, hook
    return g.until(r, lambda: g.released(r), b"next")


def opened_key(g, **kw):
    """A false sum makes signer 1 publish its second seed."""
    r = g.run([1, 3], n=12, hook={"sum1!": lambda y, r: dict(sums=y["sums"] | {1: {1: resign(r, y["sums"][1][1], body=dict(y["sums"][1][1]["body"], M=bump(y["sums"][1][1]["body"]["M"])))}})}, **kw)
    r.whole()
    del r.hook["sum1!"]
    return r, r.end[2]["cert"]["kappa"]


def dead_key(net):
    g = three(net)
    r, kappa = opened_key(g)
    return forge(g, r, r.p.key(1, kappa, r.b.id)[0]["K"][0])


def one_seed(net):
    """The opened seed takes the pad from the point that signer 1 dealt to itself through the coordinator."""
    g = three(net)
    r, kappa = opened_key(g)
    ghost = SimpleNamespace(p=r.p, id=r.b.id, run={}, view=r.b.view, seed=kappa)
    own = Node(net, "spy", [], True).unpad(ghost, 1, 1, r.seen["deal"][1]["deals"][1]["body"])[0]["mask"]["rho"]
    return g.found({1: share(r, 1, points(r, keys_of(r, g), 1) | {1: own})})


def old_key(net):
    g = three(net)
    r = g.run([1, 3], n=12)
    r.ready()
    r2 = g.run([1, 3])
    r2.upto("kept")
    op = g.nodes[1].ask(th=r2.th, ask=r2.co.say(r2.b, "ask", "all", None, None))["opening"]
    return forge(g, r, r.p.key(1, op["body"]["kappa"], r.b.id)[0]["K"][0])


def one_pad(net):
    """Two parts of row 3 give pairs of a vector and its product with the key of signer 1."""
    g, E, Y = three(net, width=1), [], []

    def note(y, r):
        x, cor = y["sums"][1][3]["body"], r.b.shown["cor", 1, None, 3][0, r.att]
        E.append(x["M"][:4] - x["M"][4:])
        Y.append(x["tags"][0] + cor[0] - x["tags"][1] - cor[1])
        return y
    r = g.run([1, 3], n=12, hook={"sum2!": note})
    r.ready()
    r.go(lambda _: [r.sign(b"m", 1) for _ in range(4)])
    return forge(g, r, np.stack([solve(E, y) for y in np.array(Y).T]))


def one_tag_share(net):
    """The corrections of a corrupt signer on two parts of the key mask show the difference of the parts."""
    g = three(net, width=1)
    r = g.run([1, 3])
    r.ready()
    sl, cor = r.state(3).sl, r.b.shown["cor", 3, None, "U"][0]
    B = sl["B", None, "U"][0]
    d = (cor[0] - cor[1] - B[0] + B[1])[0] * inv(sl["K2"][0][0, 0]) % Q
    delta = r.b.set["delta"][0]
    return same((d + delta[0] - delta[1]) % Q, (g.key[0] - g.key[1]) % Q)


def old_sum(net, win):
    """The network hands the true sums of attempt 0 on as those of attempt 1."""
    g, old = three(net, ()), []
    r = g.run([1, 3], n=12, hook={"sum1!": lambda y, r: old.append(y) or dict(old[0])})
    r.go(lambda _: r.prepare(), r.load, lambda _: r.bind(b"m"), lambda x: [r.attempt(x) for _ in range(2)])
    return win(g, r)


def old_share(net):
    g, old = three(net, ()), []
    r = g.run([1, 3], n=12, hook={"row1": lambda y, r: old.append(y) or dict(old[0])})
    r.go(lambda _: r.prepare(), r.load, lambda _: r.bind(b"m"), lambda x: [r.attempt(x) for _ in range(2)])
    return g.stuck(r) or names_honest(g, r)


def handed_on(net):
    g = three(net, ())
    r = g.run([1, 3], hook={"sum1!": lambda y, r: dict(sums=y["sums"] | {3: {1: dict(y["sums"][1][1], to=3)}})})
    r.whole()
    return names_honest(g, r)


def other_challenge(x, b, c=None):
    """A true share of row 2 under another challenge."""
    p, c = b.p, words((b.p.n,), "other") if c is None else c
    move = (c - x["c"]) % Q
    tags = (x["tags"] + 8 * (from_slot(b.own["t", "U"], p.n) * move % Q).sum(-1)) % Q
    return dict(names=x["names"][:2] + (JUNK,), c=c, M=(x["M"] + 8 * (move * (p.lam[3] * b.rec["S"] % Q) % Q).ravel()) % Q, tags=tags)


def older_binding(x, b):
    """In the second signing, a true share of row 2 under the first binding and its challenge."""
    if len(b.past) < 2:
        return x
    ct, c = b.p.ring.challenge(b.p.file["pub"], b.past[0][0], b.att[x["names"][1]]["w1"])
    return dict(other_challenge(x, b, c), names=(H(b.past[0]), x["names"][1], ct))


def sum_names(which):
    """A corrupt coordinator signs a true sum under another name. The play wins if the signer opens its key with nobody named, or sends row 4 on false values."""
    def play(net):
        g = three(net)
        r = g.run([1, 3], n=12, lie={C: {("sum", 2): lambda x, b: dict(x, names=tuple(JUNK if i == which else v for i, v in enumerate(x["names"])))}})
        r.whole()
        return g.released(r) or r.end is not None and r.end[0] == "cert" and not settle(r)[0]
    return play


def early_start(r):
    x = r.bind(b"a")
    r.nodes[1].start(th=r.th, start=dict(step="start", frm=C, to="all", id=r.b.id, dg=r.b.dg2, body=(9, r.b.bound), root=None, sig=JUNK), bindings=x)
    r.sign(b"b")


def bind_again(y, r):
    r.nodes[1].bind(th=r.th, request=dict(r.seen["request!"], body=(b"m", 2 ** 63, 0)))
    return y


def same_start(y, r):
    r.nodes[1].start(th=r.th, start=r.seen["start!"]["start"], bindings=r.seen["start!"]["bindings"])
    return y


def second(r): r.sign(b"next")
def lie_on(a): return {("row", a): lambda x, b: dict(x, M=bump(x["M"]))}
def other_digest(x, r): return x | {3: {1: resign(r, x[3][1], dg=JUNK * 2)}}
def change_sum(y, r): return dict(sums=y["sums"] | {1: {1: plain_change(y["sums"][1][1], M=bump(y["sums"][1][1]["body"]["M"]))}})


TWO, A, B = "one attempt meets two challenges", b"a", b"b"
ROUNDS = [
    ("signed request", STUCK, [P(network, "request!", lambda m, r: dict(m, body=(m["body"][0], 2 ** 63, m["body"][2])))]),
    ("approved", "a signature on a message that no honest signer approved", [P(unapproved, ring="small"), P(unapproved, ring="full")]),
    ("counter", TWO, [P(split, script=[(1, B, 2, 0), (2, A, 1, 0), (1, A, 1, 0), (2, B, 2, 0), (1, A), (2, B)])]),
    ("index above spent", TWO, [P(split, script=[(1, A, 1, 0), (2, A, 1, 0), (1, A), (1, B, 2, 0), (2, B, 2, 0), (2, B)])]),
    ("latest binding", TWO, [P(split, script=[(1, A, 1, 0), (2, A, 1, 0), (1, B, 2, 0), (2, B, 2, 0), (1, A), (2, B)])]),
    ("equal bindings", TWO, [P(split, script=[(1, A, 1, 0), (2, B, 1, 0), (1, A), (2, B)])]),
    ("from first index", TWO, [P(split, script=[(1, A, 1, 0), (2, A, 1, 0), (1, A), (1, B, 2, 1), (2, B, 2, 1), (2, B)])]),
    ("unspent, from first index", KEY, [start_again]),
    ("unspent", STUCK, [P(network, "sum2!", same_start)]),
    ("not void", KEY, [void_start]),
    ("signed start", STUCK, [P(network, "none", None, after=early_start)]),
    ("raises the counter", STUCK, [P(network, "none", None, after=second)]),
    ("index above started", STUCK, [P(network, "none", None, after=second)]),
    ("starts no void", STUCK, [void_honest]),
    ("bindings at the coordinator", STUCK, [P(cheat, {"binding": lambda x, b: (b"other",) + x[1:]})]),
    ("keeps binding", "the message changes after row 1 has opened", [late_binding]),
    ("waits, keeps binding", KEY, [sum_again]),
    ("signed sum", STUCK, [P(network, "sum1!", change_sum)]),
    ("own attempt", STUCK, [P(old_sum, win=Group.stuck)]),
    ("attempt of a share", STUCK, [old_share]),
    ("names attempt", LEAD, [P(old_sum, win=names_honest)]),
    ("label receiver", LEAD, [handed_on]),
    ("own digest", STUCK, [P(cheat, lie_on(1), hook={"row1": other_digest})]),
    ("signed messages", STUCK, [P(network, "row1", lambda x, r: x | {3: {1: plain_change(x[3][1], M=bump(x[3][1]["body"]["M"]))}})]),
    ("challenge at the coordinator", STUCK, [P(cheat, {("row", 2): other_challenge})]),
    ("key of the coordinator", LEAD, [P(cheat, lie_on(3), win=names_honest), P(cheat, {("row", 2): lambda x, b: dict(x, tags=bump(x["tags"]))}, win=names_honest)]),
    ("salts from seed", STUCK, [P(cheat, lie_on(1))]),
    *[("sum of row %d" % a, FALSE, [P(false_sum, a)]) for a in (1, 2, 3)],
    ("sum of row 4", "an honest signer gives out values that the ideal verifier refuses", [P(false_sum, 4)]),
    ("public test", "row 4 opens on a rejected attempt", [no_test]),
    ("drop at certificate", FALSE, [dead_key]),
    ("two seeds", KEY, [one_seed]),
    ("fresh key seed", FALSE, [old_key]),
    ("pad for each tag", FALSE, [one_pad]),
    ("tag share for each tag", "the difference of two polynomials of the key", [one_tag_share]),
]
RULES_ROUNDS = [
    ("signed request", "rule 1: an unsigned request between binding and start; " + STUCK, [P(network, "start!", bind_again)]),
    ("challenge at the coordinator, binding of a share", "rule 12: neither challenge nor binding is tested on a share of an older binding; " + STUCK, [P(cheat, {("row", 2): older_binding}, after=second, win=ends_on_certificate)]),
]
IDLE_ROUNDS = [
    ("challenge at the coordinator", "the challenge at the coordinator, on a share that names an older binding", [P(cheat, {("row", 2): older_binding}, after=second)]),
    ("waits", "the order of rounds", [sum_again]),
    ("own binding", "the binding of a sum", [sum_names(0)]),
    ("own challenge", "the challenge of a sum", [sum_names(2)]),
    ("binding of a share", "the binding of a share", [P(cheat, {("row", 1): lambda x, b: dict(x, names=(JUNK,) + x["names"][1:])}, win=lambda g, r: g.stuck(r) or names_honest(g, r))]),
    ("names binding", "the binding under a signature", [P(old_sum, win=lambda g, r: g.stuck(r) or names_honest(g, r)), old_share]),
]
