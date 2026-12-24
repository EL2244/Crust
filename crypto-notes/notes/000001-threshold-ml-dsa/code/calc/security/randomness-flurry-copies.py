"""Copied processes, returns and repeated draws against Flurry (security/randomness-local.md, section on Flurry), on the parties of _flurry_rules.py.

Run: python3 randomness-flurry-copies.py   (about two minutes)

There are five makers and T = 3. Sizes are those of the specification, and so is the budget unless a row names B. A copy is a second process on the memory of the first, which the adversary cannot read.
Applications approve each session and each gift that they are asked for. Cases A and B and the good signer are those of the table in the text.
A forgery is a signature under the certified key, for the stock verifier, on a message that no application approved. Pair keys are drawn in place of the pairing.
"""
from _flurry_plays import *

M = b"approved"
def start(net, bad=(4, 5), terms=TERMS, **more): g = Group(net, bad=bad, **more); return g, g.key(terms=terms)
def ask(g, k, c, who=None, salt=None, shift=0): return (s := bind_to(g, k, c, M, salt, shift, who)) and collect(g, k, s)
def gives_key(g, k, one, two): return forged(g, k.cert, key_from(g, k, 1, share_from(g, k, one, two, 1)))


# ---- case A: two corrupt signers and one hit ----
def copied(net, event):
    """Party 1 is copied after Commit. The two requests differ in the sum alone."""
    g, k = start(net)
    c, salt = begin(g, k, b(1, 4, 5)), net.fresh(32)
    twin = g.host[1].twin() if event else g.host[1]
    return gives_key(g, k, ask(g, k, c, salt=salt), ask(g, k, c, {1: twin}, salt, 700))


def returned(net):
    """The same at a host that keeps the count: its memory returns to the state after Commit."""
    g, k = start(net, counts=True)
    c = begin(g, k, b(1, 4, 5))
    image = g.host[1].snapshot()
    one = ask(g, k, c)
    g.host[1].restore(image)
    return gives_key(g, k, one, ask(g, k, c))


def restart(seed=True, epoch=True, salt=True, counts=False, gain="forgery"):
    """Party 1 starts, enters, takes gifts and signs once, and all this twice. Each flag says what repeats at the second start.
    Party 2 gives once for each invitation, so an invitation that repeats is funded by the old gift alone."""
    def play(net):
        g, k = start(net, counts=counts)
        h, tape, first, seen, given = g.host[1], net.fresh(8), net.fresh(32), [], {}
        for again in (False, True):
            h.start(8 if again and not epoch else 7)
            h.source = lambda draw=random.Random(net.fresh(8) if again and not seed else tape).randbytes: draw(64)
            if not (inv := g.enter(k, 1, None if again and not salt else first)): return False
            if again and gain == "gift":
                take(g, k, 1, inv, [*given.values()] + [false_gift(g, k, j, 1, inv) for j in (4, 5)])
                return spare(g, k, 1) == 5000 * UNIT
            given[inv] = given.get(inv) or g.give(k, 2, k.at[2], 1, inv, 5000 * UNIT)
            take(g, k, 1, inv, [given[inv]] + [false_gift(g, k, j, 1, inv) for j in (4, 5)])
            seen.append(session(g, k, b(1, 4, 5)))
        assert all(s and s.whole for s in seen) or counts
        return gives_key(g, k, *seen)
    return play
def versus(hit, control): return lambda net, event: (hit if event else control)(net)


def stuck(how):
    """The source of party 1 gives one value for ever once the key is made. No process is copied or started again."""
    def play(net):
        g, k = start(net)
        g.host[1].source, salt = lambda seed=net.fresh(): seed, net.fresh(32)
        def enter():
            old, inv = k.at[1], g.enter(k, 1, salt)
            take(g, k, 1, inv, [g.give(k, 1, old, 1, inv, spare(g, k, 1, state=old))])
        if how == "two enters": enter()
        one = session(g, k, b(1, 4, 5))
        if how != "two commits": enter()
        return gives_key(g, k, one, session(g, k, b(1, 4, 5)))
    return play


def early(net, event):
    """Party 1 is copied before Commit, and both commit on one seed or on two."""
    g, k = start(net)
    if event: g.host[1].source = lambda seed=net.fresh(): seed
    twin = g.host[1].twin()
    return gives_key(g, k, session(g, k, b(1, 4, 5)), session(g, k, b(1, 4, 5), who={1: twin}))


def shut(net):
    """Gated form, place 5 corrupt. Party 1 is copied after Commit, and the two branches bind two requests that party 2 never sees.
    The move works if a reply shows the opening, or if both hide it under one pad."""
    g, k = start(net, bad=(5,), terms=GATED)
    c, got = g.commit(k, S := b(1, 2, 5)), []
    for h in (g.host[1].twin(), g.host[1]):
        mu, _, request = g.request(k, S, c, b"", M)
        h.approve(k.at[1], b"", M)
        cd = G("content", k.kid + mu + c.lab + request).read(64)
        reply = h.reveal(k.by, k.at[1], c.name, request, b"", M)
        got += [reply[:48], xor(reply, G("gate", g.host[5].mem.K[1] + cd + both(1, 5)).read(144))[:48]]
    return any(unpads(k.kid, 1, op, k.row, c.lab)[0] == c.made[0][:64] for op in got) or got[1] == got[3]


def relabel(net):
    """Gated form. Party 1 is copied before Commit, its source repeats, and the copy commits on another label."""
    g, k = start(net, terms=GATED)
    g.host[1].source = lambda seed=net.fresh(): seed
    twin = g.host[1].twin()
    return gives_key(g, k, g.session(k, b(1, 4, 5), M), g.session(k, b(1, 4, 5), M, who=g.host | {1: twin}))


# ---- case B: nobody corrupt and all hit, against one good signer ----
def matching(net, k, S, mu, lists):
    """Salts for two requests whose rotations differ by one amount at all places, and the number of salts tried."""
    seen, n = [{} for _ in lists], 0
    while True:
        for j, F in enumerate(lists):
            rot = spin(k.kid, mu, S, F, salt := net.fresh(32))
            n, shape = n + 1, tuple((e - rot[0]) % 512 for e in rot)
            if shape in seen[-1 - j]: return [seen[0][shape], salt] if j == len(lists) - 1 else [salt, seen[1][shape]], n
            seen[j][shape] = salt


def two_uses(size):
    """All signers are copied after Commit, or all but party 2, which commits anew. The coordinator subtracts the two sums of responses."""
    def play(net, event):
        g, k = start(net, bad=())
        c = begin(g, k, S := k.D[:size])
        twins, other = {i: g.host[i].twin() for i in S if event or i != 2}, c if event else renewed(g, k, c, 2)
        digests = lambda x: b"".join(m[:64] for m in x.made)
        salts, _ = matching(net, k, S, R.mu_of(H(k.pk, 64), b"", M), [digests(c)] if event else [digests(c), digests(other)])
        one, two = ask(g, k, c, salt=salts[0]), ask(g, k, other, twins, salts[1])
        assert one.whole and two.whole and len({(two.g[i] - one.g[i]) % 512 for i in S}) == 1
        turn_by = (two.g[1] - one.g[1]) % 512
        return forged(g, k.cert, divide(X(turn_by, one.bare) - two.bare, X(turn_by, one.ch[3]) - two.ch[3]))
    return play
def salts_tried(size, seed): net = Net(seed); return matching(net, Obj(kid=net.fresh()), bytes(range(1, size + 1)), net.fresh(), [net.fresh(64 * size)])[1]


def published(net, event):
    """Gated form. Signers 1, 2 and 3 are copied after Commit, or only 1 and 3. A reader holds the key, its certificate and the signatures alone.
    A good party 2 refuses a second Reveal and a second Commit on the label, so no second signature comes."""
    g, k = start(net, bad=(), terms=GATED)
    c = g.commit(k, S := b(1, 2, 3))
    runs = [g.host | {i: g.host[i].twin() for i in S if event or i != 2} for _ in range(3)]
    sigs = [s.sig for n, who in enumerate(runs) if (s := g.session(k, S, b"message %d" % n, c=c, who=who)) and s.sig][:2]
    if len(sigs) < 2: return g.host[2].commit(k.by, k.at[2], "again", c.ask) is not None
    (c1, z1), (c2, z2) = [(R.SampleInBall(s[:48]), R.GAMMA1 - unpack(s[48:3248], 20)) for s in sigs]
    for a, e in ((a, e) for a in range(16) for e in range(16)):
        d = z1 - z2
        d[0, a], d[0, e] = d[0, a] - 1, d[0, e] + 1 - (a == e)
        if R.size(s1 := divide(d, c1 - c2)) < 1 << 13: return forged(g, k.cert, s1)
    return False


def beside_good(replay):
    """Party 1 is copied after Commit, and place 5 is corrupt. Place 2 is corrupt too, or party 2 is good: it commits anew, or its old opening is replayed and it is not asked."""
    def play(net, event):
        g, k = start(net, bad=(2, 5) if event else (5,))
        c = begin(g, k, b(1, 2, 5))
        twin = g.host[1].twin()
        one = ask(g, k, c)
        two = ask(g, k, c, {1: twin}) if event else replayed(g, k, c, one, twin) if replay else ask(g, k, renewed(g, k, c, 2), {1: twin})
        assert 1 in one.z and 1 in two.z
        return same(share_from(g, k, one, two, 1), g.host[1].secret(k.at[1]).share)
    return play
def replayed(g, k, c, one, twin):
    mu, rot, request = g.request(k, c.S, c, b"", M)
    twin.approve(k.at[1], b"", M)
    twin.reveal(k.by, k.at[1], c.name, request, b"", M)
    z = twin.answer(k.by, k.at[1], c.name, one.ops)
    return Obj(c=c, S=c.S, mu=mu, g=dict(zip(c.S, rot)), request=request, ch=g.challenge(k, mu, b"", request, one.ops), z={1: unpack(z, 23)})


# ---- ledgers ----
def branches(net, event):
    """Each honest maker is copied twice between sessions, with fresh sources. The figure is the leak over B."""
    g, k = start(net, B=9000)
    m = Meter(g, k)
    for i in (1, 2, 3):
        for h in [g.host[i].twin() if event else g.host[i] for _ in range(3)]: drain(g, k, b(i, 4, 5), m, who={i: h})
    return m.over()


def invited(net, event):
    """Party 1 hands its ledger to a new process. Then it starts seven more times on the same epoch and seed of Enter, with fresh seeds for nonces. The salt repeats, or is new."""
    g, k = start(net, B=9000)
    m, h, seed, salt, entry = Meter(g, k), g.host[1], net.fresh(), net.fresh(32), None
    old, state, whole = h.twin(), k.at[1], spare(g, k, 1)  # the old process, which gives once and ends
    for _ in range(8):
        h.start(7)
        h.source = lambda: seed
        inv, h.source = g.enter(k, 1, salt if event else None), net.fresh
        take(g, k, 1, inv, [entry := entry or g.give(k, 1, state, 1, inv, whole, old)])
        drain(g, k, b(1, 4, 5), m)
    return m.over()


def gives_again(net):
    """At a host that keeps the count, the memory of party 1 returns eight times to the state after Finish, and gives its ledger to new processes of party 2."""
    g, k = start(net, B=9000, counts=True)
    m, image, whole = Meter(g, k), g.host[1].snapshot(), spare(g, k, 1)
    for _ in range(8):
        g.host[1].restore(image), g.host[2].start()
        inv = g.enter(k, 2)
        take(g, k, 2, inv, [g.give(k, 1, k.at[1], 2, inv, whole)] + [false_gift(g, k, j, 2, inv) for j in (4, 5)])
        drain(g, k, b(2, 4, 5), m)
    return m.over()


check("the hosts give the bytes of the vector file", vectors())
table([
    ("A: two responses on one nonce give the share, and a forgery", ("a copy after Commit", "no copy"), copied),
    ("A: the same after a return, at a host with the count", "count at reveal", returned),
    ("A: a restart brings invitation, gift and nonce back, and gives a forgery", ("bytes, epoch and salt repeat", "new bytes"), versus(restart(), restart(seed=False))),
    ("A: the same", ("bytes, epoch and salt repeat", "a new epoch"), versus(restart(), restart(epoch=False))),
    ("A: the same", ("bytes, epoch and salt repeat", "a new salt"), versus(restart(), restart(salt=False))),
    ("A: the old gift alone funds the second state", ("bytes, epoch and salt repeat", "a new salt"), versus(restart(gain="gift"), restart(salt=False, gain="gift"))),
    ("A: bytes and salt repeat, and the epoch is new", "epoch in the draw", restart(epoch=False)),
    ("A: bytes and epoch repeat, and the salt is new", "salt in the invitation", restart(salt=False)),
    ("A: all three repeat at a host with the count", "count at enter, count at reveal", restart(counts=True)),
    ("A: a stuck source, two Commits of one state", "counter in the draw", stuck("two commits")),
    ("A: a stuck source, a finished state and an entered one", "life in the draw", stuck("one enter")),
    ("A: a stuck source, two entered states on one salt", "count in the draw", stuck("two enters")),
    ("A: a copy before Commit draws the same token, which gives a forgery", ("the seed repeats", "fresh seeds"), early),
    ("A, gated: a copy before Commit on a repeated seed and another label", "label in the draw", relabel),
    ("gated, place 5 corrupt and party 2 good: two branches bind two requests, and the opening shows", "gates", shut),
    ("B: two uses at three signers give a forgery", ("all are copied", "party 2 is good"), two_uses(3)),
    ("B: the same at four signers", ("all are copied", "party 2 is good"), two_uses(4)),
    ("B, gated: two published signatures give a forgery", ("all are copied", "party 2 is good, and no second signature comes"), published),
    ("A: the subtraction shows the share of the copied party 1", ("places 2 and 5 are corrupt", "party 2 is good and commits anew"), beside_good(False)),
    ("A: the same", ("places 2 and 5 are corrupt", "party 2 is good and its old opening is replayed"), beside_good(True)),
])
for size, n in ((3, 60), (4, 40), (5, 8)):
    mean = np.mean(spread(salts_tried, [(size, s) for s in range(n)]))
    check("salts for two uses at %d signers, mean of %d searches: %.0f, which is %.2f times 512^((|S| - 1)/2); a birthday search gives 1.25" % (size, n, mean, mean / 512 ** (size / 2 - .5)), .8 < mean / 512 ** (size / 2 - .5) < 1.8)
figures([
    ("leak over B = 9,000 when three honest makers sign beside two corrupt ones", ("three branches of each", "no copy"), branches, 1.8, 1),
    ("leak over B = 9,000 from one ledger of a third", ("the invitation repeats eight times", "a new salt each time"), invited, 1.5, .34),
    ("leak over B = 9,000 from eight returns of a giver, at a host with the count", "count at give", gives_again, 1.5, .34),
])
end()
