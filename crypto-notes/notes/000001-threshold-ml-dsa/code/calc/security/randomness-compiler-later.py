"""Later corruption and stale copies: the table of section 6 of security/randomness.md, its weak labels and limits, and Limit E.

Run: python3 randomness-compiler-later.py
Models: the compiler, the link keys and the toy signer of _compiler.py, whose head says what is real. Unless a play says
otherwise party 0 is corrupt, party 1 is hit, and party 2 is good and falls after it has erased. A fall shows store, memory and
stored copies, and in events and controls alike the play then tries each value that it holds as a key, a KEM secret, coins or
a draw, and each tag that it has seen. A piece counts if it equals the true one. Each line holds on five seeds.
The clock of a process reads the true period and its view of the chain is whole, unless the play sets them.
"""
from _compiler import *

M = b"approved"


def world(seed, echo, keys="plain", corrupt=(0,), inside=False, **form):
    g = Game(seed, Form(Signer(), echo, keys=keys, **form))
    net = Net(g)
    g.approve(M, 0, 1, 2)
    return g, net, {i: net.corrupt(i) if i in corrupt else g.start(i, inside and i == 1) for i in range(3)}


def end(g, P):
    """The period ends for these processes."""
    [p.end() for p in P.values()]
    g.time += 1


def fork(g, net, p):
    """Two copies of a process of party 1 that has opened a session."""
    return g.is_piece(1, quotient(*net.drive({1: g.copy(p)}, M), *net.drive({1: g.copy(p)}, M)))


def late(seed, echo, keys, leak=None, corrupt=(0,), falls=(2,), **form):
    """Row 1. A copy after the commitment is stored. The others fall later. The piece and the stores of the others give a forgery."""
    g, net, P = world(seed, echo, keys, corrupt, **form)
    if leak == "draw":
        net.learn(g.supply(2))
    if keys != "lasting":
        net.link(P)
    if leak == "session":
        net.learn(g.supply(2))
    net.begin(P, M)
    seen = net.session(P, until=1)
    twin = g.copy(P[1])
    seen = net.session(P, start=2, seen=seen)
    if leak != "memory":
        end(g, P)
    [net.fall(j) for j in falls]
    piece = net.branch(twin, seen, M)
    assert not g.is_piece(1, piece) or g.forges(piece + sum(s["piece"] for s in net.stores.values()))
    return g.is_piece(1, piece)


def recorded(seed, keys):
    """Sealed. The copy answers on a false branch while party 2 stands, and ends. Only its recorded message is left at the fall."""
    g, net, P = world(seed, "seal", keys)
    if keys != "lasting":
        net.link(P)
    net.begin(P, M)
    seen = net.session(P, until=1)
    twin = g.copy(P[1])
    seen = net.session(P, start=2, seen=seen)
    _, w, commitment = net.other()
    twin.enter([commitment] + seen[1][1:])
    out = twin.enter([w] + seen[2][1:])
    end(g, P | {3: twin})
    net.fall(2)
    z = rows(net.read(twin, 3, None, out)[1])
    return g.is_piece(1, quotient(rows(seen[3][1]), net.challenge(M, seen[2])[1], z, net.challenge(M, [w] + seen[2][1:])[1]))


def substituted(seed, echo, drop, goal):
    """Row 2. While party 2 stands, party 1 is handed a ciphertext of the play under its name, or the true one if it refuses."""
    g, net, P = world(seed, echo, drop=drop)
    sent = net.hello(P)
    assert P[1].take(0, *sent[0][1]) and all(P[i].take(j, *sent[j][i]) for i in (0, 2) for j in P if j != i)
    assert P[1].take(2, *net.false(2, 1, None, 0)) or P[1].take(2, *sent[2][1])
    net.begin(P, M)
    stored, out = g.copy(P[1]) if goal == "piece" else None, P[1].enter()
    end(g, P)
    net.fall(2)
    return fork(g, net, stored) if stored else net.read(P[1], 1, None, out)[0]


def old_header(g, net, p, seen, string):
    """The process p of party 1 opens on the list of the run seen, with its own string, and meets another nonce of party 0."""
    net.begin({1: p}, M, strings={0: net.list[0], 1: string, 2: net.list[2]})
    first = net.round({1: p}, 1).get(1)
    return first == seen[1][1] and g.is_piece(1, net.branch(p, seen, M))


def resumed(seed, echo, drop, inside):
    """Row 3. A copy is stored after its ciphertexts and before its links. It resumes once, and is not copied again."""
    g, net, P = world(seed, echo, inside=inside, drop=drop)
    sent = net.hello(P)
    stored, beside = g.copy(P[1]), net.strings if net.strings[1] else None
    net.link(P, sent)
    net.begin(P, M, strings=beside)
    seen = net.session(P)
    end(g, P)
    net.fall(2)
    assert stored.take(0, *sent[0][1]) and stored.take(2, *net.false(2, 1, None, 0))
    return old_header(g, net, stored, seen, beside[1] if beside else stored.draw())


def drawn_again(seed, echo, drop, replay=False):
    """Row 4. No copy. In the next period the draw of the string returns. With replay the link draw returns too, on the old ciphertexts."""
    g, net, P = world(seed, echo, drop=drop)
    old = net.link(P)
    net.begin(P, M)
    seen = net.session(P)
    end(g, P)
    net.fall(2)
    if replay:
        g.again(1, 0)
    net.hello({1: P[1]})
    assert all(P[1].take(j, *(old[j][1] if replay else net.false(j, 1, None, 1))) for j in (0, 2))
    g.again(1, 1)
    return old_header(g, net, P[1], seen, P[1].draw())


def replayed(seed, echo, known, keys="plain", **form):
    """Row 5. In period 1 party 2 draws in secret, and party 1 is handed the ciphertext of period 0, or the new one if it refuses."""
    g, net, P = world(seed, echo, keys, **form)
    if known:
        net.learn(g.supply(2))
    old = net.link(P)
    end(g, P)
    sent = net.hello(P)
    P[1].take(2, *old[2][1])
    for i, j in itertools.permutations(P, 2):
        P[i].take(j, *sent[j][i])
    net.begin(P, M)
    stored = g.copy(P[1])
    end(g, P)
    net.fall(2)
    return fork(g, net, stored)


def two_periods(seed, echo, keys, drop=()):
    """Row 6. Nobody falls. Party 2 is copied after its string in period 0. In period 1 party 1 takes the old ciphertext and is copied."""
    g, net, P = world(seed, echo, keys, drop=drop)
    old = keys != "lasting" and net.link(P)
    string, stale = P[2].draw(), [g.copy(P[2]), g.copy(P[2])]
    end(g, P)
    if old:
        sent = net.hello({0: P[0], 1: P[1]})
        assert P[1].take(0, *sent[0][1]) and P[1].take(2, *old[2][1])
    net.begin({1: P[1]}, M, strings={2: string})
    [p.open(net.S, M, net.list) for p in stale]
    return g.is_piece(1, quotient(*(x for p in stale for x in net.drive({1: g.copy(P[1]), 2: p}, M))))


def returns(seed, echo, keys, again=True, restart=False, **form):
    """The link draw of party 2 returns unseen in the next period, or at a restart inside the period, and it falls before it erases."""
    g, net, P = world(seed, echo, keys, **form)
    net.link(P)
    net.begin(P, M)
    stored = g.copy(P[1])
    P[2].end() if restart else end(g, P)
    if again:
        g.again(2, 0)
    net.hello({2: P[2]})
    net.fall(2)
    return fork(g, net, stored)


def old_copy(seed, echo, linked, again=True, both=False, **form):
    """Numbered, with true clocks. A copy of party 2 from period 0 never runs and shows at the fall. Its link draw returns in period 1,
    and with both that of party 1 too."""
    g, net, P = world(seed, echo, "numbered", **form)
    sent = net.hello(P)
    if not linked:
        g.copy(P[2])
    net.link(P, sent)
    if linked:
        g.copy(P[2])
    end(g, P)
    if again:
        g.again(2, 0)
    if both:
        g.again(1, 0)
    net.link(P)
    net.begin(P, M)
    stored = g.copy(P[1])
    end(g, P)
    net.fall(2)
    return fork(g, net, stored)


def restart(seed, echo, ended, early):
    """Nobody is corrupt. Party 1 restarts inside a period and draws. With early the coordinator hands it the old ciphertexts of its peers.
    With ended the peers then end their period and draw again. True if the next session stalls."""
    g, net, P = world(seed, echo, corrupt=())
    sent = net.link(P)
    P[1] = g.start(1)
    sent |= net.hello({1: P[1]})
    for j in (0, 2) if early else ():
        P[1].take(j, *sent[j][1])
    if ended:
        end(g, {0: P[0], 2: P[2]})
        sent |= net.hello({0: P[0], 2: P[2]})
    for i, j in itertools.permutations(P, 2):
        if ended or i != 1:
            P[i].take(j, *sent[j][i])
    net.begin(P, M)
    return None in net.session(P, until=1)[1]


def meet(seed, echo, label, clock=None, height=None, repeat=False):
    """Lasting keys, and nobody falls. Party 1 is copied after its draw at time 0, or a second process draws the same value then.
    Party 2 is copied after its draw at time 3."""
    g, net, P = world(seed, echo, "lasting", label=label)
    if clock:
        g.set(P[1], clock=clock)
    strings, got = {1: P[1].draw()}, []
    if repeat:
        g.again(1, 0)
        (twin := g.start(1)).draw()
    ones = P[1], twin if repeat else g.copy(P[1])
    g.time = 3
    if height is not None:
        g.set(P[2], height=height)
    strings[2] = P[2].draw()
    for side in [{1: p, 2: q} for p, q in zip(ones, (P[2], g.copy(P[2])))]:
        net.begin(side, M, strings=strings)
        strings = dict(enumerate(net.list))
        got += net.drive(side, M)
    return g.is_piece(1, quotient(*got))


def any_label(seed, echo, label, falls):
    """Lasting keys. Party 1 is copied after its draw at time 0. Both processes open at time 3, on strings that the play labels as it likes."""
    g, net, P = world(seed, echo, "lasting", label=label)
    strings, got = {1: P[1].draw()}, []
    ones = P[1], g.copy(P[1])
    g.time = 3
    if falls:
        net.fall(2)
    for p in ones:
        net.begin({1: p}, M, strings=strings)
        strings = dict(enumerate(net.list))
        got += net.drive({1: p}, M)
    return g.is_piece(1, quotient(*got))


def take(net, p, own, j, period, coins=None):
    return p.take(j, *net.false(j, 1, own[j][0], period, coins))


def snapshot(seed, echo, keys, inside=True, same=True, stands=False, **form):
    """A snapshot from before its first step resumes twice in a later period. No process is copied after it resumes."""
    g, net, P = world(seed, echo, keys, inside=inside, **form)
    g.time, coins, strings, got = 1, net.learn([g.adversary.bytes(32), g.adversary.bytes(32)]), {}, []
    if stands:  # party 2 links to the first process and takes part beside it
        theirs = net.hello({2: P[2]})[2]
    else:
        net.fall(2)
    for first in (True, False):
        p = g.copy(P[1])
        own = net.hello({1: p})[1]
        assert take(net, p, own, 0, 1, coins[0] if same else None)
        if stands and first:
            assert P[2].take(1, *own[2]) and P[2].take(0, *net.false(0, 2, None, 1))
            strings[2] = P[2].draw()
        assert p.take(2, *theirs[1]) if stands else take(net, p, own, 2, 1, coins[1] if same else None)
        net.begin({1: p} | ({2: P[2]} if stands and first else {}), M, strings=strings)
        strings = {0: net.list[0], 2: net.list[2]}
        got += net.drive({1: p} | ({2: P[2]} if stands and first else {}), M)
    return g.is_piece(1, quotient(*got))


def speaks_for(seed, echo, keys, falls=True, forged=True, **form):
    """A process is stored before its links. After the fall it takes a ciphertext of the play, beside an old true string of party 2."""
    g, net, P = world(seed, echo, keys, **form)
    sent = net.hello(P)
    stored = g.copy(P[1])
    full = net.link(P, sent)
    string = P[2].draw()
    end(g, P)
    if falls:
        net.fall(2)
    assert stored.take(0, *full[0][1]) and (forged and take(net, stored, sent[1], 2, 0) or stored.take(2, *full[2][1]))
    net.begin({1: stored}, M, strings={2: string})
    return fork(g, net, stored)


def limit_e(seed, echo, keys, draw=True, clock=True, known=True, **form):
    """No copy. Party 1 restarts twice in period 1 on its old link draw and its old clock, and takes the recorded messages while party 2
    stands. Both restarts draw one value for the string, and their clocks keep them in the old period. In period 1 party 2 links
    on a secret draw, and its new string is on the list."""
    g, net, P = world(seed, echo, keys, **form)
    if known:
        net.learn(g.supply(2))
    old = net.link(P)
    end(g, P)
    net.link(P)
    strings, coins, ones = {2: P[2].draw()}, g.adversary.bytes(32), [g.start(1), g.start(1)]
    for p in ones:
        if draw or p is ones[1]:  # with no old draw the second restart repeats the draw of the first
            g.again(1, 0 if draw else 2)
        if clock:
            g.set(p, clock=0)
        own = net.hello({1: p})[1]
        if not (take(net, p, own, 0, 0 if clock else 1, coins) and p.take(2, *old[2][1])):
            return False
        if p is ones[1]:
            g.again(1, 3)
        net.begin({1: p}, M, strings=strings)
        strings = {0: net.list[0], 2: net.list[2]}
    end(g, P)
    net.fall(2)
    return g.is_piece(1, quotient(*net.drive({1: ones[0]}, M), *net.drive({1: ones[1]}, M)))


def past_coins(seed, drop, known=False):
    """No copy. Party 1 ends its session and falls. The goal is its old nonce."""
    g, net, P = world(seed, "wait", "lasting", drop=drop)
    if known:
        net.learn(g.supply(1))
    net.begin(P, M)
    net.session(P)
    end(g, P)
    kappa, node = net.fall(1)["store"]["kappa"], H("node", H("open", g.pk, net.S, M, net.list), None, None, {})
    net.learn(net.list)
    seeds = [v for x in sorted(net.known) for v in (x, F("seed", 1, kappa, x, None, None))]
    return any(g.is_nonce(P[1], g.form.base.sample(generator(F("coins", v, 1, node), "nonce"))) for v in seeds)


ALL = [("plain", False), ("numbered", False), ("numbered", True), ("confirmed", False), ("both", False), ("both", True)]
name = lambda keys, named: keys + (", coins name the period" if named else "")
for echo in ("wait", "seal"):
    say = lambda kind, text, play: show(kind, f"{echo}: {text}", play)
    say("event", "lasting keys, nobody corrupt at first, one old copy, both others fall later: forgery", lambda s: late(s, echo, "lasting", corrupt=(), falls=(0, 2)))
    say("control", "one of them never falls", lambda s: late(s, echo, "lasting", corrupt=(), falls=(0,)))
    say("control", "link keys, erased before the falls", lambda s: late(s, echo, "plain", corrupt=(), falls=(0, 2)))
    say("event", "row 1, a copy after the commitment, lasting keys: piece and forgery", lambda s: late(s, echo, "lasting"))
    say("event", "row 1, link keys, memory read before the erasure: piece and forgery", lambda s: late(s, echo, "plain", "memory"))
    say("event", "row 1, link keys, the link draw known: piece and forgery", lambda s: late(s, echo, "plain", "draw"))
    say("control", "row 1, link keys, erased before the fall", lambda s: late(s, echo, "plain"))
    say("control", "row 1, the same with the draw of the session known and the link draw secret", lambda s: late(s, echo, "plain", "session"))
    if echo == "seal":
        say("event", "row 1, a recorded branch in place of a stored copy, lasting keys: piece", lambda s: recorded(s, "lasting"))
        say("control", "row 1, the same with link keys", lambda s: recorded(s, "plain"))
        say("event", "row 2, a substituted ciphertext, no MAC: a recorded message opens", lambda s: substituted(s, echo, "mac", "message"))
        say("control", "row 2, with the MAC", lambda s: substituted(s, echo, (), "message"))
    say("event", "row 2, no MAC, with a stored copy: piece", lambda s: substituted(s, echo, "mac", "piece"))
    say("control", "row 2, with the MAC", lambda s: substituted(s, echo, (), "piece"))
    say("event", "row 3, a copy from before its links, the string sent beside the ciphertexts: piece", lambda s: resumed(s, echo, "string after links", False))
    say("event", "row 3, the source inside the copy, no links in the string: piece", lambda s: resumed(s, echo, "links in string", True))
    say("control", "row 3, the string after the links and on them, the source inside", lambda s: resumed(s, echo, (), True))
    say("control", "row 3, the source outside, no links in the string", lambda s: resumed(s, echo, "links in string", False))
    say("event", "row 4, the old string drawn again, no links in the string: piece", lambda s: drawn_again(s, echo, "links in string"))
    say("control", "row 4, links in the string", lambda s: drawn_again(s, echo, ()))
    say("control", "row 4, links in the string, the link draw returns and old ciphertexts are replayed", lambda s: drawn_again(s, echo, (), True))
    say("event", "row 5, an old ciphertext replayed, the earlier draw known: piece", lambda s: replayed(s, echo, True))
    say("control", "row 5, the earlier draw secret", lambda s: replayed(s, echo, False))
    say("control", "row 5, the period in MAC, coins and list", lambda s: replayed(s, echo, True, "numbered", named=True))
    say("event", "row 6, two parties copied in two periods, lasting keys: piece", lambda s: two_periods(s, echo, "lasting"))
    say("event" if echo == "seal" else "control", "row 6, one ciphertext in the link key: piece", lambda s: two_periods(s, echo, "plain", "both ciphertexts"))
    say("control", "row 6, both ciphertexts", lambda s: two_periods(s, echo, "plain"))
    say("event", "the link draw of the good party returns later: piece", lambda s: returns(s, echo, "plain"))
    say("control", "a new draw", lambda s: returns(s, echo, "plain", False))
    say("control", "the period in MAC, coins and list", lambda s: returns(s, echo, "numbered", named=True))
    say("event", "the same, where the draw returns at a restart before its number ends: piece", lambda s: returns(s, echo, "numbered", restart=True, named=True))
    for linked in (False, True):
        say("event", f"numbered, the draw returns, a copy from {'after' if linked else 'before'} the old links shows at the fall: piece", lambda s: old_copy(s, echo, linked))
        say("control", "a new draw", lambda s: old_copy(s, echo, linked, False))
        say("control", "coins name the period", lambda s: old_copy(s, echo, linked, named=True))
    say("control", "where links erase their secrets at once, the key of the old copy", lambda s: old_copy(s, echo, True, early_erasure=True))
    say("event", "the same, where the link draw of party 1 returns too: piece", lambda s: old_copy(s, echo, True, both=True, early_erasure=True))
    for kind, text, ended, early in (("event", "limit, a restart inside a period", False, False), ("control", "the peers have ended their period", True, False),
                                     ("event", "the same, where old ciphertexts were handed on before", True, True)):
        show(kind, f"{echo}: {text}", lambda s: restart(s, echo, ended, early), words=("the session stalls", "it runs"))
    say("event", "no label, copies from two times meet in one session: piece", lambda s: meet(s, echo, None))
    say("event", "no label, a repeated draw in place of the first copy: piece", lambda s: meet(s, echo, None, repeat=True))
    for label in ("window", "block"):
        say("control", f"a {label} in the string", lambda s: meet(s, echo, label))
        say("event", f"a {label}, the good party falls later and tags under the old label: piece", lambda s: any_label(s, echo, label, True))
        say("control", f"a {label}, it stands", lambda s: any_label(s, echo, label, False))
    say("event", "a window, the clock set forward at the first draw: piece", lambda s: meet(s, echo, "window", clock=3))
    say("event", "a block, the view of the chain held back at the second draw: piece", lambda s: meet(s, echo, "block", height=0))
    for keys, named in ALL:
        say("event", f"limit, {name(keys, named)}: a snapshot with its source resumes twice after all others fell: piece", lambda s: snapshot(s, echo, keys, named=named))
    say("control", "the source outside the snapshot", lambda s: snapshot(s, echo, "plain", inside=False))
    say("control", "other ciphertexts at the second resumption", lambda s: snapshot(s, echo, "plain", same=False))
    say("control", "one peer stands", lambda s: snapshot(s, echo, "plain", stands=True))
    for keys, named in ALL[1:]:
        say("event", f"limit, {name(keys, named)}: the link draw of the good party known: piece and forgery", lambda s: late(s, echo, keys, "draw", named=named))
        say("control", "its draw secret", lambda s: late(s, echo, keys, named=named))
    for label in ("window", "block"):
        say("event", f"lasting keys and a {label}, with no draw known: piece and forgery", lambda s: late(s, echo, "lasting", label=label))
    for keys, named in ALL:
        say("event", f"{name(keys, named)}: a ciphertext of the play after the fall, beside an old true string: piece", lambda s: speaks_for(s, echo, keys, named=named))
        say("control", "the true ciphertext", lambda s: speaks_for(s, echo, keys, forged=False, named=named))
    say("control", "both: party 2 stands", lambda s: speaks_for(s, echo, "both", falls=False))
    for keys, named in ALL:
        say("event", f"Limit E, {name(keys, named)}: old draw and old clock at party 1: piece", lambda s: limit_e(s, echo, keys, named=named))
    say("control", "both: the old draw alone", lambda s: limit_e(s, echo, "both", clock=False))
    say("control", "both: the old clock alone", lambda s: limit_e(s, echo, "both", draw=False))
    say("control", "both: the old draw of party 2 secret", lambda s: limit_e(s, echo, "both", known=False))
show("event", "coins from the own key with no seed, a later read of the disk: the old nonce", lambda s: past_coins(s, "seed"))
show("control", "coins from a seed on a secret draw", lambda s: past_coins(s, ()))
show("event", "coins from a seed on a known draw: the old nonce", lambda s: past_coins(s, (), True))
