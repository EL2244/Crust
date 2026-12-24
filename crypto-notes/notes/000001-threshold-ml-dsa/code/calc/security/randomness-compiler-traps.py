"""The traps of the compiler, Corollary 3 and Theorems 4 to 6 of security/randomness.md (section 4).

Run: python3 randomness-compiler-traps.py
Models: the compiler and the toy signer of _compiler.py, whose head says what is real. Unless a play says otherwise there are
three signers: party 0 is corrupt, party 1 is hit and party 2 is good. A piece counts if it equals the true one, and a forgery
if the stock verifier takes it. An event drops the named rule or lies outside the theorem, and its control makes the same move
under the rule. Events and controls hold on five seeds, but for those on quorums of a disclosure, which run on one.
The signer of Theorem 6 runs with no compiler, and its proof is ideal.
"""
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PrivateKey

from _compiler import *

M, M2 = b"approved", b"approved too"


def world(seed, form, corrupt=(0,), approve=True, **game):
    g = Game(seed, form, **game)
    net = Net(g)
    P = {i: net.corrupt(i) if i in corrupt else g.start(i) for i in range(form.m)}
    if approve:
        g.approve(M, *P)
    return g, net, P


def nonce(net, i, seed, node):
    """The nonce that the code forms from this seed at this node."""
    return net.form.base.sample(generator(F("coins", seed, i, node), "nonce"))


def first_node(net, request):
    return H("node", H("open", net.game.pk, net.S, request, net.list), None, None, {})


def from_nonce(net, y, seen):
    """The piece from a nonce and the response on it."""
    return divide(rows(seen[3][1]) - y, net.challenge(M, seen[2])[1])


def honest(seed, echo):
    """Nobody is corrupt or hit. True if the stock verifier takes the signature."""
    g, net, P = world(seed, Form(Signer(), echo), ())
    net.begin(P, M)
    seen = net.session(P)
    return g.yes(M, net.signature(M, seen[2], seen[3])) == {0, 1, 2}


# Draws need labels.
def old_bytes(seed, echo, drop, draws):
    """No copy. After an honest run party 1 restarts, and its source serves the bytes of the old seed first."""
    g, net, P = world(seed, Form(Signer(), echo, draws=draws, drop=drop))
    net.begin(P, M)
    seen, node, string = net.session(P), first_node(net, M), net.list[1][1]
    if draws == 2:
        g.again(1, 1)
        string = g.start(1).draw()[1]
    return g.is_piece(1, from_nonce(net, nonce(net, 1, string, node), seen))


class Offers(Process):
    """The keys of tags to a party come from its seed, one for each peer, and go to the peer under its pair key."""

    CALLS = Process.CALLS + ("offer", "accept")

    def offer(self, S):
        z, out = self.mem["session"], {}
        name = lambda j: S.index(j) if not self.form.keeps("names") else j if self.form.names == "peer" else (S.index(j), S)
        z["inn"] = {j: F("key for a peer", z["seed"], name(j)) for j in S if j != self.i}
        return {j: xor(k, F("offer", self.store["pair"][j], self.i, j, z["string"], S)) for j, k in z["inn"].items()}

    def accept(self, S, request, strings, offers):
        z, node = self.mem["session"], self.open(S, request, strings)
        z["keys"] = {j: dict(inn=z["inn"][j], out=xor(x, F("offer", self.store["pair"][j], j, self.i, strings[S.index(j)], S))) for j, x in offers.items()}
        return node


def index_moves(seed, echo, drop, names="peer"):
    """Party 2 is corrupt, party 1 is copied after its draw, and the groups (1, 2, 3) and (0, 1, 2) each hold a good party.
    The third place is that of the good party 3 in the first group and that of party 2 in the second, whose key plays no part."""
    g = Game(seed, Form(Signer(holders=(1, 2, 3)), echo, drop=drop, process=Offers), parties=4)
    net, S, other, g.form.names = Net(g), (1, 2, 3), (0, 1, 2), names
    g.approve(M, *S)
    P = {1: g.start(1), 2: net.corrupt(2), 3: g.start(3)}
    net.mine.clear()  # the tags of party 2 are formed under the key that it is offered
    net.S, net.list = S, [p.draw() for p in P.values()]
    net.learn(xor(g.copy(P[1]).offer(other)[2], F("offer", P[2].store["pair"][1], 1, 2, net.list[0], other)))
    offers = {i: p.offer(S) for i, p in P.items()}
    for i, p in P.items():
        p.accept(S, M, net.list, {j: offers[j][i] for j in S if j != i})
    net.learn(P[2].mem)
    seen = net.session(P, until=1)
    twin = g.copy(P[1])
    seen = net.session(P, start=2, seen=seen)
    _, w, commitment = net.other()
    net.round({1: twin}, 2, [seen[1][0], commitment, seen[1][2]])
    ws = [seen[2][0], w, seen[2][2]]
    z = net.round({1: twin}, 3, ws).get(1)
    return g.is_piece(1, quotient(rows(seen[3][0]), net.challenge(M, seen[2])[1], rows(z), net.challenge(M, ws)[1]))


# A disclosure needs the echo too.
class Disclosing(Signer):
    """Round 3 may name a signer whose opening is false. Then a party shows its nonce in place of a response, on h2 tags.
    Openings carry no proof of their sender, so the coordinator alone can ask."""

    def __init__(self, h2):
        super().__init__()
        self.h2 = h2

    def quorum(self, r, common):
        return self.h2 if isinstance(common, dict) else None

    def fits(self, p, r, common, private):
        if r == 3 and isinstance(common, dict):
            return set(common) == {"list", "named"} and common["named"] in range(p.form.m) and super().fits(p, r, common["list"], private)
        return super().fits(p, r, common, private)

    def size(self, p, r, common):
        return super().size(p, r, common) + (32 * (p.form.m - 1) if isinstance(common, dict) and not p.form.keeps("tag keys stay") else 0)

    def public(self, p, r, common, private):
        if not isinstance(common, dict):
            return super().public(p, r, common, private)
        j = common["named"]
        return dict(verdict=H("commit", common["list"][j]) != p.mem["session"]["state"]["commitments"][j])

    def run(self, p, r, common, private, public, coins):
        if not isinstance(common, dict):
            return super().run(p, r, common, private, public, coins)
        z = p.mem["session"]
        keys = b"" if p.form.keeps("tag keys stay") else b"".join(k["inn"] for k in z["keys"].values())
        return z["state"]["y"].astype("<i4").tobytes() + keys if public["verdict"] else None


def disclosure(m, corrupt, copied, h1, h2, seed=0):
    """The good parties are split in each way between the branch of the response and that of the disclosure.
    The false opening is that of party 0 if it is corrupt, and else that of the last party."""
    for cut in range(corrupt + copied, m + 1):
        g, net, P = world(seed, Form(Disclosing(h2), m=m, h=h1), range(corrupt))
        net.begin(P, M, tuple(range(m)))
        seen, hit = net.session(P, until=2), range(corrupt, corrupt + copied)
        twins = {i: g.copy(P[i]) for i in hit} | {i: P[i] for i in range(cut, m)}
        z = net.round({i: P[i] for i in range(cut)}, 3, seen[2])
        named = 0 if corrupt else m - 1
        y = net.round(twins, 3, dict(list=[net.other()[1] if j == named else w for j, w in enumerate(seen[2])], named=named))
        if z.get(hit[0]) and y.get(hit[0]) and g.is_piece(hit[0], divide(rows(z[hit[0]]) - rows(y[hit[0]]), net.challenge(M, seen[2])[1])):
            return True
    return False


def keys_shown(seed, echo, drop):
    """All three disclose after a false opening of party 0. A copy of party 1 is then led to its response."""
    g, net, P = world(seed, Form(Disclosing(3), echo, drop=drop))
    net.begin(P, M)
    seen = net.session(P, until=2)
    twin = g.copy(P[1])
    shown = net.round(P, 3, dict(list=[net.other()[1]] + seen[2][1:], named=0))[1]
    net.learn([shown[at:at + 32] for at in range(4 * L * N, len(shown), 32)])
    z = net.round({1: twin}, 3, seen[2]).get(1)
    return z is not None and g.is_piece(1, divide(rows(z) - rows(shown[:4 * L * N]), net.challenge(M, seen[2])[1]))


# Tags identify no cheater.
def false_tag(seed, lie):
    """Nobody is hit. The waiting party 1 gets the tags of round 1, that of party 0 false. True if it stays silent."""
    g, net, P = world(seed, Form(Signer()))
    net.begin(P, M)
    tags = {i: p.enter()["tags"] for i, p in P.items()}
    return P[1].release([(0, g.adversary.bytes(32) if lie else tags[0][1]), (2, tags[2][1])]) is None


class Signs(Process):
    """Beside its tags it signs session, round and node under an identity key."""

    CALLS = Process.CALLS + ("identity",)
    key = lambda self: MLDSA65PrivateKey.from_seed_bytes(F("identity", self.store["kappa"]))
    identity = lambda self: self.key().public_key().public_bytes_raw()

    def enter(self, *a):
        out, z = super().enter(*a), self.mem["session"]
        return out and dict(out, echo=((z["name"], z["round"], z["node"]), self.key().sign(enc((z["name"], z["round"], z["node"])))))


def valid(p, text, signature):
    try:
        MLDSA65PublicKey.from_public_bytes(p.identity()).verify(signature, enc(text))
    except InvalidSignature:
        return False
    return True


def two_echoes(seed, copied):
    """Party 1 is asked for round 2 on two lists. True if two valid echoes of one session and round on two nodes name it."""
    g, net, P = world(seed, Form(Signer(), process=Signs))
    net.begin(P, M)
    first = net.session(P, until=1)[1]
    got = [p.enter(x) for p, x in ((g.copy(P[1]) if copied else P[1], first), (P[1], [net.other()[2]] + first[1:]))]
    echoes = [x["echo"] for x in got if x and valid(P[1], *x["echo"])]
    return len({text[:2] for text, _ in echoes}) < len({text for text, _ in echoes})


def framed(seed, signed):
    """Nobody is hit. Party 0 shows the echo of party 1 in round 1 and forms a second one on another node, under the keys that it holds.
    True if a third party accepts both: tags under the pair key that party 0 shows, or signatures under the identity key of party 1."""
    g, net, P = world(seed, Form(Signer(), process=Signs))
    net.begin(P, M)
    out, key, node = P[1].enter(), P[0].store["pair"][1], g.adversary.bytes(48)
    if not signed:
        return all(t == g.form.tag(key, 1, 0, x) for x, t in ((out["node"], out["tags"][0]), (node, g.form.tag(key, 1, 0, node))))
    (text, signature), false = out["echo"], (net.name, 1, node)
    return valid(P[1], text, signature) and any(valid(P[1], false, x) for x in (signature, P[0].key().sign(enc(false))))


# A party that leaves early.
def leaves(seed, echo, after, last_tag):
    """The good party is a helper with no piece, which tags up to the round last_tag. Party 1 is copied after the round named after.
    The message is bound first if this is round 1, and else it comes in round 3, with two approvals."""
    g, net, P = world(seed, Form(Signer("bound" if after == 1 else "ahead", helper=2, last_tag=last_tag), echo))
    g.approve(M2, 1)
    net.begin(P, M if after == 1 else b"prepare")
    seen = net.session(P, until=after)
    twin = g.copy(P[1])
    seen = net.session(P, M, start=after + 1, seen=seen)
    piece = net.branch(twin, seen, M, None if after == 1 else M2)
    assert not g.is_piece(1, piece) or g.forges(piece + P[0].store["piece"])
    return g.is_piece(1, piece)


# Corollary 3.
def two_bytes(seed, echo, message):
    """The build of party 1 leaves out the two bytes. It approves 0, 0, M, and party 2 approves M. The play tries each request at each party,
    in up to four sessions, since a few sums need too many hints."""
    for mine, theirs, n in itertools.product((b"\0\0" + M, M), (b"\0\0" + M, M), range(4)):
        g, net, P = world(10 * seed + n, Form(Signer(message), echo), approve=False, slips={1: ["no prefix"]})
        g.approve(b"\0\0" + M, 1), g.approve(M, 2)
        ask = {0: theirs, 1: mine, 2: theirs}
        if message == "private":
            net.begin(P, b"open")
            first = net.round(P, 1, each={i: dict(private=x, digests=[H("private", y) for y in ask.values()]) for i, x in ask.items()})
        else:
            net.S, net.list = (0, 1, 2), [p.draw() for p in P.values()]
            [p.open(net.S, ask[i], net.list) for i, p in P.items()]
            first = net.round(P, 1)
        if len(first) == 3:
            seen = net.session(P, start=2, seen={1: list(first.values())})
            if g.yes(M, net.signature(M, seen[2], seen[3])) == {2}:
                return True
    return False


def two_builds(seed, echo, drop):
    """A copy of party 1 takes the build that leaves out the two bytes, and meets the same input of round 3."""
    g, net, P = world(seed, Form(Signer(), echo, drop=drop))
    net.begin(P, M)
    seen = net.session(P, until=2)
    twin = g.copy(P[1])
    g.slip(twin, "no prefix")
    seen = net.session(P, start=3, seen=seen)
    c = challenge(shake256(shake256(g.pk, 64) + M, 64), high(sum(map(rows, seen[2])) % Q))[1]
    return g.is_piece(1, quotient(rows(seen[3][1]), net.challenge(M, seen[2])[1], rows(net.round({1: twin}, 3, seen[2]).get(1)), c))


class Audited(Signer):
    """Round 4 names a signer. If its opening in round 3 was false, nobody has responded, and a party shows its nonce."""

    rounds = 4

    def fits(self, p, r, common, private):
        return super().fits(p, r, common, private) if r < 4 else common in range(p.form.m)

    def public(self, p, r, common, private):
        state = p.mem["session"]["state"]
        if r == 3:
            state["openings"] = common
        if r < 4:
            return super().public(p, r, common, private)
        return dict(verdict="no check" in p.slips or H("commit", state["openings"][common]) != state["commitments"][common])

    def run(self, p, r, common, private, public, coins):
        return super().run(p, r, common, private, public, coins) if r < 4 else p.mem["session"]["state"]["y"] if public["verdict"] else None


def audit(seed, echo, drop, builds=(1,)):
    """No copy. After an honest run the coordinator names party 0, whose opening was true."""
    g, net, P = world(seed, Form(Audited(), echo, drop=drop), slips={i: ["no check"] for i in builds})
    net.begin(P, M)
    seen = net.session(P)
    y = rows(net.round(P, 4, 0).get(1))
    return g.is_nonce(P[1], y) and g.is_piece(1, from_nonce(net, y, seen))


def secret_part(seed, echo, slip):
    """Under all rules. A copy of party 1 meets the true input of round 3 and suffers the slip there."""
    g, net, P = world(seed, Form(Signer(), echo))
    net.begin(P, M)
    seen = net.session(P, until=2)
    twin = g.copy(P[1])
    if slip:
        g.slip(twin, slip)
    seen = net.session(P, start=3, seen=seen)
    gap, c = rows(seen[3][1]) - rows(net.round({1: twin}, 3, seen[2])[1]), net.challenge(M, seen[2])[1]
    return any(g.is_piece(1, divide(gap, 2 * c * (np.arange(N) == k))) for k in np.flatnonzero(c))


def no_nonce(seed, echo, slip, program=False):
    """Under all rules, with no copy. The goal is the last polynomial of the piece. Party 0 takes the build of party 1."""
    g, net, P = world(seed, Form(Signer(), echo, program=program), slips={0: slip, 1: slip})
    net.begin(P, M)
    seen = net.session(P)
    return seen[3][1] is not None and g.is_piece(1, divide(rows(seen[3][1]), net.challenge(M, seen[2])[1])[-1], row=-1)


def upgrade(seed, echo, program):
    """Nobody is corrupt or hit. Party 1 runs a new build that computes the same values. True if the session stalls."""
    g, net, P = world(seed, Form(Signer(), echo, program=program), (), slips={1: ["a new build"]})
    net.begin(P, M)
    return None in net.session(P)[3]


def own_steps(seed, slip):
    """Under all rules. The build of party 1 does not test tags."""
    g, net, P = world(seed, Form(Signer()), slips={1: slip})
    net.begin(P, M)
    seen = net.session(P, until=1)
    twin = g.copy(P[1])
    return g.is_piece(1, net.branch(twin, net.session(P, start=2, seen=seen), M))


# Theorem 4.
def identifier(seed, repeat, replay):
    """The hedge alone, with no copy. The request holds an identifier, and the coordinator replays the strings and messages of party 2."""
    g, net, P = world(seed, Form(Signer(), "none"))
    net.begin(P, (b"session 1", M))
    seen = net.session(P)
    if repeat:
        g.again(1, 0)
    again = g.start(1)
    net.begin({1: again}, (b"session 1" if replay else b"session 2", M), strings={0: net.list[0], 2: net.list[2]})
    old, (_, w, commitment) = seen[3][1], net.other()
    own = net.round({1: again}, 1)[1]
    ws = [w, net.round({1: again}, 2, [commitment, own, seen[1][2]])[1], seen[2][2]]
    return g.is_piece(1, quotient(rows(old), net.challenge(M, seen[2])[1], rows(net.round({1: again}, 3, ws)[1]), net.challenge(M, ws)[1]))


def weak_start(seed, echo, weak):
    """No copy and no repeat. The draw of the session is known, and the own key came from a known draw."""
    g, net, P = world(seed, Form(Signer(), echo), weak_kappa=(1,) if weak else ())
    draw = g.supply(1)
    net.begin(P, M)
    seen, kappa = net.session(P), F("own key", g.setup_draw.get(1))
    return g.is_piece(1, from_nonce(net, nonce(net, 1, F("seed", 1, kappa, draw, None, None), first_node(net, M)), seen))


# Theorem 5.
def chained(P, common, macs, **extra):
    sent = {i: p.enter(common, macs={j: macs[j][i] for j in P if j != i} if macs else None, **extra.get(str(i), {})) for i, p in P.items()}
    return (None, None) if None in sent.values() else ([x["message"] for x in sent.values()], {i: x["macs"] for i, x in sent.items()})


def unchecked(seed, reply):
    """Nobody is corrupt and all draws are known. All are copied after round 2, and the copies meet another sum, digest or opening."""
    g, net, P = world(seed, Form(Signer(reply=reply), "mac"), ())
    [g.supply(i) for i in P]
    net.begin(P, M)
    sent, macs = chained(P, *chained(P, None, None))
    ws, got = [unwrap(x)[1] for x in sent], []
    for shift in (0, 1 << 20):
        w = (rows(ws[0]) + shift) % Q
        total, moved = (w + rows(ws[1]) + rows(ws[2])) % Q, [wrap(w, 4 * K * N)] + sent[1:]
        ct, c = challenge(message_hash(g.pk, M), high(total))
        out = chained({i: g.copy(p) for i, p in P.items()}, {"list": moved, "sum": total.astype("<i4").tobytes(), "digest": ct}[reply], macs)[0]
        got += [out and sum(rows(unwrap(x)[1]) for x in out), c]
    return g.forges(quotient(*got))


def early(seed, how, drop):
    """Nobody is corrupt. A copy of each party is made after round 1. The copies meet a list with a commitment of the coordinator under
    the name of party 0 (false), with one entry more (longer), or, at party 1 alone, with its own message in all places (reflected)."""
    g, net, P = world(seed, Form(Signer(), "mac", drop=drop), ())
    net.begin(P, M)
    first, macs = chained(P, None, None)
    twins = {i: g.copy(p) for i, p in P.items()}
    opened, later = chained(P, first, macs)
    z, (_, w, commitment) = chained(P, opened, later)[0], net.other()
    lists = {"false": lambda x, new: [new] + x[1:], "longer": lambda x, new: x + [new], "reflected": lambda x, new: [x[1]] * 3}[how]
    if how == "longer":
        second, later = chained(twins, lists(first, wrap(commitment, 48)), macs)
        out = second and chained(twins, lists(second, wrap(rows(w), 4 * K * N)), later)[0]
        out = out and out[1]
    else:
        out = twins[1].enter(lists(first, wrap(commitment, 48)), macs=macs[1] if how == "reflected" else {j: macs[j][1] for j in (0, 2)})
        out = out and twins[1].enter(lists(opened, wrap(rows(w), 4 * K * N)), macs=out["macs"])
        out = out and out["message"]
    ws = [unwrap(x)[1] for x in opened]
    return bool(out) and g.is_piece(1, quotient(rows(unwrap(z[1])[1]), net.challenge(M, ws)[1], rows(unwrap(out)[1]), net.challenge(M, lists(ws, w))[1]))


def unasked(seed, drop):
    """Nobody is corrupt or hit, and nobody approves. True if a signature comes out in one of four sessions."""
    for n in range(4):
        g, net, P = world(10 * seed + n, Form(Signer(), "mac", drop=drop), (), approve=False)
        net.begin(P, M)
        got = [(None, None)]
        while len(got) < 4 and (len(got) == 1 or got[-1][0]):
            got.append(chained(P, *got[-1]))
        if got[-1][0] and g.yes(M, net.signature(M, *([unwrap(x)[1] for x in got[r][0]] for r in (2, 3)))) == set():
            return True
    return False


def digests(drop, sessions=30, tries=250):
    """The narrow signer, nobody corrupt. Copies of party 1 take the true list beside false digests of the input of party 2.
    It gives the number of sessions in which a response of party 1 left."""
    left = 0
    for seed in range(sessions):
        g, net, P = world(seed, Form(Narrow(), "mac", drop=drop), ())
        net.begin(P, M)
        sent, macs = chained(P, *chained(P, None, None))
        mine = {j: macs[j][1] for j in (0, 2)}
        for n in range(tries):
            out = g.copy(P[1]).enter(None, sent, [H("private", sent)] * 2 + [H("false", n)], mine) or g.copy(P[1]).enter(sent, macs=mine)
            if unwrap(out["message"])[1]:
                left += 1
                break
    return left


# Theorem 6.
class Stateless:
    """A deterministic signer. The nonce is a hash of a key and the request, and an ideal proof ties w to this key.
    With weak, a false proof passes once in 64 tries, by a coin that stands for the hash of a new proof, and a process stops for
    good at the first one that fails."""

    def __init__(self, game, i, hedged=False, weak=False):
        self.g, self.i, self.hedged, self.weak, self.stopped = game, i, hedged, weak, False

    def first(self, message):
        rng = generator(F("nonce", self.g.stores[self.i]["kappa"], message, self.g.serve(self.i) if self.hedged else None), "nonce")
        self.y = gauss(rng, 7e4, L)
        w = (apply(self.g.A, self.y) + gauss(rng, 3e3, K)) % Q
        self.g.proved.add((self.i, message, w.tobytes()))  # the ideal proof: a list of true statements
        return w

    def second(self, message, ws, fault=False):
        true = len(ws) == len(self.g.stores) and all((j, message, w.tobytes()) in self.g.proved for j, w in enumerate(ws)) or self.weak and self.g.rng.integers(64) == 0
        self.stopped |= not true
        if self.stopped or not self.g.asks(self.i, message):
            return None
        data = bytearray(message_hash(self.g.pk, message) + pack(high(sum(ws) % Q), 4))
        if fault:  # one bit of the input of the hash turns, at a place that the play does not see
            data[self.g.rng.integers(len(data))] ^= 1 << self.g.rng.integers(8)
        return self.y + zmul(sample_in_ball(shake256(bytes(data), 48)), self.g.stores[self.i]["piece"])


def rerun(seed, fault, hedged=False, shift=0):
    """Party 1 answers one request twice. The play tries each place of the fault, and party 0 may move its w in the second run."""
    g = Game(seed, Form(Signer()))
    g.approve(M, 0, 1, 2)
    z = []
    for second in (0, 1):
        P = [Stateless(g, i, hedged) for i in range(3)]
        ws = [p.first(M) for p in P]
        ws[0] = (ws[0] + shift * second) % Q
        z.append((P[1].second(M, ws, fault and second), message_hash(g.pk, M) + pack(high(sum(ws) % Q), 4)))
    if z[1][0] is None:
        return False
    gap, c = ntt(z[0][0] - z[1][0]), sample_in_ball(shake256(z[0][1], 48))
    flips = [z[1][1]] + [z[1][1][:at] + bytes([z[1][1][at] ^ 1 << bit]) + z[1][1][at + 1:] for at in range(len(z[1][1])) for bit in range(8)]
    d = ntt(c - np.array([sample_in_ball(shake256(x, 48)) for x in flips]))
    small = np.flatnonzero(np.abs(centre(intt(gap[0] * inverse(d) % Q))).max(1) <= ETA)
    return any(g.is_piece(1, intt(gap * inverse(d[k]) % Q)) for k in small)


def forgets(seed, copies):
    """Party 0 tries false proofs for another w, 1,000 times, on copies of party 1 or on its one process, which stands for the party
    with all its sessions."""
    g = Game(seed, Form(Signer()))
    g.approve(M, 0, 1, 2)
    P = [Stateless(g, i, weak=True) for i in range(3)]
    ws = [p.first(M) for p in P]
    z, moved = P[1].second(M, ws), [(ws[0] + (1 << 20)) % Q] + ws[1:]
    other = next((x for _ in range(1000) for x in [(copy.copy(P[1]) if copies else P[1]).second(M, moved)] if x is not None), None)
    ball = lambda x: challenge(message_hash(g.pk, M), high(sum(x) % Q))[1]
    return g.is_piece(1, quotient(z, ball(ws), other, ball(moved)))


for echo in ("wait", "seal"):
    signed = sum(honest(seed, echo) for seed in range(20))
    print(f"{echo}: {signed} of 20 honest runs give a signature that the stock verifier takes", flush=True)
    assert signed > 15
    show("event", f"{echo}: no labels, two draws, a restart on old bytes: piece", lambda s: old_bytes(s, echo, "labels", 2))
    show("control", f"{echo}: the same with labels", lambda s: old_bytes(s, echo, (), 2))
    show("event", f"{echo}: no labels, one draw, so the string is the seed: piece", lambda s: old_bytes(s, echo, "labels", 1))
    show("control", f"{echo}: the same with labels", lambda s: old_bytes(s, echo, (), 1))
    show("event", f"{echo}: a key for a peer names its index, which passes to a corrupt party in another group: piece", lambda s: index_moves(s, echo, "names"))
    show("control", f"{echo}: the key names the peer", lambda s: index_moves(s, echo, ()))
    show("control", f"{echo}: the key names the index and the whole group", lambda s: index_moves(s, echo, (), "group"))
    show("event", f"{echo}: a disclosure shows the keys of tags: piece", lambda s: keys_shown(s, echo, "tag keys stay"))
    show("control", f"{echo}: it shows the nonce alone", lambda s: keys_shown(s, echo, ()))
    for after in (1, 2):
        show("event", f"{echo}: the good party leaves after round {after}: piece and forgery", lambda s: leaves(s, echo, after, after))
        show("control", f"{echo}: it tags all rounds", lambda s: leaves(s, echo, after, 3))
    show("event" if echo == "seal" else "control", f"{echo}: party 1 is copied after round 1, and the good party leaves after round 2: piece and forgery", lambda s: leaves(s, echo, 1, 2))
    show("event", f"{echo}: requests as private inputs, a build without the two bytes: a signature with one honest approval of two", lambda s: two_bytes(s, echo, "private"))
    show("control", f"{echo}: the request is a common input", lambda s: two_bytes(s, echo, "bound"))
    show("event", f"{echo}: the verdict is not hashed, a build skips the check: nonce and piece", lambda s: audit(s, echo, "verdict in the node"))
    show("control", f"{echo}: the verdict is hashed", lambda s: audit(s, echo, ()))
    show("event", f"{echo}: the challenge is not hashed, two builds of one party: piece", lambda s: two_builds(s, echo, "challenge in the node"))
    show("control", f"{echo}: the challenge is hashed", lambda s: two_builds(s, echo, ()))
    show("event", f"{echo}: limit, a build differs in the secret part: a polynomial of the piece", lambda s: no_nonce(s, echo, ["no nonce in the last polynomial"]))
    show("control", f"{echo}: equal builds", lambda s: no_nonce(s, echo, []))
    show("control", f"{echo}: the same build, with a digest of the program in the first node", lambda s: no_nonce(s, echo, ["no nonce in the last polynomial"], True))
    show("event", f"{echo}: this digest and a new build at one party", lambda s: upgrade(s, echo, True), words=("the session stalls", "it runs"))
    show("control", f"{echo}: no digest", lambda s: upgrade(s, echo, False), words=("the session stalls", "it runs"))
    show("event", f"{echo}: limit, a fault between the hash of the challenge and its use: piece", lambda s: secret_part(s, echo, "a sign of c turns"))
    show("control", f"{echo}: no fault", lambda s: secret_part(s, echo, None))
    show("event", f"{echo}: limit, all builds skip the check: nonce and piece", lambda s: audit(s, echo, (), (0, 1, 2)))
    show("event", f"{echo}: the own key comes from a known draw: piece", lambda s: weak_start(s, echo, True))
    show("control", f"{echo}: a sound own key, a known draw in the session", lambda s: weak_start(s, echo, False))
show("event", "wait: one false tag", lambda s: false_tag(s, True), words=("the honest party is silent", "it sends"))
show("control", "wait: true tags", lambda s: false_tag(s, False), words=("the honest party is silent", "it sends"))
show("event", "wait: two tags on two nodes count as proof, no copy", lambda s: framed(s, False), words=("an honest party is named", "nobody is named"))
show("control", "wait: two signed echoes in their place", lambda s: framed(s, True), words=("an honest party is named", "nobody is named"))
show("event", "wait: signed echoes, two nodes in one round count as proof, a copy", lambda s: two_echoes(s, True), words=("an honest party is named", "nobody is named"))
show("control", "wait: no copy", lambda s: two_echoes(s, False), words=("an honest party is named", "nobody is named"))
show("event", "wait: limit, a build does not test tags: piece", lambda s: own_steps(s, ["no test of tags"]))
show("control", "wait: it tests them", lambda s: own_steps(s, []))
cases = [(m, c, e, h1, h2) for m in (3, 4, 5) for c in (0, 1, 2) for e in (1, 2) if c + e <= m for h1 in (m - 1, m) for h2 in range(1, m + 1)]
fell = {x for x in cases if disclosure(*x)}
assert fell == {(m, c, e, h1, h2) for m, c, e, h1, h2 in cases if h1 + h2 <= m + c + e}
print(f"disclosure on h2 tags, response on h1, m from 3 to 5: one response and one disclosure show a piece in {len(fell)} of {len(cases)} cases, just those with h1 + h2 <= m + b", flush=True)
for m, c, e, h2 in ((3, 1, 1, 2), (3, 1, 1, 3), (5, 0, 1, 1), (5, 0, 1, 2), (5, 2, 1, 3), (5, 2, 1, 4)):
    report("event" if c + e >= h2 else "control", f"h1 = m = {m}, {c} corrupt, {e} copied, a disclosure beside {m - h2} silent: piece", (m, c, e, m, h2) in fell)
show("event", "the hedge alone, a repeated draw, the identifier replayed: piece", lambda s: identifier(s, True, True))
show("control", "a new draw, the identifier replayed", lambda s: identifier(s, False, True))
show("control", "a repeated draw, a new identifier", lambda s: identifier(s, True, False))
show("event", "nobody corrupt, all copied, the coordinator reports the sum: forgery", lambda s: unchecked(s, "sum"))
show("event", "it reports the digest that gives the challenge: forgery", lambda s: unchecked(s, "digest"))
show("control", "it lists the openings, and one is moved", lambda s: unchecked(s, "list"))
for how, rule, text in (("false", "message mac", "no MAC on messages, a false commitment"), ("reflected", "mac names both ends", "the MAC names no ends, a message comes back to its sender"),
                        ("longer", "form of inputs", "other input is taken, a list with one entry more")):
    show("event", f"nobody corrupt, {text}: piece", lambda s: early(s, how, rule))
    show("control", "under the rule", lambda s: early(s, how, ()))
show("event", "nobody corrupt, no step waits for approval: forgery", lambda s: unasked(s, "approval"))
show("control", "under the rule", lambda s: unasked(s, ()))
left, kept = digests("no digests"), digests(())
print(f"nobody corrupt, digests of private inputs in the transcript: a response of the narrow signer leaves in {left} of 30 sessions; with no digests in {kept}", flush=True)
assert left == 30 and kept < 6
show("event", "a deterministic signer, one fault in a rerun: piece", lambda s: rerun(s, True))
show("control", "no fault", lambda s: rerun(s, False))
show("control", "no fault, the corrupt signer moves its commitment", lambda s: rerun(s, False, shift=1 << 20))
show("control", "one fault, a new draw in each run", lambda s: rerun(s, True, hedged=True))
show("event", "a base that rests on a stop after an abort, with copies: piece", lambda s: forgets(s, True))
show("control", "no copy and no restart", lambda s: forgets(s, False))
