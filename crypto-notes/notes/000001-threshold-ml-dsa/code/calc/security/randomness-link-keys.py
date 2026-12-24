"""Link keys against later corruption: which ciphertexts make a signer safe, and two ways to shut out old ones.

Run: python3 randomness-link-keys.py
Models: the toy signer of randomness-compiler.py (commit, reveal, respond over ML-DSA-65's ring, Gaussian nonces, no
rejection) with three signers. Party 0 is corrupt, party 1 is copied, and party 2 is good and falls after it has
erased its link keys, unless a play says otherwise. Tags, seals, masks and link keys are SHAKE256 values, and hashed
ElGamal modulo 2^521 - 1 stands in for the KEM. No play attacks the hash or the KEM. There is one description, so coins
and MACs do not name it. The attacker holds all messages, the state of party 0, the draws that a play calls known, and
what the fall shows: the disk of party 2, its memory and its stored copies. All plays share one attacker, which forms each
key that these give and tries them in turn. If party 1 refuses an old ciphertext, it is handed the true one. The goal is
party 1's key piece.
Forms: 'wait' (a step waits for the tags), 'seal' (a message leaves under the sum of the tags), and 'mask' (two rounds
whose messages carry zero-sum masks). Exchanges: 'plain' (a MAC on one ciphertext), 'numbered' (the MAC names the
period), 'confirmed' (the MAC covers both ciphertexts and leaves in a second message), and 'both'.
"""
import copy
import pickle

import numpy as np

from _mldsa65 import *

H = lambda *parts: shake256(repr(parts).encode(), 32)
xor = lambda a, b: bytes(np.frombuffer(a, np.uint8) ^ np.frombuffer(b, np.uint8))
PRIME = 2**521 - 1
num = lambda b: int.from_bytes(b, "little")
encaps = lambda ek, coins: (pow(3, num(coins), PRIME), H("kem", pow(ek, num(coins), PRIME), pow(3, num(coins), PRIME)))
decaps = lambda dk, ct: H("kem", pow(ct, dk, PRIME), ct)
coins = lambda kappa, draw, p, i, j, ek: H("coins", kappa, draw, p, i, j, ek)
tag = lambda key, j, i, node: H("tag", key, j, i, node)
link_key = lambda secret, pair, j, i, ct_ji, ct_ij: H("link", secret, pair, j, i, ct_ji, ct_ij)
header = lambda strings, mu: H("header", strings, mu)
chain = lambda node, x: H(node, pickle.dumps(x))
seal_key = lambda node, i, tags: H("seal", node, i, xor(*tags.values()))
generate = lambda state: (H("out", state), H("next", state))  # a draw and the next state


def stream(key, node, shape):
    raw = np.frombuffer(shake256(H("mask", key, node), 8 * int(np.prod(shape))), dtype=np.uint64)
    return (raw % Q).astype(np.int64).reshape(shape)


def edge_key(edge, pair, i, j, k_ij, k_ji, ct_ij, ct_ji):
    """The key of the masks between i < j. k_ij is the secret that i encapsulated to j."""
    return {"lasting": pair, "one": H("edge", pair, i, j, k_ij, ct_ij, ct_ji),
            "both": H("edge", pair, i, j, k_ij, k_ji, ct_ij, ct_ji)}[edge]


def seal(key, message):
    data = b"plain:" + pickle.dumps(message)
    return xor(data, shake256(key, len(data)))


def unseal(key, box):
    data = xor(box, shake256(key, len(box)))
    return pickle.loads(data[6:]) if data[:6] == b"plain:" else None


class Party:
    def __init__(self, i, A, piece, disk, eks, exchange, edge, named):
        self.i, self.A, self.piece, self.disk, self.eks = i, A, piece, disk, eks
        self.exchange, self.edge, self.named, self.clock, self.state = exchange, edge, named, 0, None
        self.end()

    def end(self):
        """The end of a period erases the secrets and the link keys."""
        self.cts, self.secrets, self.out, self.inn, self.edges = {}, {}, {}, {}, {}

    def mac(self, sender, receiver, ct, back):
        pair = self.disk["pair"][sender if receiver == self.i else receiver]
        extra = {"plain": (), "numbered": (self.p,), "confirmed": (back,), "both": (self.p, back)}[self.exchange]
        return H("mac", pair, sender, receiver, ct, *extra)

    def hello(self, draw):
        """The link draw. The clock is read here, and draw and coins are not kept."""
        self.p = self.clock
        for j in self.disk["pair"]:
            self.cts[j], self.secrets[j] = encaps(self.eks[j], coins(self.disk["kappa"], draw, self.p if self.named else None, self.i, j, self.eks[j]))
        return dict(self.cts)

    def vouch(self, got):
        """The MACs. Only the confirmed exchange reads the ciphertexts that came in."""
        return {j: self.mac(self.i, j, ct, got[j]) for j, ct in self.cts.items()}

    def link(self, got, macs):
        if self.out or any(macs[j] != self.mac(j, self.i, got[j], self.cts[j]) for j in got):
            return False
        for j, pair in self.disk["pair"].items():
            ct, secret, theirs = self.cts[j], self.secrets[j], decaps(self.disk["dk"], got[j])
            self.out[j] = link_key(secret, pair, self.i, j, ct, got[j])
            self.inn[j] = link_key(theirs, pair, j, self.i, got[j], ct)
            self.edges[j] = (edge_key(self.edge, pair, self.i, j, secret, theirs, ct, got[j]) if self.i < j else
                             edge_key(self.edge, pair, j, self.i, theirs, secret, got[j], ct))
        self.links = H("links", self.p if self.exchange in ("numbered", "both") else 0,
                       [(j, self.cts[j], got[j]) for j in sorted(got)])
        return True

    def start(self, draw):
        self.seed, self.string = (H(w, self.disk["kappa"], draw, self.links) for w in ("seed", "string"))
        return self.string

    def begin(self, strings, mu):
        assert strings[self.i] == self.string
        self.node, self.mu, self.round = header(strings, mu), mu, 0

    def enter(self, x):
        self.round, self.x, self.node = self.round + 1, x, chain(self.node, x)
        return {j: tag(k, self.i, j, self.node) for j, k in self.out.items()}

    def nonce(self):
        rng = np.random.default_rng(list(H("coin", self.seed, self.i, self.node)))
        self.y = np.rint(rng.normal(0, 7e4, (L, N))).astype(np.int64)
        self.w = (apply(self.A, self.y) + np.rint(rng.normal(0, 1.4e4, (K, N))).astype(np.int64)) % Q

    def respond(self, w):
        return self.y + zmul(challenge(self.mu, high(w))[1], self.piece)

    def step(self):
        if self.round == 1:
            self.nonce()
            return H(self.w.tobytes())
        if self.round == 2:
            self.commitments = self.x
            return self.w
        if len(self.x) != len(self.commitments) or len(self.x) != len(self.out) + 1 or any(H(w.tobytes()) != c for w, c in zip(self.x, self.commitments)):
            return "abort"
        return self.respond(sum(self.x) % Q)

    def send(self, form, tags):
        """The message as it leaves: after these tags, or under the key from the tags that the party expects."""
        expected = {j: tag(k, j, self.i, self.node) for j, k in self.inn.items()}
        if form == "wait":
            return self.step() if tags == expected else None
        return seal(seal_key(self.node, self.i, expected), self.step())

    def masked(self):
        if self.round == 1:
            self.nonce()
        value = self.w if self.round == 1 else self.respond(self.x)
        for j, k in self.edges.items():
            value = value + (1 if self.i < j else -1) * stream(k, self.node, value.shape)
        return value % Q


def world(seed, exchange="plain", edge="both", named=False):
    rng = np.random.default_rng(seed)
    A, keys = expand_a(rng.bytes(32)), {(a, b): rng.bytes(32) for a in range(3) for b in range(a)}
    dk = [num(rng.bytes(32)) for _ in range(3)]
    eks = [pow(3, d, PRIME) for d in dk]
    disk = lambda i: {"kappa": rng.bytes(32), "dk": dk[i], "pair": {j: keys[max(i, j), min(i, j)] for j in range(3) if j != i}}
    return rng, [Party(i, A, rng.integers(-4, 5, (L, N)), disk(i), eks, exchange, edge, named) for i in range(3)]


def exchange_all(parties, draws, whole=True):
    cts = [p.hello(d) for p, d in zip(parties, draws)]
    got = [{j: cts[j][p.i] for j in p.disk["pair"]} for p in parties]
    macs = [p.vouch(got[p.i]) for p in parties]
    assert all([p.link(got[p.i], {j: macs[j][p.i] for j in got[p.i]}) for p in parties]) == whole
    return cts, macs


def turn(parties):
    for p in parties:
        p.end()
        p.clock = 1


def secrets(fallen, wire, known=(), made=()):
    """What the attacker can put in the place of the secret from party 2 to party 1. fallen lists party 2 and its stored
    copies at the fall, wire the ciphertexts that it has seen, known the known draws and made its own secrets."""
    disk, ek = fallen[0].disk, fallen[0].eks[1]
    draws = list(known) + [generate(q.state)[0] for q in fallen if q.state]
    return (list(made) + [s for q in fallen for s in q.secrets.values()] + [decaps(disk["dk"], ct) for ct in wire]
            + [encaps(ek, coins(disk["kappa"], d, p, 2, 1, ek))[1] for d in draws for p in (None, 0, 1)])


def tag_keys(fallen, ct21, ct12, wire, **more):
    """The keys that it tries for tags from party 2 to party 1, who linked on these two ciphertexts."""
    pair = fallen[0].disk["pair"][1]
    return [link_key(s, pair, 2, 1, ct21, ct12) for s in secrets(fallen, wire, **more)] + [pair] + [
        k for q in fallen for k in (*q.out.values(), *q.inn.values())]


def two_branches(p, strings, mu, keys, form):
    """Two copies of party 1 on one header, driven with these keys of tags from 0 and 2. It gives the quotient or None."""
    out = []
    for side in (1, 2):
        twin, node = copy.deepcopy(p), [header(strings, mu)]

        def go(x):
            twin.enter(x)
            node[0] = chain(node[0], x)
            tags = {j: tag(k, j, 1, node[0]) for j, k in keys.items()}
            sent = twin.send(form, tags)
            return sent if form == "wait" else unseal(seal_key(node[0], 1, tags), sent)

        w0, w2 = np.full((K, N), side << 20), np.zeros((K, N), np.int64)
        c1 = go("open")
        w1 = go([H(w0.tobytes()), c1, H(w2.tobytes())]) if c1 is not None else None
        z = go([w0, w1, w2]) if isinstance(w1, np.ndarray) else None
        if not isinstance(z, np.ndarray):
            return None
        out.append((challenge(mu, high((w0 + w1 + w2) % Q))[1], z))
    (c, z), (d, zz) = out
    return divide(z - zz, c - d)


def session(rng, p, string2):
    """Party 1 draws its string and opens a session beside this string of party 2. It gives the public values."""
    strings, mu = [b"0" * 32, p.start(rng.bytes(32)), string2], rng.bytes(64)
    p.begin(strings, mu)
    return strings, mu


def attack(p, public, key0, keys2, form):
    """True if the key piece of party 1 comes out under one of these keys."""
    found = next((x for k in keys2 for x in [two_branches(p, *public, {0: key0, 2: k}, form)] if x is not None), None)
    return found is not None and bool((found == p.piece).all())


wire = lambda *rounds: [ct for cts in rounds for sent in cts for ct in sent.values()]


def old_string(seed, form, forged, erased=True):
    """Party 1 is stored after it sent its ciphertexts. Party 2 links, draws one string, erases and falls. The stored
    process then takes a ciphertext that the attacker made (or the true one), and the list holds party 2's string."""
    rng, P = world(seed)
    draws = [rng.bytes(32) for _ in P]
    P[1].hello(draws[1])
    stored = copy.deepcopy(P[1])
    cts, macs = exchange_all(P, draws)
    string2 = P[2].start(rng.bytes(32))
    if erased:
        P[2].end()
    ct, secret = encaps(P[2].eks[1], rng.bytes(32))
    ct, mac = (ct, H("mac", P[2].disk["pair"][1], 2, 1, ct)) if forged else (cts[2][1], macs[2][1])
    assert stored.link({0: cts[0][1], 2: ct}, {0: macs[0][1], 2: mac})
    keys = tag_keys([P[2]], ct, cts[1][2], wire(cts), made=[secret])
    return attack(stored, session(rng, stored, string2), P[0].out[1], keys, form)


def old_ciphertext(seed, form, exchange, known=True, clock_back=False, repeat=False, between=False, ends=False, ahead=False):
    """Period 0: party 2's draw is known. Period 1: its draw is secret. While party 2 still stands, party 1 is handed
    the ciphertext of period 0. Then party 1 is copied at its string, and party 2 erases and falls. With between, a copy
    of party 2 from before its MACs of period 0 is run in period 1. It shows at the fall, with ends after it erased.
    With ahead, the clock of party 2 shows 1 at its draw of period 0."""
    rng, P = world(seed, exchange)
    old, P[2].clock = [rng.bytes(32) for _ in P], int(ahead)
    P[2].hello(old[2])
    stale = [copy.deepcopy(P[2])] if between else []
    cts0, macs0 = exchange_all(P, old, not ahead)
    turn(P)
    if clock_back:
        P[0].clock = P[1].clock = 0
    cts = [p.hello(d) for p, d in zip(P, [rng.bytes(32), old[1] if repeat else rng.bytes(32), rng.bytes(32)])]
    to2, mac0 = {0: cts[0][2], 1: cts[1][2]}, P[0].vouch({1: cts[1][0], 2: cts[2][0]})[1]
    offers = [(cts0[2][1], stale[0].vouch(to2)[1] if between else macs0[2][1]), (cts[2][1], P[2].vouch(to2)[1])]
    ct = next((ct for ct, mac in offers if P[1].link({0: cts[0][1], 2: ct}, {0: mac0, 2: mac})), None)
    if ct is None:
        return False
    public = session(rng, P[1], b"2" * 32)
    for q in [P[2]] + (stale if ends else []):
        q.end()
    key0 = link_key(P[0].secrets[1], P[0].disk["pair"][1], 0, 1, cts[0][1], cts[1][0])
    keys = tag_keys([P[2]] + stale, ct, cts[1][2], wire(cts0, cts), known=[old[2]] if known else [])
    return attack(P[1], public, key0, keys, form)


def repeat_at_safe(seed, form, exchange, held, sender_repeats=True, receiver_repeats=False, named=False):
    """All clocks are true. Period 0: party 2 draws secretly, and one copy of it is stored and never run. Period 1: its
    source serves the old draw again, unseen; no copy, no read. Party 2 draws a fresh string (good). Party 1 is copied at
    its string. Party 2 erases and falls, which shows the old copy. The copy was stored after the 'draw', after the
    'links', after the links by a party that drops a secret once its link is formed ('keys'), or after the 'end'."""
    rng, P = world(seed, exchange, named=named)
    old = [rng.bytes(32) for _ in P]
    P[2].hello(old[2])
    stored = copy.deepcopy(P[2])
    cts0, _ = exchange_all(P, old)
    if held != "draw":
        stored = copy.deepcopy(P[2])
    if held == "keys":
        stored.secrets = {}
    if held == "end":
        stored.end()
    turn(P)
    new = [rng.bytes(32), old[1] if receiver_repeats else rng.bytes(32), old[2] if sender_repeats else rng.bytes(32)]
    cts, _ = exchange_all(P, new)
    public = session(rng, P[1], P[2].start(rng.bytes(32)))
    P[2].end()
    return attack(P[1], public, P[0].out[1], tag_keys([P[2], stored], cts[2][1], cts[1][2], wire(cts0, cts)), form)


def repeat_later(seed, form, exchange, repeats=True, named=False, clock_back=False):
    """Party 1 is frozen at its string in period 0. Party 2 draws secretly, erases, and is never copied. In period 1 its
    source serves the old draw again, unseen, and it falls after step 1, with the new secrets in its memory."""
    rng, P = world(seed, exchange, named=named)
    old = [rng.bytes(32) for _ in P]
    cts, _ = exchange_all(P, old)
    public = session(rng, P[1], P[2].start(rng.bytes(32)))
    P[2].end()
    P[2].clock = 0 if clock_back else 1
    later = P[2].hello(old[2] if repeats else rng.bytes(32))
    return attack(P[1], public, P[0].out[1], tag_keys([P[2]], cts[2][1], cts[1][2], wire(cts, [later])), form)


def frozen_receiver(seed, form, exchange, known):
    """Party 1 is stored after a new link draw in period 0, and resumes in period 1 on the recorded messages
    while party 2 stands. Party 2 is never copied, and no draw returns."""
    rng, P = world(seed, exchange)
    old = [rng.bytes(32) for _ in P]
    P[1].hello(old[1])
    stored = copy.deepcopy(P[1])
    cts, macs = exchange_all(P, old)
    key0 = P[0].out[1]
    turn(P)
    later, _ = exchange_all(P, [rng.bytes(32) for _ in P])
    assert stored.link({0: cts[0][1], 2: cts[2][1]}, {0: macs[0][1], 2: macs[2][1]})
    public = session(rng, stored, b"2" * 32)
    P[2].end()
    keys = tag_keys([P[2]], cts[2][1], cts[1][2], wire(cts, later), known=[old[2]] if known else [])
    return attack(stored, public, key0, keys, form)


def generator_state(seed, form, exchange, named=False, reseeded=False):
    """All clocks are true and no draw returns. Party 2 takes its link draws from a forward-secure generator. A copy of it
    is stored at the end of period 0, after it erased, and never runs. Party 1 is copied at its string in period 1.
    Party 2 erases and falls, which shows the old copy with the state of the generator."""
    rng, P = world(seed, exchange, named=named)
    draw, P[2].state = generate(rng.bytes(32))
    cts0, _ = exchange_all(P, [rng.bytes(32), rng.bytes(32), draw])
    turn(P)
    stored, fresh = copy.deepcopy(P[2]), rng.bytes(32)
    draw, P[2].state = generate(fresh if reseeded else P[2].state)
    cts, _ = exchange_all(P, [rng.bytes(32), rng.bytes(32), draw])
    public = session(rng, P[1], P[2].start(rng.bytes(32)))
    P[2].end()
    return attack(P[1], public, P[0].out[1], tag_keys([P[2], stored], cts[2][1], cts[1][2], wire(cts0, cts)), form)


def masks_late_fall(seed, edge, known=False):
    """Masked rounds. Party 1 is copied after the first round and answers two sums. Party 2 falls afterwards. The attacker
    keeps the quotient that is short."""
    rng, P = world(seed, edge=edge)
    draws = [rng.bytes(32) for _ in P]
    cts, _ = exchange_all(P, draws)
    strings, mu = [p.start(rng.bytes(32)) for p in P], rng.bytes(64)
    for p in P:
        p.begin(strings, mu)
        p.enter("open")
    w = sum(p.masked() for p in P) % Q
    assert (w == sum(p.w for p in P) % Q).all()
    seen = []
    for x in (w, (w + (1 << 20)) % Q):
        twin, node = copy.deepcopy(P[1]), chain(chain(header(strings, mu), "open"), x)
        twin.enter(x)
        seen.append((node, challenge(mu, high(x))[1], twin.masked() + stream(P[0].edges[1], node, (L, N))))
    P[2].end()
    (node, c, z), (other, d, zz) = seen
    held, pair = secrets([P[2]], wire(cts), known=[draws[2]] if known else []), P[2].disk["pair"][1]
    for key in dict.fromkeys(edge_key(edge, pair, 1, 2, a, b, cts[1][2], cts[2][1]) for a in held for b in held):
        found = divide(z - stream(key, node, (L, N)) - zz + stream(key, other, (L, N)), c - d)
        if np.abs(found).max() <= ETA:
            return bool((found == P[1].piece).all())
    return False


def run(kind, text, play):
    results = {play(seed) for seed in range(5)}
    assert len(results) == 1, text
    report(kind, text + "; five seeds", results.pop())


for form in ("wait", "seal"):
    run("event", f"{form}: a ciphertext forged after the fall, beside the old true string", lambda s: old_string(s, form, True))
    run("control", f"{form}: the same with the true ciphertext", lambda s: old_string(s, form, False))
    run("event", f"{form}: the true ciphertext, with a fall before the erasure", lambda s: old_string(s, form, False, False))
    run("event", f"{form}: plain exchange, old ciphertext on a known draw", lambda s: old_ciphertext(s, form, "plain"))
    run("control", f"{form}: plain exchange, old draw secret", lambda s: old_ciphertext(s, form, "plain", known=False))
    run("mend", f"{form}: numbered exchange", lambda s: old_ciphertext(s, form, "numbered"))
    run("event", f"{form}: numbered exchange, the receiver's clock set back", lambda s: old_ciphertext(s, form, "numbered", clock_back=True))
    run("mend", f"{form}: numbered exchange, the receiver's draw repeats", lambda s: old_ciphertext(s, form, "numbered", repeat=True))
    run("event", f"{form}: numbered exchange, the sender's clock ahead at the old draw", lambda s: old_ciphertext(s, form, "numbered", ahead=True))
    run("mend", f"{form}: confirmed exchange", lambda s: old_ciphertext(s, form, "confirmed"))
    run("mend", f"{form}: confirmed exchange, the receiver's clock set back", lambda s: old_ciphertext(s, form, "confirmed", clock_back=True))
    run("event", f"{form}: confirmed exchange, the receiver's draw repeats", lambda s: old_ciphertext(s, form, "confirmed", repeat=True))
    run("event", f"{form}: confirmed exchange, the sender stored between its two messages", lambda s: old_ciphertext(s, form, "confirmed", between=True, ends=True))
    for ex in ("numbered", "confirmed"):
        run("event", f"{form}: {ex} exchange, the good party's draw is served again, a copy stored after the old draw shows", lambda s: repeat_at_safe(s, form, ex, "draw"))
        run("control", f"{form}: the same with a new draw", lambda s: repeat_at_safe(s, form, ex, "draw", sender_repeats=False))
        run("mend", f"{form}: the same with coins that name the period", lambda s: repeat_at_safe(s, form, ex, "draw", named=True))
        run("event", f"{form}: the draw served again, coins with no period, the copy stored after its links", lambda s: repeat_at_safe(s, form, ex, "links"))
        run("control", f"{form}: the same, if a secret is dropped once its link is formed", lambda s: repeat_at_safe(s, form, ex, "keys"))
        run("event", f"{form}: the same, and the receiver's draw repeats too", lambda s: repeat_at_safe(s, form, ex, "keys", receiver_repeats=True))
        run("control", f"{form}: both draws repeat, the copy stored after the end of its period", lambda s: repeat_at_safe(s, form, ex, "end", receiver_repeats=True))
    for ex in ("plain", "numbered", "confirmed"):
        run("event", f"{form}: {ex} exchange, the good party's draw returns in a later period, where it falls", lambda s: repeat_later(s, form, ex))
        run("control", f"{form}: the same with a new draw", lambda s: repeat_later(s, form, ex, repeats=False))
    run("mend", f"{form}: numbered exchange, the same with coins that name the period", lambda s: repeat_later(s, form, "numbered", named=True))
    run("event", f"{form}: the same with the good party's clock set back", lambda s: repeat_later(s, form, "numbered", named=True, clock_back=True))
    run("event", f"{form}: both, the receiver's clock set back, the sender stored between its two messages", lambda s: old_ciphertext(s, form, "both", clock_back=True, between=True, ends=True))
    run("control", f"{form}: both, the receiver's clock true", lambda s: old_ciphertext(s, form, "both", between=True))
    run("control", f"{form}: both, no stored sender", lambda s: old_ciphertext(s, form, "both", clock_back=True))
    run("control", f"{form}: both events, the old draw secret, the stored sender erases before the fall", lambda s: old_ciphertext(s, form, "both", False, True, between=True, ends=True))
    run("event", f"{form}: the same, the stored sender shows at the fall", lambda s: old_ciphertext(s, form, "both", False, True, between=True))
    for ex in ("confirmed", "numbered"):
        run("event", f"{form}: {ex} exchange, the receiver frozen after a new draw", lambda s: frozen_receiver(s, form, ex, True))
        run("control", f"{form}: the same with the old draw secret", lambda s: frozen_receiver(s, form, ex, False))
    for ex, named in (("numbered", False), ("confirmed", False), ("both", False), ("numbered", True)):
        run("event", f"{form}: {ex}{', coins that name the period' * named}, new draws, an old copy shows the state of the generator", lambda s: generator_state(s, form, ex, named))
        run("control", f"{form}: the same with the generator seeded afresh", lambda s: generator_state(s, form, ex, named, True))
run("event", "mask: lasting pair keys, the good party falls later", lambda s: masks_late_fall(s, "lasting"))
run("event", "mask: the key reads only the secret that was sent to the good party", lambda s: masks_late_fall(s, "one"))
run("mend", "mask: the key reads both secrets", lambda s: masks_late_fall(s, "both"))
run("event", "mask: both secrets, the good party's draw known", lambda s: masks_late_fall(s, "both", known=True))
