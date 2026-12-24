"""The late signature at 67 of 100: a false salt makes one nonce meet two challenges, which gives the key of the view.

Run: python3 attacks-late-signature-salt.py

The design (ideas/chain/obstacles.md#latch).
A dealer gives each view a one-time key and nonce, shared as in Latch
(seven polynomials packed at degree f + 6 = 39), and shares a salt of twelve values modulo q at degree f. After a
block is final each party sends all others an envelope: its echo of the block and its part of the salt. A party takes
the first envelope of each sender, on a link that the sender's link key authenticates. Once it holds T = 2f + 1
envelopes with its own echo, whose parts lie on one polynomial of degree f beside its own part, it hashes the value
at 0 to the salt, forms the challenge c from block and salt, and sends its share of z = y + c s1, once.

The move. After one honest envelope the f cheaters know the polynomial p of the salt. They pick a set G of at most f
honest parties and a second polynomial p' that equals p on G. To G they send parts on p', and to all others parts on
p. A party of G then counts f false parts and the true parts of G, and lacks f + 1 - |G| points.
  zeros  The rule dropped: a party without its part sends no point. Beside the f cheaters, one honest party j has no
         part, as after a lost message of the dealing or a lost file, and sends zeros that count. With |G| = f, p' is
         the polynomial through G and through zero at j.
  links  Outside the model: the cheaters hold the link keys of r honest parties, and send parts on p' in their names.
         With |G| = f one link key is enough.
G answers under c' and the others under c. Each side gives 40 shares with those of the cheaters, z - z' = (c - c') s1,
and s1 signs. The judge compares the key with s1 and runs the stock verifier on a block that was never final.
Controls: the rule kept; no link key read; and a table that holds a hash of each part, so that an envelope with a
false part is dropped. Each line counts the honest answers under each salt. Where j has no part, G stays one point
short under the rule and does not answer.

Ideal: the dealer, the consensus (one block is final at all honest parties) and the tags of the links, where one key
stands for all links of its party. The adversary sets the order of delivery, and each envelope arrives in the end.
ML-DSA-87 is real, and no step of the move depends on the parameter set.
"""
import numpy as np

from _dealt_votes import *
from _mldsa65 import solve

n, f, PACK, WORDS = 100, 33, 7, 12
T, DEGREE = n - f, f + PACK - 1
BLOCK = b"block A"
CORRUPT = range(n - f + 1, n + 1)


def pin(i, part):
    return shake256(bytes([i]) + pack(part, 23), 32)


def salt_of(value):
    return shake256(pack(value, 23), 32)


def fitting(parts):
    """The senders whose parts lie on the polynomial of degree f that T of the parts fit, or None (Berlekamp and Welch)."""
    xs = sorted(parts)
    ys = np.array([parts[x][0] for x in xs])
    for errors in range(len(xs) - T + 1):
        V = powers(xs, f + 1 + errors)
        M = np.concatenate([V, -V[:, :errors] * ys[:, None] % Q], 1)
        found, agrees = solve(M, powers(xs, errors + 1)[:, errors] * ys % Q)
        if found is None or not agrees:
            continue
        locator = np.append(found[f + 1 + errors:], 1)
        good = [x for x, e in zip(xs, powers(xs, errors + 1) @ locator % Q) if e]
        base = {x: parts[x] for x in good[:f + 1]}
        fit = [x for x, v in zip(xs, at_points(base, xs)) if (v == parts[x]).all()]
        if len(fit) >= T:
            return fit
    return None


class Party:
    def __init__(self, i, world, key_share, nonce_share, part):
        self.i, self.world, self.key_share, self.nonce_share, self.part = i, world, key_share, nonce_share, part
        self.box, self.answer = {}, None

    def envelope(self):
        part = self.part
        if part is None and "no point without a part" in self.world.dropped:
            part = np.zeros(WORDS, dtype=np.int64)
        return shake256(BLOCK, 48), part

    def take(self, sender, envelope, link_key):
        if link_key != self.world.link_keys[sender] or sender in self.box:
            return
        echo, part = envelope
        if self.world.pins and part is not None and pin(sender, part) != self.world.pins[sender]:
            return
        self.box[sender] = echo, part

    def release(self):
        """Tries to open the salt on what it holds. Its answer is the salt that it used and its share."""
        mine = {j: part for j, (echo, part) in self.box.items() if echo == shake256(BLOCK, 48)}
        points = {j: part for j, part in mine.items() if part is not None}
        if self.answer is None and len(points) >= T and (fit := fitting(points)) and (self.part is None or self.i in fit):
            salt = salt_of(at_points({x: points[x] for x in fit[:f + 1]}, [0])[0])
            self.answer = salt, share_of_z(self.world.table, salt, self)
        return self.answer


def share_of_z(table, salt, state):
    return (state.nonce_share + mul(challenge(table[0], BLOCK + salt, table[1])[1], state.key_share)) % Q


class World:
    def __init__(self, seed, dropped=(), pinned=False, partless=()):
        self.rng = rng = np.random.default_rng(seed)
        view = View(rng)
        self.table, self.dropped, self.true_key = (view.pk, view.w1), dropped, view.s1
        keys, nonces = share(rng, view.s1, DEGREE, n), share(rng, view.y, DEGREE, n)
        parts = share(rng, rng.integers(0, Q, (1, WORDS)), f, n)
        self.pins = {i: pin(i, parts[i - 1]) for i in range(1, n + 1)} if pinned else None
        self.link_keys = {i: rng.bytes(16) for i in range(1, n + 1)}
        self.parties = {i: Party(i, self, keys[i - 1], nonces[i - 1], None if i in partless else parts[i - 1]) for i in range(1, n + 1)}
        self.honest = [p for i, p in self.parties.items() if i not in CORRUPT]

    def deliver(self, senders, receivers):
        for p in receivers:
            for s in senders:
                p.take(s.i, s.envelope(), self.link_keys[s.i])


def honest(seed):
    w = World(seed)
    w.deliver(w.honest, w.honest)
    answers = {p.i: p.release() for p in w.honest}
    salt = answers[1][0]
    z = secrets_of({i: answers[i][1] for i in range(1, DEGREE + 2)}, PACK)
    return accepted(w.table[0], BLOCK + salt, finish(w.table[0], BLOCK + salt, w.table[1], z))


def play(seed, size, read=0, zero=None, **rules):
    """G is the parties 1 to size. The link keys read are those of the highest honest parties."""
    w = World(seed, partless=() if zero is None else (zero,), **rules)
    own = {i: w.parties[i] for i in CORRUPT}
    names = list(CORRUPT) + list(range(n - f - read + 1, n - f + 1))
    keys = {i: w.link_keys[i] for i in names}
    G, echo = range(1, size + 1), shake256(BLOCK, 48)

    true = {i: s.part for i, s in own.items()} | {1: w.parties[1].envelope()[1]}
    on_g = dict(zip(G, at_points(true, G)))
    extra = {zero: np.zeros(WORDS, dtype=np.int64)} if zero else {}
    spare = [x for x in CORRUPT][:f + 1 - size - len(extra)]
    second = on_g | extra | {x: w.rng.integers(0, Q, WORDS) for x in spare}
    for p in w.honest:
        values = at_points(second if p.i in G else true, names)
        for i, value in zip(names, values):
            if i != p.i and (p.i in G or i in CORRUPT):
                p.take(i, (echo, value), keys[i])
    first = [p for p in w.honest if p.i in G or p.i == zero]
    w.deliver(first, [p for p in w.honest if p.i in G])
    [p.release() for p in w.honest]
    w.deliver(w.honest, w.honest)
    answers = {p.i: p.release() for p in w.honest}

    sides = {}
    for i, answer in answers.items():
        if answer:
            sides.setdefault(answer[0], {})[i] = answer[1]
    found = []
    for salt, shares in sides.items():
        shares = shares | {i: share_of_z(w.table, salt, s) for i, s in own.items()}
        found.append((challenge(w.table[0], BLOCK + salt, w.table[1])[1], secrets_of(dict(list(shares.items())[:DEGREE + 1]), PACK)))
    s1 = divide(found[0][1] - found[1][1], found[0][0] - found[1][0]) if len(found) == 2 else None
    message = b"block that was never final" + bytes(32)
    signed = s1 is not None and (s1 == w.true_key).all() and accepted(w.table[0], message, sign_with(w.table[0], s1, w.rng, message))
    return signed, "answers by salt: " + (", ".join(str(len(s)) for s in sides.values()) or "none")


SIGNED = ("accepted", "not accepted")
report("event", "honest run with the cheaters silent: the signature on the final block", honest(0), SIGNED)
for seed in range(2):
    print(f"seed {seed}")
    for kind, text, given in (
        ("event", "zeros count as a point, one honest party has no part", dict(size=f, zero=40, dropped=("no point without a part",))),
        ("control", "a party with no part sends no point", dict(size=f, zero=40)),
        ("event", "33 link keys read, 7 parties misled", dict(size=7, read=f)),
        ("event", "1 link key read, 33 parties misled", dict(size=f, read=1)),
        ("control", "no link key read", dict(size=f)),
        ("limit", "26 link keys read, 7 parties misled, one point short", dict(size=7, read=f - 7)),
        ("mend", "33 link keys read, parts tested against a hash in the table", dict(size=7, read=f, pinned=True)),
        ("mend", "1 link key read, parts tested against a hash in the table", dict(size=f, read=1, pinned=True)),
        ("mend", "zeros sent, parts tested against a hash in the table", dict(size=f, zero=40, dropped=("no point without a part",), pinned=True)),
    ):
        signed, answers = play(seed, **given)
        report(kind, f"{text} ({answers})", signed, ("key found, accepted", "not found"))
