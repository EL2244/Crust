"""Majority Moulin's commit point: a tag that names no direction lets the coordinator reflect a party's own tags to it.

Run: python3 attacks-reflected-tag.py

The steps are those of specs/moulin-majority.md: Deal (section 3), the commit point (5), the first message of the key's
entry (7.3), Disclose (9) and items 3 and 4 of the sealed layer (15).
Left out: sender and receiver in a tag under the symmetric pairwise key. On the empty entry of the commit echo, i's tag
for j then equals j's tag for i. The attack: the coordinator sends End to the other honest parties, which have not
committed and so disclose their run keys. It returns the victim's own commit tags to it as theirs, so the victim
believes that all have committed and sends its share less its mask. The disclosed and corrupt run keys give that mask,
hence the share, and with f corrupt shares the key. The rule: each tag names sender and receiver.
The sealed layer has tags of its own, on views and on the word failed. Under it the attack needs both kinds of tag to
lack the direction, and the script plays each case. A process that has disclosed takes no further step, one that has
committed discloses nothing, and two more plays ask for these steps in other orders.
Real: both kinds of tag, seals, run keys and the dealing of the mask. Ideal: the key has eight coefficients, a dealer
shares it, and the rounds between the dealing and the commit point are left out.
"""
import ast
import hashlib
import random
from functools import reduce

Q = 8380417
P = 240 * Q * 2**13 + 1  # the prime of the openings
COUNT = 8  # coefficients of the secret in this model
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))


def prf(key, *parts, size=32):
    return hashlib.shake_256(key + repr(parts).encode()).digest(size)


def stream(key, *label):
    data = prf(key, *label, size=16 * COUNT)
    return [int.from_bytes(data[16 * n : 16 * n + 16], "little") % P for n in range(COUNT)]


def at(x, points):
    """The value at x of the polynomials of least degree through the points (a, vector), modulo P."""
    total = [0] * COUNT
    for a, y in points:
        num = den = 1
        for b, _ in points:
            if b != a:
                num, den = num * (x - b) % P, den * (a - b) % P
        total = [(t + v * num * pow(den, -1, P)) % P for t, v in zip(total, y)]
    return total


def following(i, f):
    """The f + 1 parties after dealer i, whose points come from streams."""
    return [(i + k - 1) % (2 * f + 1) + 1 for k in range(1, f + 2)]


def dealt(i, f, run_keys, x):
    return at(x, [(j, stream(run_keys[j], "point", i, j)) for j in following(i, f)])


def mask_of(j, f, run_keys, forwarded):
    """Party j's share of the mask, from its run keys and the padded points that the coordinator forwarded to it."""
    parts = [dealt(j, f, run_keys, j)]
    for i, key in run_keys.items():
        pad = stream(key, "point" if j in following(i, f) else "deal", i, j)
        parts.append(pad if j in following(i, f) else [a - b for a, b in zip(forwarded[i, j], pad)])
    return [sum(col) % P for col in zip(*parts)]


def tag(key, named, label, i, j, context):
    return prf(key, label, *((i, j) if named else ()), context, size=48)


def seal(total, i, context, data):
    return xor(data, prf(total, "seal", i, context, size=len(data)))


class Party:
    def __init__(self, i, f, keys, share, rid, form):
        self.i, self.f, self.keys, self.share, self.rid, self.th = i, f, keys, share, rid, rid
        self.layer, self.echo_named, self.layer_named = form
        self.stage = "checked"
        self.run_keys = {j: prf(k, "run", rid, min(i, j), max(i, j)) for j, k in keys.items()}

    def deal(self):
        rest = [j for j in self.keys if j not in following(self.i, self.f)]
        pad = lambda j: stream(self.run_keys[j], "deal", self.i, j)
        return {(self.i, j): [(a + b) % P for a, b in zip(dealt(self.i, self.f, self.run_keys, j), pad(j))] for j in rest}

    def hold(self, forwarded):
        self.mask = mask_of(self.i, self.f, self.run_keys, forwarded)

    def expected(self, label, context):
        return reduce(xor, (tag(k, self.layer_named, label, j, self.i, context) for j, k in self.keys.items()))

    def send(self, label, context, message):
        """The message as it leaves, with the tags of the layer beside it."""
        if not self.layer:
            return message, {}
        box = seal(self.expected(label, context), self.i, context, bytes(48) + repr(message).encode())
        return box, {j: tag(k, self.layer_named, label, self.i, j, context) for j, k in self.keys.items()}

    def end(self):
        if self.stage != "checked":
            return None
        keys, self.run_keys, self.stage = self.run_keys, None, "dropped"
        return self.send("failed", self.rid, keys)

    def commit(self):
        if self.stage != "checked":
            return None
        self.run_keys, self.stage = None, "committed"
        return self.send("view", self.th, {j: tag(k, self.echo_named, "committed", self.i, j, self.th) for j, k in self.keys.items()})

    def enter(self, total, tags):
        """The tests on the reply to the commit echo, and then the share less the mask. A text if a test fails."""
        if self.stage != "committed":
            return "out of order"
        self.stage = "dropped"
        if self.layer and total != self.expected("view", self.th):
            return "the sum of view tags fails"
        for j, k in sorted(self.keys.items()):
            if tags.get(j) != tag(k, self.echo_named, "committed", j, self.i, self.th):
                return f"the tag from party {j} fails"
        self.th, self.stage = prf(self.th, "committed", size=64), "ready"
        return self.send("view", self.th, [(a - b) % P for a, b in zip(self.share, self.mask)])


def world(f, form, rng):
    points = range(1, 2 * f + 2)
    secret = [rng.randrange(-4, 5) % P for _ in range(COUNT)]
    line = [(0, secret)] + [(j, [rng.randrange(P) for _ in range(COUNT)]) for j in range(1, f + 1)]
    keys = {frozenset((i, j)): rng.randbytes(64) for i in points for j in points if i < j}
    rid = rng.randbytes(64)
    parties = {i: Party(i, f, {j: keys[frozenset((i, j))] for j in points if j != i}, at(i, line), rid, form) for i in points}
    forwarded = {k: v for p in parties.values() for k, v in p.deal().items()}
    for p in parties.values():
        p.hold(forwarded)
    return secret, parties, forwarded


def unseal(total, i, context, box):
    data = seal(total, i, context, box)
    return ast.literal_eval(data[48:].decode()) if data[:48] == bytes(48) else None


def honest(f, form, rng):
    """All commit, the coordinator relays true tags, and the shares less masks must fit."""
    _, parties, _ = world(f, form, rng)
    layer = form[0]

    def collect(sent, context):
        total = {i: reduce(xor, (sent[j][1][i] for j in sent if j != i)) if layer else None for i in sent}
        return total, {i: unseal(total[i], i, context, sent[i][0]) if layer else sent[i][0] for i in sent}

    total, echo = collect({i: p.commit() for i, p in parties.items()}, parties[1].th)
    sent = {i: p.enter(total[i], {j: echo[j][i] for j in echo if j != i}) for i, p in parties.items()}
    shares = collect(sent, parties[1].th)[1]
    return all(at(i, list(shares.items())[: f + 1]) == shares[i] for i in shares)


def attack(f, form, rng):
    """The coordinator holds the last f parties. It reaches the honest ones through end, commit and enter alone."""
    secret, parties, forwarded = world(f, form, rng)
    layer, echo_named, layer_named = form
    victim, others, corrupt = 1, list(parties)[1 : f + 1], list(parties)[f + 1 :]
    rid = parties[corrupt[0]].rid
    seen = {}

    def read(i, label, context, sent):
        """Each tag for i is computed with a corrupt key, or is one that its maker has sent, or is i's own tag sent back."""
        box, tags = sent
        if not layer:
            return None, box
        pick = lambda j: (tag(parties[j].keys[i], layer_named, label, j, i, context) if j in corrupt
                          else seen.get((label, context, j, i), tags[j]))
        total = reduce(xor, map(pick, tags))
        return total, unseal(total, i, context, box)

    ends = {j: parties[j].end() for j in others}
    seen.update({("failed", rid, j, i): t for j in others for i, t in ends[j][1].items()})
    shown = {j: read(j, "failed", rid, ends[j])[1] for j in others}
    total, own = read(victim, "view", rid, parties[victim].commit())
    if own is None or None in shown.values():
        return f"{list(shown.values()).count(None)} of {f} disclosures stay sealed, and the victim's echo {'opens' if own else 'too'}"
    tags = {j: own[j] for j in others}
    tags.update({c: tag(parties[c].keys[victim], echo_named, "committed", c, victim, rid) for c in corrupt})
    sent = parties[victim].enter(total, tags)
    if isinstance(sent, str):
        return f"the victim stops, {sent}"
    opened = read(victim, "view", prf(rid, "committed", size=64), sent)[1]
    run_keys = {j: shown[j][victim] for j in others} | {c: parties[c].run_keys[victim] for c in corrupt}
    share = [(a + b) % P for a, b in zip(opened, mask_of(victim, f, run_keys, forwarded))]
    key = at(0, [(victim, share)] + [(c, parties[c].share) for c in corrupt])
    return "the attacker reads the victim's share and the key" if key == secret else "the key stays hidden"


def out_of_order(f, form, rng):
    """End and then the commit echo, and the commit echo and then End. The number of second steps that honest parties take."""
    taken = 0
    for first, second in ((Party.end, Party.commit), (Party.commit, Party.end)):
        parties = list(world(f, form, rng)[1].values())[: f + 1]
        assert all(first(p) for p in parties)
        taken += sum(second(p) is not None for p in parties)
    return taken


FORMS = (
    ("no layer, tags name no direction", (False, False, False)),
    ("no layer, tags name sender and receiver", (False, True, True)),
    ("sealed layer, no tag names a direction", (True, False, False)),
    ("sealed layer, only the tags of echoes name it", (True, True, False)),
    ("sealed layer, only the tags of the layer name it", (True, False, True)),
    ("sealed layer, all tags name it", (True, True, True)),
)
rng = random.Random(2)
for f in (1, 2, 3):
    print(f"f = {f}, {2 * f + 1} parties, an honest coordinator passes in all six forms:", all(honest(f, form, rng) for _, form in FORMS))
    print(f"f = {f}, steps taken out of order in all six forms:", sum(out_of_order(f, form, rng) for _, form in FORMS))
    for name, form in FORMS:
        print(f"f = {f}, {name}: {attack(f, form, rng)}")
