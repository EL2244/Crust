"""Helped Gyre under copies: plays against the printed form, the variant, and the variant less one part.

Run: python3 resets-gyre-helped.py
The plays are those of section 4.3 of proofs/resets-moulin-tracked.md, and H1 to H4 are the changes of its section 4.1.
Real: helpers as state machines that take each step once and can be copied; dealing on streams, with pads, covers and
extraction; lists of digests, tags and seals; round 1 for the bits of the nonce and for the trits of the key, and the two
kept forms of round 2; the second pass of links in key generation, with its MACs, nonces and name; the hand-off of the
nonce, with counts, marks, streams and MACs, and the response of round 2 under pads; the stock verifier.
Ideal: the KEM, the first pass of links, the check and the rest of the circuit. After a batch one approved attempt opens
xi + 8 c s1. After a hand-off round 1 of signing shows the true w1, and each label serves an approved message of its own.
Left out, since a copy and its twin agree on them: the nonces of a batch, the number of groups, and kid, rid, the public
part, the group and the level in a label. Under H3 (b) a sender holds the signers and their nonces from its batch.
The first h helpers are corrupt. In a batch the last helper is copied, and all others are good. No signer is copied.
A refusal in the true run stops the script, so a line that says "refused" tells of the adversary's move.
"""
import copy
from contextlib import contextmanager
from functools import reduce

from _gyre_model import *

CANDIDATES, TRITS = 1292, 2 * (K + L) * N
KEM, ROOTS, PRINTED = {}, {}, b"the name of task and committee"


class Refusal(Exception):
    pass


def need(ok, test):
    if not ok:
        raise Refusal(test)


@contextmanager
def true_run():
    try:
        yield
    except Refusal as test:
        sys.exit(f"the true run was refused at {test}")


def H(*x, n=64):
    return shake256(repr([v.tobytes() if isinstance(v, np.ndarray) else v for v in x]).encode(), n)


def stream(seed, n):
    return np.random.default_rng(list(seed[:32])).integers(0, Q, n)


def mac(*x):
    return int.from_bytes(H(*x, n=32), "little")


def xor(values):
    return reduce(lambda a, b: a ^ b, values)


def seal(node, j, tags, n):
    return stream(H("seal", node, j, xor(tags)), n)


def weights(xs, places):
    """Row r gives the value at places[r] from the values at xs."""
    return np.array([lagrange(xs, x) for x in places], dtype=np.int64)


def digest(name, j, handed):
    return H("handed", name, j, *[handed[at] for at in sorted(handed)])


class Shape:
    def __init__(self, M, h, k, randoms, covers):
        self.M, self.h, self.k, self.slots = M, h, k, [-s for s in range(k)]
        self.count = [-(-n // (M - h)) for n in (randoms, covers)]
        self.extract = np.array([[pow(i + 1, o, Q) for i in range(M)] for o in range(M - h)], dtype=np.int64)

    def drawn(self, use, i):
        """The helpers whose points of dealer i's random sharings (use 0) or covers (use 1) come from streams."""
        return [(i + t) % self.M for t in (range(self.k, self.M) if use else range(1, self.h + self.k + 1))]

    def factor(self, j, squares):
        """Helper j's point of the inverse roots of the opened squares, a public value."""
        at = H(squares)
        if at not in ROOTS:
            ROOTS.clear()
            ROOTS[at] = inverse(root(squares))
        return weights(self.slots, [j + 1])[0] @ ROOTS[at] % Q


class Helper:
    def __init__(self, g, j, keys, name, rules, expect=None):
        self.g, self.j, self.keys, self.name, self.node, self.rules, self.expect = g, j, keys, name, name, rules, expect
        self.stage = 0

    def step(self, n):
        need(self.stage == n, "the order of steps")
        self.stage += 1

    def stream(self, use, dealer, receiver):
        key = self.keys[receiver if dealer == self.j else dealer]
        return stream(H("deal", key, self.name, use, dealer, receiver), self.g.count[use % 2])

    def deal(self):
        """Random sharings of degree h + k - 1, then covers. Uses 2 and 3 are the pads."""
        self.step(0)
        g, out, self.own = self.g, {}, []
        for use in (0, 1):
            drawn = g.drawn(use, self.j)
            rest = [l for l in range(g.M) if l not in drawn]
            w = weights([l + 1 for l in drawn] + (g.slots if use else []), [l + 1 for l in rest])[:, :len(drawn)]
            for l, p in zip(rest, w @ np.array([self.stream(use, self.j, l) for l in drawn]) % Q):
                if l == self.j:
                    self.own.append(p)
                else:
                    out[l, use] = (p + self.stream(2 + use, self.j, l)) % Q
        return out

    def take(self, handed, digests, macs=None):
        self.step(1)
        g, j = self.g, self.j
        need(self.expect is None or macs == self.expect, "the MACs on the name")
        if "H1" in self.rules:
            need(digests[j] == digest(self.name, j, handed), "the own digest")
            self.node = H("common", self.node, digests)
        point = lambda use, i: self.own[use] if i == j else self.stream(use, i, j) if j in g.drawn(use, i) else handed[i, use] - self.stream(2 + use, i, j)
        self.random, self.cover = ((g.extract @ (np.array([point(use, i) for i in range(g.M)]) % Q) % Q).T.reshape(-1) for use in (0, 1))

    def show(self, value, kept):
        """The node is a hash of public values, and rides along for the reader."""
        n = len(value)
        body, self.cover = value - self.cover[:n], self.cover[n:]
        if kept:
            body, self.random = body - self.random[:n], self.random[n:]
        if "H2" in self.rules:
            body = body + seal(self.node, self.j, [mac("tag", k, l, self.j, self.node) for l, k in self.keys.items()], n)
        return dict(j=self.j, node=self.node, body=body % Q, tags={l: mac("tag", k, self.j, l, self.node) for l, k in self.keys.items()})

    def squares(self, n, kept):
        self.step(2)
        self.a, self.random = self.random[:n], self.random[n:]
        return self.show(self.a * self.a % Q, kept)

    def forms(self, squares):
        """Round 2 keeps 296 + S and 941,781 + S' for each candidate of 23 bits."""
        self.step(3)
        self.node = H("common", self.node, squares)
        bits = ((1 + self.a * self.g.factor(self.j, squares)) % Q * inverse(2) % Q).reshape(-1, 23)
        ones = bits[:, 13:].sum(1)
        return self.show(np.concatenate([296 + ones, 941781 + ones + 13 - bits[:, :13].sum(1)]) % Q, True)


class Batch:
    """The true run up to round 1, and the moves of the adversary, which reads messages and corrupt helpers."""

    def __init__(self, g, helpers, n, kept, macs=None):
        self.g, self.p, self.n, self.kept, self.j, self.name = g, helpers, n, kept, g.M - 1, helpers[0].name
        self.seals = "H2" in helpers[0].rules
        dealt = [x.deal() for x in helpers]
        self.handed = [{(i, use): v for i, out in enumerate(dealt) for (l, use), v in out.items() if l == j} for j in range(g.M)]
        self.digests = [digest(self.name, j, self.handed[j]) for j in range(g.M)]
        self.before = copy.deepcopy(helpers[self.j])
        for j, x in enumerate(helpers):
            x.take(self.handed[j], self.digests, macs and macs[j])
        self.first = [x.squares(n, kept) for x in helpers]
        self.after = copy.deepcopy(helpers[self.j])
        self.known = {l: helpers[l].keys[self.j] for l in range(g.h)}

    def values(self):
        """For the judge alone: the slots of the sharings, whose degree it tests."""
        g, points = self.g, np.array([x.a for x in self.p])
        xs = list(range(1, g.h + g.k + 1))
        assert (weights(xs, range(1, g.M + 1)) @ points[:len(xs)] % Q == points).all()
        return weights(xs, g.slots) @ points[:len(xs)] % Q

    def read(self, m, sent, keys=None):
        """Corrupt helpers tag any node under their keys. Of good helpers there are only the tags that they sent."""
        if not self.seals:
            return m["body"]
        j = m["j"]
        tags = [mac("tag", keys[l], l, j, m["node"]) if keys and l in keys else x["tags"][j] for l, x in enumerate(sent) if l != j]
        return (m["body"] - seal(m["node"], j, tags, len(m["body"]))) % Q

    def lanes(self, sent):
        return weights(list(range(1, self.g.M + 1)), self.g.slots) @ np.array([self.read(m, sent) for m in sent]) % Q

    def point(self, twin, keys, handed):
        """Points and masks are linear in streams and handed values. So two runs of the public code, on made-up keys for
        the honest pairs, differ by the moves at the copy, and two squares give the point."""
        runs = []
        for ks, hd in ((self.known, self.handed[self.j]), (keys, handed)):
            x = Helper(self.g, self.j, {l: ks.get(l, b"") for l in range(self.j)}, self.name, set())
            x.deal()
            x.take(hd, None)
            body = x.squares(self.n, self.kept)["body"]
            runs.append((x.a, x.a * x.a - body))
        move, shift = (runs[1][0] - runs[0][0]) % Q, (runs[1][1] - runs[0][1]) % Q
        d = self.read(twin, self.first, keys) - self.read(self.first[self.j], self.first)
        return (d + shift - move * move) % Q * inverse(2 * move) % Q

    def false_point(self, rng, twin, true_list):
        handed = dict(self.handed[self.j])
        handed[0, 0] = (handed[0, 0] + rng.integers(1, Q, self.g.count[0])) % Q
        twin.take(handed, self.digests if true_list else self.digests[:-1] + [digest(self.name, self.j, handed)])
        return self.point(twin.squares(self.n, self.kept), self.known, handed)

    def false_squares(self, squares, copied):
        """Copy b gets four times the square of bit b of each candidate in slot 0."""
        with true_run():
            g, sent = self.g, [x.forms(squares) for x in self.p]
        true, factor, out = self.read(sent[self.j], sent), g.factor(self.j, squares), np.zeros((CANDIDATES, 23), dtype=np.int64)
        for b in range(23):
            other = squares.copy()
            other[0, b::23] = other[0, b::23] * 4 % Q
            twin = copy.deepcopy(self.after) if copied else self.p[self.j]
            d = (self.read(twin.forms(other), sent, self.known) - true)[CANDIDATES:]
            out[:, b] = d * (2 if b >= 13 else -2) % Q * inverse((g.factor(self.j, other) - factor)[b::23]) % Q
        return out.reshape(-1)


def pair_keys(M, rng):
    pair = {(i, j): rng.bytes(32) for i in range(M) for j in range(i + 1, M)}
    return [{l: pair[min(j, l), max(j, l)] for l in range(M) if l != j} for j in range(M)]


def wins(key, s1, rng):
    """The judge: the guess is the true s1, and it signs a message that nobody approved."""
    return s1 is not None and bool((s1 == key.s1).all()) and forges(key.pk, s1, rng)


def signing(M, h, k, rules, how, seed, true_list=False, copied=True):
    rng, bits = np.random.default_rng(seed), 23 * CANDIDATES
    g = Shape(M, h, k, bits + 2 * CANDIDATES, bits + 2 * CANDIDATES)
    with true_run():
        b = Batch(g, [Helper(g, j, keys, H("batch"), rules) for j, keys in enumerate(pair_keys(M, rng))], bits, False)
    key, squares, values = Key(rng), b.lanes(b.first), b.values()
    roots = root(squares)
    assert (squares == values * values % Q).all() and roots[0].all()
    c, psi, _, _ = Attempt(key, rng, nonce_from_bits((values[0] == roots[0]).astype(np.int64))).run(b"approved")
    point = b.false_point(rng, b.before if copied else b.p[b.j], true_list) if how == "point" else b.false_squares(squares, copied)
    w = lagrange(g.slots + list(range(1, h + 1)), M)  # h + 1 points leave one equation in the k signs
    target = (point - sum(u * b.p[l].a % Q for l, u in enumerate(w[k:]))) % Q
    signs = all_signs(k)
    hits = signs @ (roots * np.array(w[:k])[:, None] % Q) % Q == target
    if not hits.any(0).all():
        return False
    unsure, guess = np.flatnonzero(hits.sum(0) > 1), (signs[hits.argmax(0), 0] == 1).astype(np.int64)
    for pick in itertools.islice(itertools.product([0, 1], repeat=len(unsure)), 256):
        guess[unsure] = pick
        xi = nonce_from_bits(guess)
        s1 = divide(psi - xi, 8 * c) if fits(xi, psi) else None
        if s1 is not None and np.abs(s1).max() <= ETA:  # a public test of the guess
            return wins(key, s1, rng)
    return False


def encapsulate(ek, coins):
    ct = H("ciphertext", ek, coins)
    KEM[ct] = ek, H("secret", ek, coins)
    return ct, KEM[ct][1]


class Linker:
    """A helper in step 0 of key generation, from the second pass on. pair holds the keys of the first pass."""

    def __init__(self, g, j, pair, seed, rules):
        self.g, self.j, self.pair, self.seed, self.rules, self.ek = g, j, pair, seed, rules, H("fresh key", seed)
        self.got = None

    def send(self, eks):
        self.eks = eks
        self.sent = {l: encapsulate(eks[l], H("coins", self.seed, eks[l], l)) for l in self.pair}
        return {l: self.message(l) for l in self.pair}

    def message(self, l):
        return self.sent[l][0], mac("link", self.pair[l], PRINTED, self.j, l, self.eks[self.j], self.eks[l], self.sent[l][0])

    def link(self, got):
        """Tests the MACs, decapsulates and gives the nonce of H4."""
        need(self.got is None, "the order of steps")
        true = lambda l, ct: mac("link", self.pair[l], PRINTED, l, self.j, self.eks[l], self.ek, ct)
        need(all(m == true(l, ct) and KEM[ct][0] == self.ek for l, (ct, m) in got.items()), "the MACs on the links")
        self.got = {l: (ct, KEM[ct][1]) for l, (ct, _) in got.items()}
        self.nonce = H("nonce", self.eks, [(l, self.sent[l][0], self.got[l][0]) for l in sorted(self.pair)])
        return self.nonce

    def helper(self, nonces):
        """The helper of the first batch, and its MACs on the name."""
        j, name, expect = self.j, PRINTED, None
        if "H4" in self.rules:
            need(nonces[j] == self.nonce, "the own nonce")
            name = H("name", name, nonces)
            expect = {l: mac("on name", H("pair", name, k), name, l, j) for l, k in self.pair.items()}
        run = {l: H("run", name, *sorted([(j, self.sent[l][1]), (l, self.got[l][1])])) for l in self.pair}
        macs = {l: mac("on name", H("pair", name, k), name, j, l) for l, k in self.pair.items()}
        return Helper(self.g, j, run, H("batch", name), self.rules, expect), macs


def keygen(M, h, rules, seed, true_list=False, copied=True):
    """One slot. A trit is the class of a among the cube roots of a^3, and h + 1 points give a."""
    rng, g, j, a = np.random.default_rng(seed), Shape(M, h, 1, 2 * TRITS, TRITS), M - 1, h - 1
    p = [Linker(g, i, keys, rng.bytes(32), rules) for i, keys in enumerate(pair_keys(M, rng))]
    sent = [x.send([y.ek for y in p]) for x in p]
    twin, got = copy.deepcopy(p[j]), lambda i: {l: sent[l][i] for l in range(M) if l != i}
    with true_run():
        nonces = [x.link(got(i)) for i, x in enumerate(p)]
        made = [x.helper(nonces) for x in p]
        macs = [{l: made[l][1][i] for l in range(M) if l != i} for i in range(M)]
        b = Batch(g, [x for x, _ in made], TRITS, True, macs)
    trit = lambda v: (lambda u: np.where(u == 1, 0, np.where(u == pow(10, (Q - 1) // 3, Q), 1, -1)))(v * inverse(power(power(v, 3), 1862315)) % Q)
    secret = lambda v: (3 * trit(v)[0::2] + trit(v)[1::2]).reshape(K + L, N)
    s = secret(b.values()[0])
    key = Key(rng, s[:L], s[L:])
    # Corrupt helper a sends the copy another ciphertext under a true MAC. The list of nonces holds the copy's own, or is the true one.
    twin = twin if copied else p[j]
    p[a].sent[j] = encapsulate(twin.ek, rng.bytes(32))
    other = nonces[:j] + [twin.link({**got(j), a: p[a].message(j)})]
    other = nonces if true_list else other
    theirs = [x.helper(other) for x in p[:h]]
    x = twin.helper(other)[0]
    x.deal()
    x.take(b.handed[j], b.digests[:j] + [digest(x.name, j, b.handed[j])], {**macs[j], **{l: m[j] for l, (_, m) in enumerate(theirs)}})
    point = b.point(x.squares(TRITS, True), {l: y.keys[j] for l, (y, _) in enumerate(theirs)}, b.handed[j])
    guess = secret(interpolate(list(range(1, h + 1)) + [M], [b.p[l].a for l in range(h)] + [point], 0))[:L]
    return wins(key, guess, rng)


class Rules:
    """The record of the key at one slot and level 1: form (a) with the count e0, or form (b). As printed e0 is 0."""

    def __init__(self, M, h, e0, ahead):
        self.M, self.h, self.e0, self.ahead = M, h, e0, ahead

    def test(self, S, senders):
        need(len(set(S)) == len(S) == 2 and len(set(senders)) == len(senders) and set(senders) <= set(range(self.M)), "the lists")
        need(len(senders) > 2 * self.h and 2 * len(senders) > self.M + self.h + self.e0, "the count")


class Sender:
    def __init__(self, rules, a, point, links, named):
        self.rules, self.a, self.point, self.links, self.named, self.spent = rules, a, point, links, named, False

    def send(self, S, nonces, senders):
        self.rules.test(S, senders)
        need(all(0 <= j < len(self.links) for j in S) and self.a in senders and not self.spent and (not self.rules.ahead or (S, nonces) == self.named), "the request")
        self.spent = True
        return self.message(S, nonces, senders)

    def message(self, S, nonces, senders):
        lab = H("label", S, nonces, senders)
        return (self.point - sum(stream(H("hand-off", self.links[j], lab), L * N) for j in S)) % Q, {j: mac("mac", self.links[j], lab) for j in S}


class Signer:
    def __init__(self, rules, j, share, links, pair, seed):
        self.rules, self.j, self.share, self.links, self.pair, self.seed = rules, j, share, links, pair, seed
        self.count, self.live, self.marks = 0, set(), set()

    def nonce(self):
        self.count += 1
        self.live.add(H("signer nonce", self.seed, self.j, self.count))
        return H("signer nonce", self.seed, self.j, self.count)

    def take(self, S, nonces, senders, tag):
        self.rules.test(S, senders)
        own, lab = nonces[S.index(self.j)], H("label", S, nonces, senders)
        need(own in self.live, "the live nonce")
        if not self.rules.ahead:
            self.live.remove(own)
        need(tag == xor([mac("mac", self.links[a], lab) for a in senders]), "the MACs of the senders")
        if self.rules.ahead:
            need(own not in self.marks, "the mark of a signer")
            self.marks.add(own)
        self.hold(S, nonces, senders)

    def hold(self, S, nonces, senders):
        lab = H("label", S, nonces, senders)
        w = lagrange([a + 1 for a in senders], 0)
        self.held = S, lab, sum(u * stream(H("hand-off", self.links[a], lab), L * N) % Q for u, a in zip(w, senders)) % Q

    def respond(self, message, c):
        """Round 2 on an approved message, once for a take."""
        (S, lab, xi), self.held = self.held, None
        peer = S[1 - S.index(self.j)]
        pad = stream(H("pad", self.pair[peer], lab, message), L * N) * (1 if self.j < peer else -1)
        u = lagrange([i + 1 for i in S], 0)[S.index(self.j)]
        return (xi + 8 * mul(c, u * self.share % Q).reshape(-1) + pad) % Q


def handoff(M, h, copies, size, e0, ahead, second, cheat, seed):
    """One group of one slot, at 2 of 3. The adversary names two sets of senders of one size, with the fewest good helpers
    in both. The second label goes to another set of signers, or to the same set on fresh nonces or on the first ones.
    Corrupt helpers skip their tests, and so does signer 0 if cheat is set. A copied helper has a process for each label.
    Where a sender refuses, the adversary goes on with made-up values in its place."""
    rng, rules = np.random.default_rng(seed), Rules(M, h, e0, ahead)
    key = Key(rng)
    attempt, slope = Attempt(key, rng), rng.integers(0, Q, (L, N))
    co = [attempt.xi.reshape(-1)] + [rng.integers(0, Q, L * N) for _ in range(h)]
    link, pair = [[rng.bytes(32) for j in range(3)] for a in range(M)], pair_keys(3, rng)
    signers = [Signer(rules, j, (key.s1 + slope * (j + 1)) % Q, [row[j] for row in link], pair[j], rng.bytes(32)) for j in range(3)]
    named = ((0, 1), [signers[j].nonce() for j in (0, 1)])
    first = [Sender(rules, a, sum(v * pow(a + 1, d, Q) % Q for d, v in enumerate(co)) % Q, link[a], named) for a in range(M)]
    twice = h + copies
    again = copy.deepcopy(first[:twice]) + first[twice:]
    last = list(range(twice)) + list(range(M - 1, twice - 1, -1)) if twice < size else list(range(M - 1, -1, -1))

    def label(S, nonces, senders, processes, message):
        sent = []
        for a in senders:
            try:
                sent.append((processes[a].message if a < h else processes[a].send)(S, nonces, senders))
            except Refusal:
                sent.append((rng.integers(0, Q, L * N), {j: mac(rng.bytes(32)) for j in S}))
        for j in S:
            if cheat and j == 0:
                signers[j].hold(S, nonces, senders)
            else:
                signers[j].take(S, nonces, senders, xor([m[j] for _, m in sent]))
        c = challenge(message_hash(key.pk, message), attempt.w1)[1]
        kept = sum(u * v % Q for u, (v, _) in zip(lagrange([a + 1 for a in senders], 0), sent))
        return c, (kept + sum(signers[j].respond(message, c) for j in S)).reshape(L, N) % Q

    if 2 * size > M + h + e0:
        with true_run():
            c, psi = label(*named, list(range(size)), first, b"approved first")
        assert (psi == (attempt.xi + 8 * zmul(c, key.s1)) % Q).all()
    else:
        c, psi = label(*named, list(range(size)), first, b"approved first")
    S = (0, 2) if second == "another set" else (0, 1)
    nonces = named[1] if second == "the first nonces" else [signers[j].nonce() for j in S]
    c2, psi2 = label(S, nonces, sorted(last[:size]), again, b"approved second")
    return wins(key, divide(psi - psi2, 8 * (c - c2)), rng)


def play(kind, text, run, *args, **options):
    try:
        got, words = run(*args, **options), ("recovered", "not recovered")
    except Refusal as test:
        got, words = False, ("", f"refused at {test}")
    report(kind, text, got, words)


FORMS = [("as printed", set()), ("H2 without H1", {"H2"}), ("H1 without H2", {"H1"}), ("H1 and H2", {"H1", "H2"})]
for M, h, k in [(7, 2, 2), (25, 8, 5)]:
    where = f"{M} helpers, {h} corrupt, {k} slots"
    for form, rules in FORMS:
        play("mend" if len(rules) == 2 else "event", f"{where}, one copy on a false dealt point, {form}", signing, M, h, k, rules, "point", 1)
    play("mend", f"{where}, one copy on a false dealt point, H1 and H2, the true list of digests", signing, M, h, k, {"H1", "H2"}, "point", 1, true_list=True)
    play("control", f"{where}, no copy, a false dealt point, as printed", signing, M, h, k, set(), "point", 1, copied=False)
    for form, rules in FORMS:
        play("mend" if "H2" in rules else "event", f"{where}, 23 copies on false squares, {form}", signing, M, h, k, rules, "squares", 1)
    play("control", f"{where}, no copy, false squares, as printed", signing, M, h, k, set(), "squares", 1, copied=False)
for M, h in [(5, 2), (25, 8)]:
    where = f"key generation, {M} helpers, {h} corrupt"
    for kind, form, rules in [("event", "as printed", set()), ("event", "H1 and H2 without H4", {"H1", "H2"}), ("mend", "H1, H2 and H4", {"H1", "H2", "H4"})]:
        play(kind, f"{where}, one copy on another run key, {form}", keygen, M, h, rules, 1)
    play("mend", f"{where}, one copy on another run key, H1, H2 and H4, the true list of nonces", keygen, M, h, {"H1", "H2", "H4"}, 1, true_list=True)
    play("control", f"{where}, no copy, another run key, as printed", keygen, M, h, set(), 1, copied=False)
OTHER, FRESH, FIRST = "another set", "fresh nonces", "the first nonces"
for kind, M, h, e, size, e0, ahead, second in [
        ("event", 7, 2, 1, 5, 0, False, OTHER), ("control", 7, 2, 0, 5, 0, False, OTHER), ("mend", 7, 2, 1, 5, 2, False, OTHER),
        ("mend", 7, 2, 1, 6, 2, False, OTHER), ("mend", 7, 2, 2, 6, 2, False, OTHER), ("event", 7, 2, 3, 6, 2, False, OTHER),
        ("event", 25, 8, 1, 17, 0, False, OTHER), ("control", 25, 8, 0, 17, 0, False, OTHER), ("mend", 25, 8, 1, 17, 2, False, OTHER),
        ("mend", 25, 8, 2, 18, 2, False, OTHER), ("event", 25, 8, 3, 18, 2, False, OTHER),
        ("event", 7, 2, 5, 7, 4, False, OTHER), ("event", 7, 2, 5, 7, 4, False, FRESH), ("mend", 7, 2, 5, 7, 0, True, OTHER),
        ("mend", 7, 2, 5, 7, 0, True, FRESH), ("mend", 7, 2, 5, 7, 0, True, FIRST), ("mend", 7, 2, 5, 5, 0, True, FIRST)]:
    cheat = kind != "event"
    form = "signers named ahead" if ahead else f"signers named late, e0 = {e0}"
    text = f"hand-off, {M} helpers, {h} corrupt, {e} copied, {size} senders, {form}, second label on {second}"
    play(kind, text + (", one signer corrupt" if cheat else ""), handoff, M, h, e, size, e0, ahead, second, cheat, 1)
