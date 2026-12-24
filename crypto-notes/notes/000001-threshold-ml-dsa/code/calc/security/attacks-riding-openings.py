"""Openings that ride on the votes: four ways to the group key, and two ways to waste or stop the signatures.

Run: python3 attacks-riding-openings.py   (about two minutes)

The design (proofs/aimed-check-riding-openings.md, section 2), among N = 3f + 1 validators with quorum T = 2f + 1.
A batch deals, for each view, a seed and three nonces. [a] is a sharing of degree f.
  Public: the hash of the seed, and for each nonce the padded commitment d = A y1 + y2 + Pad(seed).
  Shared: the seed as W at degree 2f and as S at degree f, zero as Z at degree 2f, [s1], and for each nonce
  [y1 + Pad(tau)] and the pad key [tau].
  1. With its notarize vote on a digest B, validator j sends W(j) + B Z(j). T such points on one digest give the seed.
  2. With a notarization it sends S(j), so that f silent validators cannot keep the seed shut. f + 1 points give the seed.
  3. With a notarization on B and the seed, it opens w, forms the challenge c on B, and sends its point of y1 + Pad(tau) + c s1.
  4. At finality it sends its point of tau if the nonce passes the test, and of 0 if not. T points on one polynomial open a value.
Three rules of the protocol for the batch matter here.
  Map: a record in a final block names a batch, the last valid record and a first view at or above the end of the last range.
    It counts only in the epoch of its batch, and the nonces of the batch then serve the views from that first view on.
  Entry: the long-term key is shared at degree 2f. The batch holds [r], each member j deals a mask [m_j] and publishes
    s1(j) - m_j, a coordinator names a set E of such entries, and each member sends its point of r - sum over E of l_j m_j,
    with the Lagrange weights l_j of E. For a set of T entries this gives s1 - r, and so [s1].
  Bar: a coordinator that finds a member silent accuses it, and no batch of the epoch invites a member with f + 1 accusers.

The moves. The adversary runs the network, reads all messages and holds f validators.
  Forged vote: a corrupt leader shows B1 to f + 1 honest validators and B2 to the other f. One forged vote completes a
    second notarization. One honest answer on each, with f corrupt points, opens y1 + Pad(tau) + c s1 under two challenges.
  Memories: f + 1 points of [s1] give s1, where the sharing of the long-term key needs 2f + 1.
  Burnt nonces: corrupt leaders show their block to f honest validators, and the cheaters cast no other vote than nullify.
    The map gives the nonces of such a view to no other view.
  Two ranges: the name of a batch is a hash, so only its members know its epoch. A corrupt coordinator runs a batch for the
    next epoch without honest j, and a corrupt leader records it too early. Its members refuse the record and j takes it.
    A true batch is then recorded twice, once on each last record, and j answers in another view than the others.
    The rule that stops it: a record carries its epoch, and validity reads the bytes of blocks alone.
  Short set: the coordinator shows one member the corrupt entries alone, whose masks it knows. That member's point is
    point f + 1 of r, and a full set at another member gives s1 - r. The rule that stops it: a member refuses fewer than T entries.
  Shut out: a slow link gives one honest accuser, and f cheaters join it. They then send no points, and 2f points open nothing.

Real: ML-DSA-65's ring, key and format, the votes, and OpenSSL's verifier for votes, group signatures and forgeries.
Ideal: the dealing, the proofs of the entries, and the test, which a box computes on a Gaussian nonce (the masked test
value is left out). A forged vote is one signature under an honest vote key, given to the adversary, and the honest
accusation is given as an event. Nobody sends false points, so there are no tags on points. No move reads the test.
"""
import hashlib
from itertools import combinations

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

from _mldsa65 import *

P = 2**255 - 19  # the field of seeds and pad keys
WIDTH1, WIDTH2, NONCES, RANGE = 100_000, 8_000, 3, 30


def H(*a): return hashlib.shake_256(repr(a).encode()).digest(32)
def pad(tag, key, rows): return np.frombuffer(shake256(H(tag, key), 8 * rows * N), np.uint64).reshape(rows, N).__mod__(np.uint64(Q)).astype(np.int64)
def element(rng): return int.from_bytes(rng.bytes(40), "little") % P
def message(view, digest): return b"final" + view.to_bytes(8, "little") + digest
def vote_text(kind, view, digest): return repr((kind, view, digest)).encode()


def stock(pk, text, sig):
    try:
        return mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig, text) is None
    except InvalidSignature:
        return False


def share(rng, secret, degree, n, p=Q):
    """Points 1 to n of a random polynomial with this value at 0."""
    more = [element(rng) if p == P else rng.integers(0, Q, secret.shape) for _ in range(degree)]
    return {j: sum(c * pow(j, e, p) % p for e, c in enumerate([secret % p] + more)) % p for j in range(1, n + 1)}


def at_zero(points, p=Q): return interpolate(list(points), list(points.values()), 0, p)


def agreed(points, f, p=Q):
    """The value at 0, once 2f + 1 points lie on one polynomial of degree f."""
    if len(points) < 2 * f + 1:
        return None
    xs = list(points)
    base = [points[x] for x in xs[:f + 1]]
    same = all(np.all(interpolate(xs[:f + 1], base, x, p) == points[x]) for x in xs[f + 1:])
    return interpolate(xs[:f + 1], base, 0, p) if same else None


class Batch:
    """The ideal dealing for a range of views, and the ideal test."""

    def __init__(b, rng, key, n, f, views, name):
        b.key, b.name, b.public, b.secret = key, name, [], []
        b.memory = {j: dict(s1=x, groups=[]) for j, x in share(rng, key.s1, f, n).items()}
        for _ in range(views):
            seed, nonces, padded, points = element(rng), [], [], []
            W, Z, S = share(rng, seed, 2 * f, n, P), share(rng, 0, 2 * f, n, P), share(rng, seed, f, n, P)
            for k in range(NONCES):
                y1, y2 = np.rint(rng.normal(0, WIDTH1, (L, N))).astype(np.int64), np.rint(rng.normal(0, WIDTH2, (K, N))).astype(np.int64)
                tau = element(rng)
                nonces.append((y1, y2, rng.random(), share(rng, tau, f, n, P), share(rng, 0, f, n, P)))
                padded.append((apply(key.A, y1) + y2 + pad(("w", k), seed, K)) % Q)
                points.append(share(rng, y1 + pad("z", tau, L), f, n))
            b.public.append(dict(hash=H("seed", seed), d=padded))
            b.secret.append(nonces)
            for j in b.memory:
                b.memory[j]["groups"].append(dict(W=W[j], Z=Z[j], S=S[j], Y=[x[j] for x in points]))

    def test(b, group, k, c, j):
        y1, y2, coin, tau, zero = b.secret[group][k]
        v1, v2 = zmul(c, b.key.s1), zmul(c, b.key.s2)
        score = sum(((v * v).sum() - 2.0 * ((y + v) * v).sum()) / (2 * s * s) for y, v, s in ((y1, v1, WIDTH1), (y2, v2, WIDTH2)))
        return (tau if np.log(coin) < score - 0.5 else zero)[j]


def opened(pk, public, seed, k, view, digest):
    """The high bits of the commitment and the challenge of one nonce."""
    w1 = high(public["d"][k] - pad(("w", k), seed, K))
    return (w1, *challenge(message_hash(pk, message(view, digest)), w1))


class Validator:
    """Steps on messages. Each step gives the messages that it sends to all."""

    def __init__(s, j, f, vote_key, vote_keys, pk, drop):
        s.j, s.f, s.T, s.vote_key, s.vote_keys, s.pk, s.drop = j, f, 2 * f + 1, vote_key, vote_keys, pk, drop
        s.journal, s.cert, s.final, s.seed, s.got, s.answered, s.released, s.signature = {}, {}, set(), {}, {}, set(), set(), {}
        s.batches, s.first, s.last, s.end, s.recorded = {}, {}, None, 0, set()

    def join(s, batch, epoch): s.batches[batch.name] = (batch, epoch)

    def record(s, epoch, r):
        """A record in a final block of this epoch."""
        known = s.batches.get(r["batch"], (None, None))[1]
        claimed = (epoch if known is None else known) if "a record carries its epoch" in s.drop else r["epoch"]
        if claimed == epoch and r["last"] == s.last and r["first"] >= s.end and r["batch"] not in s.recorded:
            s.recorded.add(r["batch"])
            s.last, s.end = H(sorted(r.items())), r["first"] + RANGE
            if known == epoch:
                s.first[r["batch"]] = r["first"]

    def serving(s, view):
        for name, first in s.first.items():
            batch = s.batches[name][0]
            if 0 <= view - first < len(batch.public):
                return batch, view - first, batch.memory[s.j]["groups"][view - first]

    def cast(s, kind, view, digest=None):
        """The voter's rules: one notarize vote in a view, never finalize and nullify, finalize only on a notarization."""
        mine = s.journal.setdefault(view, {})
        if kind in mine or {kind, *mine} >= {"finalize", "nullify"} or kind == "finalize" and s.cert.get(view) != digest:
            return []
        mine[kind] = digest
        out = [dict(step="vote", j=s.j, kind=kind, view=view, digest=digest, sig=s.vote_key.sign(vote_text(kind, view, digest)))]
        if kind == "notarize" and (x := s.serving(view)):
            out.append(dict(step="lock", j=s.j, view=view, digest=digest, point=(x[2]["W"] + int.from_bytes(digest, "little") * x[2]["Z"]) % P))
        return out

    def passes(s, kind, view, digest, votes):
        return len(votes) >= s.T and all(stock(s.vote_keys[i], vote_text(kind, view, digest), sig) for i, sig in votes.items())

    def certificate(s, kind, view, digest, votes):
        if not s.passes(kind, view, digest, votes):
            return []
        out = []
        if kind == "notarize" and view not in s.cert:
            s.cert[view] = digest
            if x := s.serving(view):
                out = [dict(step="seed", j=s.j, view=view, digest=None, point=x[2]["S"])]
        if kind == "finalize" and s.cert.get(view) == digest:
            s.final.add(view)
        return out + s.settle(view)

    def take(s, m):
        if m["step"] == "vote":
            return []
        s.got.setdefault((m["step"], m["view"], m["digest"], m.get("k")), {}).setdefault(m["j"], m["point"])
        return s.settle(m["view"])

    def settle(s, view):
        if not (x := s.serving(view)):
            return []
        batch, group, mine = x
        for (step, v, _, _), points in s.got.items():
            need = {"lock": s.T, "seed": s.f + 1}.get(step)
            if v == view and view not in s.seed and need and len(points) >= need:
                seed = at_zero(dict(list(points.items())[:need]), P)
                if H("seed", seed) == batch.public[group]["hash"]:
                    s.seed[view] = seed
        if view not in s.cert or view not in s.seed:
            return []
        out, digest = [], s.cert[view]
        for k in range(NONCES):
            if (view, k) not in s.answered:
                s.answered.add((view, k))
                c = opened(s.pk, batch.public[group], s.seed[view], k, view, digest)[2]
                out.append(dict(step="answer", j=s.j, view=view, digest=digest, k=k, point=(mine["Y"][k] + mul(c, batch.memory[s.j]["s1"])) % Q))
            if view in s.final and (view, k) not in s.released:
                s.released.add((view, k))
                c = opened(s.pk, batch.public[group], s.seed[view], k, view, digest)[2]
                out.append(dict(step="release", j=s.j, view=view, digest=digest, k=k, point=batch.test(group, k, c, s.j)))
        return out

    def assemble(s, view):
        """The signature on a final block, if a nonce passed and enough points have come."""
        if view in s.final and view in s.seed:
            batch, group, _ = s.serving(view)
            for k in range(NONCES):
                z, tau = (agreed(s.got.get((step, view, s.cert[view], k), {}), s.f, p) for step, p in (("answer", Q), ("release", P)))
                if z is not None and tau:
                    w1, ct, c = opened(s.pk, batch.public[group], s.seed[view], k, view, s.cert[view])
                    if sig := finish(expand_a(s.pk[:32]), unpack(s.pk[32:], 10).reshape(K, N), w1, ct, c, centre(z - pad("z", tau, L))):
                        return sig


class World:
    """The network and the cheaters. It holds the memories of the corrupt validators, and all that was sent."""

    def __init__(w, seed, f, drop=()):
        w.rng, w.f, w.n, w.T = np.random.default_rng(seed), f, 3 * f + 1, 2 * f + 1
        w.key = Key(w.rng)  # only the batch and the judge read its secrets
        keys = {j: mldsa.MLDSA65PrivateKey.from_seed_bytes(w.rng.bytes(32)) for j in range(1, w.n + 1)}
        public = {j: k.public_key().public_bytes_raw() for j, k in keys.items()}
        w.v = {j: Validator(j, f, keys[j], public, w.key.pk, set(drop)) for j in keys}
        w.bad = [int(j) for j in w.rng.choice(list(keys), f, replace=False)]
        w.good, w.seen, w.names = [j for j in keys if j not in w.bad], [], {}

    def batch(w, epoch, members=None, views=RANGE):
        b = Batch(w.rng, w.key, w.n, w.f, views, H("batch", epoch, w.rng.bytes(16)))
        for j in members or w.v:
            w.v[j].join(b, epoch)
        w.names[b.name] = b
        return b

    def record(w, epoch, batch, last, first, says=None):
        r = dict(batch=batch.name, last=last, first=first, epoch=says or epoch)
        for x in w.v.values():
            x.record(epoch, r)
        return H(sorted(r.items()))

    def send(w, messages, to):
        """Delivers messages, and then the answers of the same validators among themselves."""
        while messages:
            w.seen += messages
            messages = [y for m in messages for j in to for y in w.v[j].take(m)]

    def votes(w, kind, view, digest): return {m["j"]: m["sig"] for m in w.seen if m["step"] == "vote" and (m["kind"], m["view"], m["digest"]) == (kind, view, digest)}
    def cast(w, who, kind, view, digest=None): return [m for j in who for m in w.v[j].cast(kind, view, digest)]
    def show(w, who, kind, view, digest, votes): return [m for j in who for m in w.v[j].certificate(kind, view, digest, votes)]

    def lie(w, kind, view, digest):
        """Corrupt votes, free of the voter's rules, with their points."""
        for j in w.bad:
            w.v[j].journal.pop(view, None)
        return w.cast(w.bad, kind, view, digest)

    def calm(w, view, quiet=()):
        """A view in which all vote. The quiet validators send votes and no points. Gives the signature at the first honest validator."""
        digest, loud = H("block", view), [j for j in w.v if j not in quiet]
        keep = lambda ms: [m for m in ms if m["step"] == "vote" or m["j"] not in quiet]
        w.send(keep(w.cast(w.v, "notarize", view, digest)), loud)
        w.send(keep(w.show(w.v, "notarize", view, digest, w.votes("notarize", view, digest))), loud)
        w.send(w.cast(w.v, "finalize", view, digest), loud)
        w.send(keep(w.show(w.v, "finalize", view, digest, w.votes("finalize", view, digest))), loud)
        sig = next((s for j in w.good if (s := w.v[j].assemble(view))), None)
        assert sig is None or stock(w.key.pk, message(view, digest), sig)
        return sig

    def from_answers(w, batch):
        """The attack on answers: each honest answer with f corrupt points gives a padded response, and each pair under two challenges a guess."""
        found = []
        for m in w.seen:
            if m["step"] == "answer" and m["j"] in w.good:
                for group, public in enumerate(batch.public):
                    if (seed := w.seed(batch, group)) is not None and group == m["view"] - w.first_of(batch, m):
                        c = opened(w.key.pk, public, seed, m["k"], m["view"], m["digest"])[2]
                        points = {i: (batch.memory[i]["groups"][group]["Y"][m["k"]] + mul(c, batch.memory[i]["s1"])) % Q for i in w.bad}
                        found.append((c, at_zero({**points, m["j"]: m["point"]})))
        distinct = list({z.tobytes(): (c, z) for c, z in found}.values())
        guesses = (divide(z1 - z2, c1 - c2) for (c1, z1), (c2, z2) in combinations(distinct, 2) if (c1 != c2).any())
        return next((g for g in guesses if g is not None and np.abs(g).max() <= ETA), None), len(distinct)

    def first_of(w, batch, m): return w.firsts.get(m["j"], w.firsts[None])  # the records are public, so the first view at each validator is too

    def seed(w, batch, group):
        for m in w.seen:
            if m["step"] == "seed" and m["j"] in w.good and group == m["view"] - w.first_of(batch, m):
                return at_zero({**{i: batch.memory[i]["groups"][group]["S"] for i in w.bad}, m["j"]: m["point"]}, P)

    def evidence(w):
        """Validators with two signed votes that conflict."""
        cast = {(m["j"], m["view"], m["kind"], m["digest"]) for m in w.seen if m["step"] == "vote"}
        return {a[0] for a, b in combinations(cast, 2) if a[:2] == b[:2] and (a[2] == b[2] or {a[2], b[2]} == {"finalize", "nullify"})}


def wins(w, s1):
    """The judge: the guess is the true s1, and it signs an unapproved message for OpenSSL from the public key alone."""
    if s1 is None or (centre(s1) != w.key.s1).any():
        return False
    A, t1, mu = expand_a(w.key.pk[:32]), unpack(w.key.pk[32:], 10).reshape(K, N), message_hash(w.key.pk, b"never final")
    while True:
        y = w.rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)) // 2
        w1 = high(apply(A, y))
        ct, c = challenge(mu, w1)
        if sig := finish(A, t1, w1, ct, c, y + zmul(c, centre(s1))):
            return stock(w.key.pk, b"never final", sig)


def started(seed, f, views=2, members=None):
    w = World(seed, f)
    b = w.batch(1, members and members(w), views)
    w.record(1, b, None, 100)
    w.firsts = {None: 100}
    return w, b


def forged_vote(seed, f, forged):
    w, b = started(seed, f)
    one, two, first, second = H("one"), H("two"), w.good[:f + 1], w.good[f + 1:]
    w.send(w.cast(first, "notarize", 100, one) + w.lie("notarize", 100, one), w.good)
    w.send(w.cast(second, "notarize", 100, two) + w.lie("notarize", 100, two), w.good)
    extra = w.v[first[0]].vote_key.sign(vote_text("notarize", 100, two)) if forged else w.votes("notarize", 100, one)[first[0]]
    w.send(w.show(second[:1], "notarize", 100, two, {**w.votes("notarize", 100, two), first[0]: extra}), w.good)
    w.send(w.show(w.good, "notarize", 100, one, w.votes("notarize", 100, one)), w.good)
    w.calm(101)
    guess, count = w.from_answers(b)
    assert count >= 2 * NONCES and w.evidence() == set(w.bad)
    return wins(w, guess)


def memories(seed, f, read, lasting):
    w, b = started(seed, f)
    points = share(w.rng, w.key.s1, 2 * f, w.n) if lasting else {j: b.memory[j]["s1"] for j in w.v}
    return wins(w, at_zero({j: points[j] for j in w.bad + w.good[:read]}))


def burnt(seed, f, cheat):
    """One view for each leader. Gives the views with no final block, whose nonces the map gives to no other view, and the validators that evidence names."""
    w, b = started(seed, f, 3 * f + 1)
    lost = 0
    for leader in w.v:
        view, digest = 99 + leader, H("block", 99 + leader)
        if cheat and leader in w.bad:
            w.send(w.cast([leader] + w.good[:f], "notarize", view, digest), w.good)
            assert not w.show(w.good, "notarize", view, digest, w.votes("notarize", view, digest))
            w.send(w.cast(w.v, "nullify", view), w.good)
            assert w.v[w.good[0]].passes("nullify", view, None, w.votes("nullify", view, None))
        else:
            w.calm(view)
        lost += not any(view in w.v[j].final for j in w.good)
    served = [x[1] for view in range(1000) if (x := w.v[w.good[0]].serving(view))]
    assert served == list(range(w.n))
    return lost, w.evidence()


def two_ranges(seed, f, drop, says=1):
    w = World(seed, f, drop)
    j = w.good[0]
    early, true = w.batch(2, [i for i in w.v if i != j], 1), w.batch(1, views=1)
    last = w.record(1, early, None, 100, says)
    w.record(1, true, None, 100)
    w.record(1, true, last, 100 + RANGE)
    w.firsts = {None: 100, j: 100 + RANGE} if drop else {None: 100 + RANGE if says == 1 else 100}
    assert all(w.v[i].first[true.name] == w.firsts.get(i, w.firsts[None]) for i in w.good)
    w.calm(100)
    view, digest = 100 + RANGE, H("block", 100 + RANGE)
    for i in w.bad:
        w.v[i].first[true.name] = view
    w.calm(view)
    guess, count = w.from_answers(true)
    assert count >= NONCES
    return wins(w, guess)


def short_set(seed, f, tested):
    w = World(seed, f)
    lasting, r = share(w.rng, w.key.s1, 2 * f, w.n), share(w.rng, w.rng.integers(0, Q, (L, N)), f, w.n)
    own = {j: w.rng.integers(0, Q, (L, N)) for j in w.v}
    masks = {j: share(w.rng, own[j], f, w.n) for j in w.v}
    entry = {j: (lasting[j] - own[j]) % Q for j in w.v}

    def point(member, E):
        if tested and member in w.good and len(E) < w.T or member in w.good and not all(E[i] not in E[:i] for i in range(len(E))):
            return None
        return (r[member] - sum(l * masks[j][member] % Q for l, j in zip(lagrange(E, 0), E))) % Q

    weigh = lambda values, E: sum(l * values[j] % Q for l, j in zip(lagrange(E, 0), E))
    full, rest = w.bad + w.good[:f + 1], w.good[1:]
    shift = (weigh(entry, full) - agreed({i: point(i, full) for i in rest + w.bad}, f)) % Q
    assert (centre(at_zero({i: (r[i] + shift) % Q for i in rest[:f + 1]})) == w.key.s1).all()  # the other members end with [s1]
    points = {i: point(i, w.bad) for i in w.bad + w.good[:1]}
    opened_r = at_zero({i: x for i, x in points.items() if x is not None}) + weigh(own, w.bad)
    return wins(w, (shift + opened_r) % Q)


def shut_out(seed, f, honest_accusers, views=8):
    def members(w):
        accusers = w.bad + w.good[1:1 + honest_accusers]
        return [j for j in w.v if j != w.good[0] or len(accusers) < f + 1]
    w, b = started(seed, f, views, members)
    return sum(w.calm(100 + v, quiet=w.bad) is not None for v in range(views))


w, b = started(0, 8, RANGE)
print(f"honest run at N = 25: {sum(w.calm(100 + v) is not None for v in range(RANGE))} of {RANGE} final blocks got a signature that OpenSSL accepts")
report("control", "the attack on answers after this run", wins(w, w.from_answers(b)[0]))
for f in (1, 2, 8):
    at = f"N = {3 * f + 1}"
    for seed in (1, 2):
        report("event", f"{at}, seed {seed}: one forged vote, two notarizations: s1 found and a block that is not final signed", forged_vote(seed, f, True))
        report("control", f"{at}, seed {seed}: the validator's true vote in its place", forged_vote(seed, f, False))
        report("event", f"{at}, seed {seed}: two ranges for one batch", two_ranges(seed, f, ["a record carries its epoch"]))
        report("control", f"{at}, seed {seed}: records carry their epoch, and the early one names this epoch or its own", two_ranges(seed, f, []) or two_ranges(seed, f, [], 2))
        report("event", f"{at}, seed {seed}: a short set of entries at one member", short_set(seed, f, False))
        report("control", f"{at}, seed {seed}: members test the size of the set", short_set(seed, f, True))
    report("event", f"{at}: f + 1 memories of a batch", memories(3, f, 1, False))
    report("control", f"{at}: f memories", memories(3, f, 0, False))
    report("control", f"{at}: f + 1 shares of the long-term key", memories(3, f, 1, True))
    for cheat in (True, False):
        lost, named = burnt(4, f, cheat)
        print(f"{'event  ' if cheat else 'control'} | {at}: {'corrupt leaders show their block to f validators' if cheat else 'all leaders follow the rules'} | {NONCES * lost} of {NONCES * (3 * f + 1)} nonces burnt, {len(named)} validators named")
        assert (lost, named) == (f * cheat, set())
    for accusers in (1, 0):
        signed = shut_out(5, f, accusers)
        print(f"{'event  ' if accusers else 'control'} | {at}: f cheaters send no points, and accuse one validator beside {accusers} honest accuser | {signed} of 8 final blocks signed")
        assert (signed == 0) == bool(accusers)
