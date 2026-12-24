"""Pingo with bound pools: what a later fall of the good party gives (proofs/resets-lift-glaze.md, section 2.5).

Run: python3 resets-lift-glaze-pingo-play.py   (about two minutes; needs mpmath)
Models: the seven rules of proofs/resets-glaze.md, section 1.1, at 5 of 5 with f = 2. Nobody is corrupt while the runs last.
A copy is a deep copy of a process. A read gives what lies on a disk, and the adversary's code gets only messages and reads.
Part 1: key generation on a ramp row with masked sums, at true sizes, without and with the test of the gates in round 5 (rule 6), and with gates on the secret of a parcel.
Tables stand for ML-KEM and for the identity keys, contributions have no pad, and parcels are not listed (variants/pingo_variants_inputs.py lists them).
Part 2: one block on stock pieces at the true q and P, with one attempt. Scores, windows, steering, veils and the relation are left out, so each call passes.
Part 3: the engine of variants/_shared_coin.py at true sizes, and sealed leaves under the mask of their block, with supplied scores and masked coins.
Link keys are random strings in the memory of the processes.
"""
import copy
import hashlib
import importlib
import os
import sys
from itertools import combinations, product

import numpy as np

from _mldsa65 import K, L, N, Q, apply, challenge, divide, expand_a, forges, message_hash, mul, pack, power2round, report, unpack

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "variants"))
coin = importlib.import_module("_shared_coin")

H = lambda *x, size=64: hashlib.shake_256(repr(x).encode()).digest(size)
stream = lambda *x: np.random.default_rng(int.from_bytes(H(*x, size=32), "little"))
SEEDS = range(3)


def xor(*parts):
    return np.bitwise_xor.reduce([np.frombuffer(p, np.uint8) for p in parts]).tobytes()


class Stop(Exception):
    pass


def test(ok, what):
    if not ok:
        raise Stop(what)


def every(results):
    """The one result that all seeds give. The script stops if two seeds differ."""
    assert len(set(results)) == 1, results
    return results[0]


# Part 1. Key generation.
INV, RHO, KEM, LISTED = pow(1024, -1, Q), np.repeat([7.2, 1.475], [5, 6])[:, None], {}, {}  # LISTED holds the lasting strings behind the keys of the description
ACTIVE, B, V, W, BETA = 3, 0.0658, 3.648, 4.134, (356553, 133444)
HELD = list(combinations(range(5), 3))
DEALER = {u: u[m % 3] for m, u in enumerate(HELD)}
at_roots = lambda a: np.fft.fft(a * np.exp(-1j * np.pi * np.arange(N) / N))[..., :128]
root = lambda sid, seed, *G: H("root", sid, sorted(G), [seed[u] for u in HELD if set(G) <= set(u)])
image = lambda A, x: (apply(A, x[:L] % Q) + x[L:]) % Q
sign = lambda lasting, kid, i: H("signature", H("enrol-identity", lasting), kid, i)
verify = lambda kid, i, sig: sig == sign(LISTED[i], kid, i)
decapsulate = lambda lasting, i, ct: KEM[i, ct] if lasting == LISTED[i] else H("reject", lasting, ct, size=32)
veil = lambda step, name, i, *values, size=64: H("veil", step, name, i, values, size=size)


def encapsulate(run, j):
    coins = H("draw", run, "kem", j, size=32)
    ct, ss = H("ct", j, coins), H("ss", coins, size=32)
    KEM[j, ct] = ss
    return ct, ss


def gate(form, lst, a, b, pair, kem):
    return H("gate", lst, a, b, pair, kem if form == "secret" else 0, size=32)


class Run:
    """A run of one party. A run of the adversary makes no test."""

    def __init__(self, i, lasting, fresh, form, cheats=False):
        self.i, self.lasting, self.form, self.others = i, lasting, form, [j for j in range(5) if j != i]
        self.run, self.test = H("run", lasting, i, fresh), (lambda ok, what: None) if cheats else test

    root = lambda self, *G: root(self.sid, self.seed, *G)
    same = lambda self, a, b, kem: H("same", self.sid, a, b, kem, self.root(a, b), size=32)
    draw = lambda self, label, G, v: np.rint(stream(label, self.salt, G, self.root(*G)).standard_normal((11, N)) * RHO * 1024 * v**0.5).astype(np.int64)
    toward = lambda self: [gate(self.form, self.lst, j, self.i, self.root(self.i, j), self.got[j]) for j in self.others]

    def one(self):
        self.coin, self.seed = H("draw", self.run, 0), {u: H("draw", self.run, 1, u, size=32) for u in HELD if DEALER[u] == self.i}
        self.cm, self.out, parcels = H("coin", self.i, self.coin), {j: encapsulate(self.run, j) for j in self.others}, {}
        for j in self.others:
            seeds = b"".join(s for u, s in self.seed.items() if j in u)
            box = xor(seeds, H("pad", self.i, j, self.cm, self.out[j], size=len(seeds)))
            parcels[j] = self.out[j][0], box, H("tag", self.i, j, self.cm, self.out[j], box)
        return self.cm, parcels

    def two(self, cms, parcels):
        self.test(cms[self.i] == self.cm, "V2")
        self.cms, self.sid, self.got = cms, H("view", cms), {}
        for j, (ct, box, tag) in parcels.items():
            self.got[j] = ct, decapsulate(self.lasting, self.i, ct)
            self.test(tag == H("tag", j, self.i, cms[j], self.got[j], box), "V2")
            seeds = xor(box, H("pad", j, self.i, cms[j], self.got[j], size=len(box)))
            self.seed.update((u, seeds[32 * k:32 * k + 32]) for k, u in enumerate(u for u in HELD if DEALER[u] == j and self.i in u))
        digest = H("parcels", self.sid, self.i, parcels)
        cover = veil(0, self.sid, self.i, digest, [self.same(j, self.i, self.out[j]) for j in self.others])
        return xor(self.coin, cover), {j: self.same(self.i, j, self.got[j]) for j in self.others}

    def three(self, coins, sames):
        self.test(len(coins) == 5 and all(H("coin", j, c) == self.cms[j] for j, c in enumerate(coins)), "V3")
        self.test(all(sames[j] == self.same(j, self.i, self.out[j]) for j in self.others), "V4")
        toss = H("toss", self.sid, coins, size=96)
        self.rho, self.salt = toss[:32], toss[32:]
        self.A = expand_a(self.rho)
        p = sum((self.draw("piece", u, V) for u in self.seed if DEALER[u] == self.i), np.zeros((11, N), np.int64))
        frac, img = p % 1024, image(self.A, p * INV % Q)
        for j in self.others:
            g, s = stream("mask", self.salt, self.root(self.i, j)), 1 if j > self.i else -1
            frac, img = (frac + s * g.integers(0, 1024, (11, N))) % 1024, (img + s * g.integers(0, Q, (K, N))) % Q
        self.op = pack(frac, 10) + pack(img, 23) + H("draw", self.run, 3, self.root(self.i))
        self.com = H("commit", self.sid, self.i, self.op)
        return self.com

    def four(self, coms):
        self.test(coms[self.i] == self.com, "V6")
        self.coms, self.lst = coms, H("list", self.sid, coms)
        gates = {j: gate(self.form, self.lst, self.i, j, self.root(self.i, j), self.out[j]) for j in self.others}
        return xor(self.op, veil(1, self.lst, self.i, self.toward(), size=len(self.op))), gates

    def check(self):
        piece = {u: self.draw("piece", u, V) for u in self.seed}
        est = {G: self.draw("noise", G, W) + sum(p for u, p in piece.items() if set(G) <= set(u)) for G in combinations(range(5), 2) if self.i in G}
        var = np.repeat([115000**2 // ACTIVE, 20250**2 // ACTIVE - 5592406], [5, 6])[:, None]
        for A in (set(A) for A in combinations(range(5), ACTIVE) if self.i in A):
            rest = sum(p / len(A & set(u)) for u, p in piece.items()) - sum(BETA[len(A & set(G)) - 1] / 2**20 * e for G, e in est.items())
            k2 = (abs(at_roots(rest / 1024))**2 / var).sum(-2) * 1.002 / (1 - max(32 * 1183**2 / var[0, 0], 1200**2 / var[-1, 0]))
            self.test(49 * k2.mean() + 44.76 * k2.std() <= B**2, "V5")

    def five(self, ops, gates):
        self.test(self.form == "no test" or gates == xor(*self.toward()), "gates")
        self.test(len(ops) == 5 and all(H("commit", self.sid, j, op) == self.coms[j] for j, op in enumerate(ops)), "V7")
        self.check()
        self.kid = record(self.sid, self.lst, self.rho, self.salt, ops)[0]
        self.disk = dict(lasting=self.lasting, sid=self.sid, seed=dict(self.seed))
        return sign(self.lasting, self.kid, self.i)


def record(sid, lst, rho, salt, ops):
    phi = sum(unpack(op[:3520], 10) for op in ops).reshape(11, N) % 1024
    t = (sum(unpack(op[3520:7936], 23) for op in ops).reshape(K, N) - image(expand_a(rho), phi * INV % Q)) % Q
    return H("id", sid, lst, salt, rho, phi.tobytes(), t.tobytes()), rho + pack(power2round(t)[0], 10)


def plant(seed, form, good, read, lasting_copies, known=False, early=0, filled=()):
    """Branch one runs to its end. On branch two the place of party 4 holds a com of the adversary. Gives whether a planted key is certified and signs, and the parties whose
    signature on it the adversary holds. With early = 1 or 2 the copies were stored after this round, and runs of the adversary take the places 'filled'."""
    fresh = [H("bytes", seed, i) for i in range(5)]
    LISTED.update((i, H("lasting", seed, i)) for i in range(5))
    runs = [Run(i, LISTED[i], fresh[i], form) for i in range(5)]
    toward = lambda sent, i: {j: m[1][i] for j, m in enumerate(sent) if j != i}
    first = [r.one() for r in runs]
    lasting = {g: LISTED[g] if g in read else H("guess", g) for g in filled}  # what the reads give
    for g in filled:  # nobody has seen this place, and the run that fills it starts after the read (1) or before it (2)
        runs[g] = Run(g, lasting[g] if early == 1 else H("no read yet", g), H("own bytes", g), form, cheats=True)
        first[g] = runs[g].one()
    cms = [m[0] for m in first]
    second, sid = {r.i: r.two(cms, toward(first, r.i)) for r in runs if r.i not in filled}, H("view", cms)
    for g in filled:
        runs[g].lasting = lasting[g]
        second[g] = runs[g].two(cms, toward(first, g))
    second = [second[i] for i in range(5)]
    coins = [xor(m[0], veil(0, sid, i, H("parcels", sid, i, toward(first, i)), list(toward(second, i).values()))) for i, m in enumerate(second)]
    try:
        coms = [r.three(coins, toward(second, r.i)) for r in runs]
    except Stop as stop:
        return False, "the copies stop at " + str(stop)
    copies = [copy.deepcopy(r) for r in runs if r.i not in good]
    fourth, lst = [r.four(coms) for r in runs], H("list", sid, coms)
    ops = [xor(m[0], veil(1, lst, i, list(toward(fourth, i).values()), size=len(m[0]))) for i, m in enumerate(fourth)]
    sigs = [r.five(ops, xor(*toward(fourth, r.i).values())) for r in runs]
    assert all(verify(runs[0].kid, i, s) for i, s in enumerate(sigs))
    # The adversary, from messages alone.
    toss, rng = H("toss", sid, coins, size=96), np.random.default_rng(seed)
    s = rng.integers(-4, 5, (11, N))
    frac, img = (sum(unpack(op[a:b], w) for op in ops[:4]) for a, b, w in ((0, 3520, 10), (3520, 7936, 23)))
    ops = ops[:4] + [pack(-frac % 1024, 10) + pack((image(expand_a(toss[:32]), s).ravel() - img) % Q, 23) + bytes(64)]
    coms = coms[:4] + [H("commit", sid, 4, ops[4])]
    lst = H("list", sid, coms)
    kid, pk = record(sid, lst, toss[:32], toss[32:], ops)
    gates = {(r.i, j): g for r in copies for j, g in r.four(coms)[1].items()}
    disks = {g: runs[g].disk for g in read}
    for g, i in product(good, range(5)):  # gates of good parties: a guess, or from a disk if the copies run after the read
        if g != i:
            gates[g, i] = bytes(32)
            if lasting_copies and g in disks:
                kem = encapsulate(runs[g].run if g in filled else H("run", disks[g]["lasting"], g, fresh[g] if known else bytes(64)), i)
                gates[g, i] = gate(form, lst, g, i, root(disks[g]["sid"], disks[g]["seed"], g, i), kem)
    got = {g: sign(d["lasting"], kid, g) for g, d in disks.items()}
    for r in copies:
        try:
            got[r.i] = r.five(ops, xor(*[gates[j, r.i] for j in r.others]))
        except Stop as stop:
            assert str(stop) == "gates"
    signers = tuple(i for i in sorted(got) if verify(kid, i, got[i]))
    return len(signers) == 5 and bool(forges(pk, s[:L], rng)), signers


print("1. Key generation: party 4 is good, and the others are copied after round 3 unless named. A certified key that the adversary knows, on three seeds")
words = ("planted, and it signs", "not planted")
for kind, text, args in (("event", "no test in round 5: records alone, then a read of party 4", ("no test", [4], [4], False)),
                         ("control", "no test: party 4 is never read", ("no test", [4], [], False)),
                         ("control", "no test: party 3 is good too, and is never read", ("no test", [3, 4], [4], False)),
                         ("event", "no test: parties 3 and 4 are good, and both are read", ("no test", [3, 4], [3, 4], False)),
                         ("control", "with the test: records alone", ("test", [4], [4], False)),
                         ("event", "with the test: stored copies resume after the read", ("test", [4], [4], True)),
                         ("control", "with the test: stored copies resume, and party 4 is never read", ("test", [4], [], True)),
                         ("event", "with the test: parties 3 and 4 are good, both are read, and three stored copies resume", ("test", [3, 4], [3, 4], True)),
                         ("control", "with the test: parties 2, 3 and 4 are good, 3 and 4 are read, and two stored copies resume", ("test", [2, 3, 4], [3, 4], True)),
                         ("mend", "gates also hash the secret of the parcel: stored copies resume after the read", ("secret", [4], [4], True)),
                         ("event", "the same gates: the 64 bytes of party 4 are known", ("secret", [4], [4], True, True)),
                         ("event", "the same gates: copies stored before round 2 resume after the read", ("secret", [4], [4], True, False, 1, [4])),
                         ("control", "the same, and party 4 is never read", ("secret", [4], [], True, False, 1, [4])),
                         ("event", "the same gates: copies stored after round 2, on a name at which the coordinator filled place 4, resume after the read", ("secret", [4], [4], True, False, 2, [4])),
                         ("control", "the same, and party 4 is never read", ("secret", [4], [], True, False, 2, [4])),
                         ("event", "the same, with parties 3 and 4 good, both places filled and both parties read", ("secret", [3, 4], [3, 4], True, False, 2, [3, 4])),
                         ("control", "the same, but party 3 took the name itself", ("secret", [3, 4], [3, 4], True, False, 2, [4]))):
    (form, good, read), (planted, signers) = args[:3], every([plant(seed, *args) for seed in SEEDS])
    report(kind, f"{text}; {signers if isinstance(signers, str) else 'signed by %s' % list(signers)}", planted, words)
    # In a control or a mend: with no test only the signature of an unread good party is missing, and under the test no copy signs, or no veil of a coin opens.
    assert kind == "event" or signers == "the copies stop at V3" or set(signers) == (set(range(5)) - set(good) if form == "no test" else set()) | set(read), text


# Part 2. One block. Places 1 to 5, the active signers and keepers are 3, 4 and 5, and 1 and 2 are idle.
P, S, ACT = 2**255 - 19, range(1, 6), (3, 4, 5)
SETS = list(combinations(S, 2))
number = lambda *x: int.from_bytes(H(*x, size=40), "little") % P
vector = lambda *x: stream(*x).integers(0, Q, (L, N))
phi = lambda U, j: int(np.prod([(u - j) * pow(u, -1, P) for u in U], dtype=object)) % P
weight = lambda j: int(np.prod([l * pow(l - j, -1, P) for l in S if l != j], dtype=object)) % P
signed = lambda j, l: 1 if l > j else -1


class Group:
    def __init__(self, seed):
        rng = np.random.default_rng(seed)
        self.rho, piece = rng.bytes(32), {U: rng.integers(-4, 5, (11, N)) for U in SETS}
        self.A, self.s = expand_a(self.rho), sum(piece.values())
        self.pk = self.rho + pack(power2round(image(self.A, self.s))[0], 10)
        self.disk = {j: dict(j=j, own=H(seed, "own", j), sets={U: H(seed, "set", U) for U in SETS if j not in U},
                             pairs={l: H(seed, "pair", sorted((j, l))) for l in S if l != j},
                             share=sum(x[:L] * pow(len(set(ACT) - set(U)), -1, Q) % Q for U, x in piece.items() if j not in U) % Q) for j in S}
        self.links = {j: {l: H(seed, "link", sorted((j, l))) for l in S if l != j} for j in S}


class Signer:
    """A process with its pool in memory. 'keys' serve gates, passes, pads and masks: the pair keys of the disk, or link keys. A process of the adversary makes no test."""

    def __init__(self, disk, A, pk, pid, keys=None, cheats=False):
        self.disk, self.j, self.A, self.pk, self.pid, self.keys, self.done = disk, disk["j"], A, pk, pid, keys or disk["pairs"], set()
        self.test = (lambda ok, what: None) if cheats else test

    def step(self, name, b):
        self.test((name, b) not in self.done, "a step runs once")
        self.done.add((name, b))

    tag = lambda self, label, a, b, *x: H(label, self.keys[a + b - self.j], x, a, b, size=32)
    toward = lambda self, label, *x: [self.tag(label, l, self.j, *x) for l in S if l != self.j]
    point = lambda self, label, i, vw, without=0: sum(phi(U, self.j) * number(label, k, U, vw, i) for U, k in self.disk["sets"].items() if without not in U) % P

    def commit(self, b, fresh):
        self.step("commit", b)
        draws = stream("draw", self.disk["own"], self.pid, b, self.j, 5, fresh)
        self.y = np.rint(draws.standard_normal((11, N)) * np.repeat([115000, 20250], [5, 6])[:, None] / 3**0.5).astype(np.int64)
        self.sd, self.salt = draws.bytes(48), H("draw", self.disk["own"], self.pid, b, self.j, 4, size=32)
        self.cm = H("commit", self.pid, b, self.j, self.sd)
        return self.cm, (image(self.A, self.y) // 8184 + stream("pad", self.pid, b, self.j, self.sd).integers(0, 1024, (K, N))) % 1024

    def reveal(self, b, message, cms, padded):
        self.step("reveal", b)
        self.b, self.cms, self.padded, self.mu = b, cms, padded, message_hash(self.pk, message)
        self.test(self.j not in ACT or cms[self.j] == self.cm, "own cm")
        self.ct = content(self.pid, b, self.mu, cms, padded)
        gates = {i: self.tag("gate", self.j, i, self.ct) for i in ACT if i != self.j}
        if self.j not in ACT:
            return None, gates
        return xor(self.sd, *[H("cover", self.ct, l, self.j, self.tag("gate", l, self.j, self.ct), size=48) for l in S if l != self.j]), gates

    def score(self, sds, gates):
        self.step("score", self.b)
        self.test(gates == xor(*self.toward("gate", self.ct)), "step 7")
        self.c = pick(self.pid, self.b, self.mu, self.cms, self.padded, sds)

    def prove(self):
        self.step("prove", self.b)
        passes = {i: self.tag("pass", self.j, i, self.ct) for i in ACT if i != self.j}
        return xor(self.salt, H("seal", self.ct, self.j, self.toward("pass", self.ct), size=32)) if self.j in ACT else None, passes

    def answer(self, salts):
        self.step("answer", self.b)
        self.test(self.j not in ACT or salts[self.j] == self.salt, "step 9")
        j, vw = self.j, H("view", self.ct, salts)
        pad = lambda i: sum(signed(j, l) * number("pad", self.keys[l], vw, i) for l in S if l != j)
        field = {i: (weight(j) * self.point("key", i, vw, i) + pad(i)) % P for i in ACT}  # the check value is zero
        if j not in ACT:
            return field, None
        key = sum(number("key", k, U, vw, j) for U, k in self.disk["sets"].items()) % P
        mask = sum(signed(j, l) * vector("mask", self.keys[l], vw) for l in ACT if l != j)
        return field, (self.y[:L] + mul(self.c, self.disk["share"]) + mask + vector("lock", vw, j, key)) % Q


content = lambda pid, b, mu, cms, padded: H("content", pid, b, mu, cms, padded.tobytes())


def pick(pid, b, mu, cms, padded, sds):
    test(all(H("commit", pid, b, i, sds[i]) == cms[i] for i in ACT), "an sd does not open")
    cells = (padded - sum(stream("pad", pid, b, i, sds[i]).integers(0, 1024, (K, N)) for i in ACT)) % 1024
    return challenge(mu, cells // 64)[1]


def block(party, b, message, cms, padded, shown={}):
    """The coordinator, from Reveal to the release. Gives the challenge and the summed response, or the step at which a signer stops. 'shown' holds seeds sd that it knows already."""
    g, toward = party[3], lambda sent, i: [sent[j][1][i] for j in S if j != i]
    ct = content(g.pid, b, message_hash(g.pk, message), cms, padded)
    try:
        sent = {j: p.reveal(b, message, cms, padded) for j, p in party.items()}
        sds = {i: xor(sent[i][0], *[H("cover", ct, j, i, sent[j][1][i], size=48) for j in S if j != i]) for i in ACT}
        sds |= shown
        for i in sorted(ACT, key=lambda i: party[i].test is not test):  # the processes of the adversary go last
            party[i].score(sds, xor(*toward(sent, i)))
        sent = {j: p.prove() for j, p in party.items()}
        salts = {i: xor(sent[i][0], H("seal", ct, i, toward(sent, i), size=32)) for i in ACT}
        sent = {j: p.answer(salts) for j, p in party.items()}
    except Stop as stop:
        return str(stop), None, None
    vw = H("view", ct, salts)
    z = sum(sent[i][1] - vector("lock", vw, i, sum(sent[j][0][i] for j in S) % P) for i in ACT) % Q
    return pick(g.pid, b, message_hash(g.pk, message), cms, padded, sds), z, sds


def reuse(seed, good, read, links=False, fresh=False):
    """The block runs to a release. Then the copies resume on another padded sum. If a good signer is active, its nonce is gone, so they resume twice beside a commitment of the adversary."""
    g, message = Group(seed), b"approved"
    party = {j: Signer(g.disk[j], g.A, g.pk, "pool", g.links[j] if links else None) for j in S}
    sent = {i: party[i].commit(0, H("bytes", seed, i, size=32)) for i in ACT}
    stored = {j: copy.deepcopy(party[j]) for j in S if j not in good}
    listed = lambda sent: ({i: m[0] for i, m in sent.items()}, sum(m[1] for m in sent.values()) % 1024)
    c, z, sds = block(party, 0, message, *listed(sent))
    assert np.abs((z + Q // 2) % Q - Q // 2).max() < 2**20

    def resume(shift):
        """After the read. The adversary plays the good signers on their disks, or on a disk of its own making."""
        now = copy.deepcopy(stored) | {j: Signer(g.disk[j] if j in read else Group(seed + 99).disk[j], g.A, g.pk, "pool", cheats=True) for j in good}
        if fresh:  # the copies commit anew, in another block
            return block(now, 5, message, *listed({i: now[i].commit(5, H("new bytes", seed, i, size=32)) for i in ACT}))
        own = {j: now[j].commit(0, bytes(32)) for j in good if j in ACT}
        cms, padded = listed(sent | own)
        padded[0, 0] = (padded[0, 0] + shift) % 1024
        return block(now, 0, message, cms, padded, sds | {j: now[j].sd for j in own})

    if set(good) & set(ACT):
        c, z, _ = resume(128)
    c2, z2, _ = resume(64)
    if z2 is None:
        return False, "the copies stop at " + c2
    s1 = divide(z - z2, c - c2)
    found = int((s1 == g.s[:L]).sum())
    return found == L * N and forges(g.pk, s1, np.random.default_rng(seed)), f"{found} coefficients of 1280"


print("2. Signing, with copies that last: 3, 4 and 5 are active, 1 and 2 are good unless named, and the others are copied after Commit. One approved message, three seeds")
for kind, text, args in (("event", "1 and 2 are read after a release, and the copies resume on another padded sum", ((1, 2), (1, 2))),
                         ("control", "neither is read", ((1, 2), ())), ("control", "only signer 1 is read", ((1, 2), (1,))),
                         ("control", "both are read, and the copies draw a new nonce", ((1, 2), (1, 2), False, True)),
                         ("mend", "link keys that 1 and 2 erased", ((1, 2), (1, 2), True)),
                         ("event", "1 and 3 are good and are read, and the copies resume on two padded sums", ((1, 3), (1, 3))),
                         ("control", "the same, and only signer 1 is read", ((1, 3), (1,))),
                         ("control", "1, 2 and 3 are good, and 1 and 3 are read", ((1, 2, 3), (1, 3))),
                         ("mend", "link keys that 1 and 3 erased", ((1, 3), (1, 3), True))):
    out = [reuse(seed, *args) for seed in SEEDS]
    report(kind, f"{text}: {'; '.join(x[1] for x in out)}", every([x[0] for x in out]), ("s1 found, and it signs", "no key"))


# Part 3. Records alone. Signers 3, 4 and 5 are active, 1 and 2 are good unless named, the others are copied, and no copy lasts until the read.
CHAIN, FAR, PID = 12, 21, ("pool", False)
SHAPE = ((ACT,), CHAIN, FAR)
as_int = lambda a: int.from_bytes(np.ascontiguousarray(a).tobytes(), "little")


def stores(key, read, links):
    """The seeds and keys that the reads give. Other values are guesses."""
    got = copy.copy(key)
    got.sets = {U: k if set(read) - set(U) else H("guess", U, size=32) for U, k in key.sets.items()}
    got.pairs = {p: k if set(read) & set(p) and not links else H("guess", p, size=32) for p, k in key.pairs.items()}
    return got


def messages(key, j, count, replies, log=None):
    """What one process sends on the given replies."""
    party = coin.signer(key, j, PID, count, *SHAPE, log=log)
    return [next(party)] + [party.send(e) for e in replies]


def true_run(key, count, rounds):
    logs = {j: {} for j in key.S}
    party = {j: coin.signer(key, j, PID, count, *SHAPE, log=logs[j]) for j in key.S}
    replies = [coin.xor([next(p) for p in party.values()])]
    while len(replies) < rounds:
        replies.append(coin.xor([p.send(replies[-1]) for p in party.values()]))
    return replies, logs[1]


def branch(key, got, count, replies, log=None, good=(1, 2)):
    """The copies answer before the read, and the terms of the good signers are computed after it. Gives the sum of each round."""
    recorded = [messages(key, j, count, replies) for j in S if j not in good]
    return [coin.xor(list(x)) for x in zip(*recorded, messages(got, good[0], count, replies, log), messages(got, good[1], count, replies))]


def secrets(key, count):
    """Coins, masks and drawn bits, by their definition."""
    w, coins = coin.inputs(key, 0, PID, count, *SHAPE[:2]), []
    for k in range(count):
        digits = []
        for t, (thr, to, *_) in enumerate(coin.TABLES):
            cell = sum(int(w["m", t, 1 << b][k]) << b for b in range(4))
            zero = next((n for n, (B_, s) in enumerate((B_, s) for B_ in range(5) for s in range(coin.BLOCKS[B_])) if not w["r", t, B_, s][k]), None)
            digits.append(cell if zero is not None and thr[cell] >> 42 - zero & 1 else to[cell])
        coins.append(256 * next((s for s in range(CHAIN) if not w["c", s][k]), FAR) + 16 * digits[1] + digits[0])
    return np.array(coins), [sum(w["b", i, l].astype(int) << l for l in range(13)) for i in range(3)], w


def high_bits(dq):
    return [sum(dq[k + s] for k in range(CHAIN) for s in (0, 1) if k >> b & 1) + dq[CHAIN] * (FAR >> b & 1) & 1 for b in range(5)]


# Shifts of the links of the chain that move bits 8 to 11 of E, with the link that tells the last case apart.
DQ = max(((0, 0) + x for x in product((0, 1), repeat=CHAIN - 1) if high_bits((0, 0) + x)[:4] == [1] * 4 and x[FAR % 16 - 2]), key=sum)


def read_coins(seed, read, links, good=(1, 2), count=1024):
    """One resumption. Each shown link of a chain and each low bit of E gets a reply that is off by one, in all attempts."""
    key = coin.Key(5, 2, H("engine", seed))
    true, log = true_run(key, count, coin.ROUNDS)
    flip = lambda p: p[0] == "p" or p[0] == "E" or p[0] == "q" and DQ[p[1]]
    false = [e ^ np.array([flip(p) for p in log[r]], np.uint8)[:, None] for r, e in enumerate(true, 1)]
    sums = branch(key, stores(key, read, links), count, false[:-1], good=good)
    gap = {p: x for r in range(1, coin.ROUNDS + 1) for p, x in zip(log[r], sums[r - 1] ^ true[r - 1])}
    d = [true[12 + l][log[13 + l].index(("s", l))] for l in range(13)]
    moved = [1] * 8 + high_bits(DQ)
    w = sum((gap["s", l + 1] ^ moved[l + 1] ^ 1 ^ d[l]).astype(int) << l for l in range(12))
    low = (sum(x.astype(int) << l for l, x in enumerate(d)) - w) % 2**12
    ones = np.all([gap["q", s + 1] for s in range(2, CHAIN) if DQ[s]], axis=0)
    found = low + 2**12 * ((low >> 8 == FAR % 16) & ones)
    coins, masks, bits = secrets(key, count)
    fair = [(gap["p", t, B_, s + 1] == bits["r", t, B_, s]).all() for t in range(2) for B_ in range(5) for s in range(2, coin.BLOCKS[B_])]
    fair += [(gap["q", s + 1] == bits["c", s]).all() for s in range(2, CHAIN) if DQ[s]]
    return int((found == coins).sum()), int((w == sum(masks) % 2**12).sum()), int(sum(fair)), len(fair)


def solve(columns, goal):
    """The bits x with the sum of x_n columns[n] equal to goal over GF(2), if the columns are independent."""
    pivots = {}
    for n, c in enumerate(columns):
        tag = 1 << n
        while c and c.bit_length() in pivots:
            c, tag = c ^ pivots[c.bit_length()][0], tag ^ pivots[c.bit_length()][1]
        if not c:
            return None
        pivots[c.bit_length()] = c, tag
    tag = 0
    while goal and goal.bit_length() in pivots:
        goal, tag = goal ^ pivots[goal.bit_length()][0], tag ^ pivots[goal.bit_length()][1]
    return None if goal else np.array([tag >> n & 1 for n in range(len(columns))], np.uint8)


def read_masks(seed, read, links, count=4):
    """Further resumptions, each with other bits d_12 and so with other weights. Open gives all left factors, and the last level all right factors."""
    key = coin.Key(5, 2, H("engine", seed))
    got, (true, log) = stores(key, read, links), true_run(key, count, coin.ROUNDS + 1)
    names = [p for r in range(1, coin.ROUNDS + 1) for p in log[r]]
    n = len(log["row"]) * count
    plan, unit = coin.sizes(n + 1), np.array([[(1 << b) * (a == t) for t in range(32)] for a in range(32) for b in range(8)], np.uint8)
    seen, left = [], None
    for pattern in range(2**count):
        replies = [e.copy() for e in true[:coin.ROUNDS]] + [np.zeros((2 * size - 2, 32), np.uint8) for size in plan]
        replies[coin.ROUNDS - 1][0] ^= np.array([pattern >> k & 1 for k in range(count)], np.uint8)
        view = {}
        sums = branch(key, got, count, replies, view)
        factor = coin.ONE[None]
        for size, zeta in view["coins"]:
            factor = coin.times(factor[:, None], coin.basis(size, zeta)[None]).reshape(-1, 32)
        omega = view["weight"][view["row"]].reshape(n, 32)
        seen.append((view["coins"], omega, sums, np.concatenate([coin.times(factor[:n], omega), coin.times(factor[n], unit)])))
        if 256 * len(seen) >= n + 256:
            left = solve([as_int(c) for c in np.concatenate([x[3] for x in seen], axis=1)], as_int(np.concatenate([x[2][-1] for x in seen])))
            if left is not None or len(seen) > 2 + (n + 256) // 256:
                break
    if left is None:
        return 0, len(seen), n // count
    last, size, columns, goal = np.packbits(left[n:], bitorder="little"), plan[-1], [], []
    for coins, omega, sums, _ in seen:  # the last level is linear in the right factors, under masks that all branches share
        fold = coin.ONE[None]
        for blocks, zeta in coins[:-1]:
            fold = coin.times(fold[:, None], coin.basis(blocks, zeta)[None]).reshape(-1, 32)
        X = np.concatenate([omega * left[:n, None], last[None], np.zeros((int(np.prod(plan)) - n - 1, 32), np.uint8)]).reshape(-1, size, 32)
        X, column = coin.xor(coin.times(fold[:, None], X)), []
        for m in range(1, 2 * size - 1):
            wt = np.array([coin.weight_at(m, i, range(size)) if m >= size else int(i == m) for i in range(size)], np.uint8)
            base = coin.times(fold, coin.xor(coin.MUL[wt[:, None], X]))
            column.append(coin.MUL[wt[None, :, None], base[:, None]].reshape(-1, 32)[:n])
        columns.append(np.concatenate(column, axis=1))
        goal.append(sums[-2].ravel())
    right = solve([as_int(np.concatenate([a ^ b for b in rest])) for a, *rest in zip(*columns)], as_int(np.concatenate([goal[0] ^ x for x in goal[1:]])))
    if right is None:
        return 0, len(seen), n // count
    at = lambda place: view["row"].index(names.index(place))
    pair = lambda place: (left[:n].reshape(-1, count)[at(place)], right.reshape(-1, count)[at(place)])
    found = np.zeros((3, count), int)
    for l in range(12):  # a carry has the factors u + y and x + y, and w_l is the left factor of d_(l+1)
        (a, b), *more = [pair(p) for p in names if p[:2] == ("carry", l + 1)]
        third = pair(("s", l + 1))[0] ^ (more[0][1] if more else 0) ^ a ^ b
        found += np.array([a ^ third, b ^ third, third], int) << l
    masks = secrets(key, count)[1]
    return sum(int((f == m % 2**12).sum()) for f, m in zip(found, masks)), len(seen), n // count


print("3a. The engine, records alone: 1,024 attempts, one resumption of each copy, three seeds")
CASES = (("event", "1 and 2 are read later", ((1, 2), False)), ("control", "only signer 1 is read", ((1,), False)), ("mend", "pads under link keys that 1 and 2 erased", ((1, 2), True)))
ACTIVE_GOOD = (("event", "1 and 3 are good and are read later", ((1, 3), False, (1, 3))), ("event", "3 and 4 are good and are read later", ((3, 4), False, (3, 4))),
               ("control", "the same, and only signer 3 is read", ((3,), False, (3, 4))))
for kind, text, args in CASES + ACTIVE_GOOD:
    out = [read_coins(seed, *args) for seed in SEEDS]
    report(kind, f"{text}: coins E {[x[0] for x in out]}, sums of masks {[x[1] for x in out]}, rows of fair bits {[x[2] for x in out]} of {out[0][3]}", every([x[0] == 1024 for x in out]))
print("    the masks of single signers modulo 2^12, in a pool of four attempts, from the rounds of the check")
for kind, text, args in CASES:
    out = read_masks(0, *args)
    report(kind, f"{text}: {out[0]} of 12 masks after {out[1]} resumptions, at {out[2]} products a coin", out[0] == 12)


# Part 3b. Sealed proofs. A block has 16 attempts, and each copy proves all of them, on lists of scores that the coordinator makes up.
def piece(seed, m, *name):
    x = lambda t: int.from_bytes(H(seed, name, t, size=16), "little")
    return 2**(m + 43) * ((x(0) % 2**32).bit_count() - 17) + x(1) % 2**(m + 43) + x(2) % 2**(m + 43) + 1


def proofs(seed, read, links, good=(1, 2), size=16):
    g, rng, ct, hit = Group(seed), np.random.default_rng(seed), H("content", seed), [i for i in ACT if i not in good]
    keys = g.links if links else {j: g.disk[j]["pairs"] for j in S}
    party = {j: Signer(g.disk[j], g.A, g.pk, "pool", keys[j]) for j in S}
    hat = rng.standard_normal((6, size, 257))
    a = np.floor(8192 * hat / np.linalg.norm(hat, axis=-1, keepdims=True) + rng.random(hat.shape)).astype(np.int64)
    score, d, window = rng.integers(0, 2**13, (6, size)), rng.integers(0, 2**13, size), range(396, 2612)
    encode = lambda v: b"".join(int(x).to_bytes(16, "little", signed=True) for x in v)
    decode = lambda s: [int.from_bytes(s[16 * t:16 * t + 16], "little", signed=True) for t in range(257)]
    early = lambda i, sets: [sum(piece(k, 9, "early", i, U, t) for U, k in sets.items() if i not in U) for t in range(257)]
    mask = {i: early(i, g.disk[i]["sets"]) for i in ACT}

    def prove(i, k, listed):  # step 8 of a process of signer i
        test(listed[i] == score[i, k] and (d[k] + sum(listed.values())) % 2**13 in window, "step 8")
        leaf = encode(int(x) + r for x, r in zip(a[i, k], mask[i]))
        return xor(leaf, H("seal", ct, k, i, party[i].toward("pass", ct, k), size=len(leaf)))

    sealed = {}
    for i, k in product(hit, range(size)):
        other = 3 if i != 3 else 4
        listed = {j: score[j, k] for j in ACT}
        listed[other] = (listed[other] + 1000 - d[k] - sum(listed.values())) % 2**13
        sealed[i, k] = prove(i, k, listed)
    passes = {(j, l, k): party[j].tag("pass", j, l, ct, k) for j in S for l in hit if l != j for k in range(1 if j in good else size)}  # the good signers pass one call
    # The read.
    for j in good:
        own = Signer(g.disk[j] if j in read else Group(seed + 99).disk[j], g.A, g.pk, "pool")
        for l, k in product(hit, range(1, size)):
            passes[j, l, k] = own.tag("pass", j, l, ct, k)
    opened = {(i, k): decode(xor(x, H("seal", ct, k, i, [passes[j, i, k] for j in S if j != i], size=len(x)))) for (i, k), x in sealed.items()}
    assert all(opened[i, 0] == [int(x) + r for x, r in zip(a[i, 0], mask[i])] for i in hit)
    found = sum([x - y for x, y in zip(opened[i, 0], opened[i, k])] == list(a[i, 0] - a[i, k]) for i in hit for k in range(1, size))
    guess = [np.array([sum(opened[i, 0][t] - opened[i, k][t] for k in range(1, size)) for t in range(257)], float) for i in hit]
    cosine = min(x @ a[i, 0] / np.linalg.norm(x) / np.linalg.norm(a[i, 0]) for i, x in zip(hit, guess))
    known = {U: k for j in read for U, k in g.disk[j]["sets"].items()}
    bare = sum([x - r for x, r in zip(opened[i, 0], early(i, known))] == list(a[i, 0]) for i in hit)
    return found, cosine, bare, len(hit) * (size - 1)


print("3b. Sealed proofs, records alone: 15 resumptions of each of three copies in a block of 16 attempts, three seeds")
for kind, text, args in CASES + ACTIVE_GOOD:
    out = [proofs(seed, *args) for seed in SEEDS]
    report(kind, f"{text.replace('pads', 'passes')}: differences of directions {[x[0] for x in out]} of {out[0][3]}, least cosine of their sum with the called direction {min(x[1] for x in out):.2f}", every([x[0] == x[3] for x in out]))
report("control", "1 and 2 are read: a direction from its opened leaf alone, whose mask keeps one hidden piece", any(proofs(seed, (1, 2), False, size=2)[2] for seed in SEEDS))
