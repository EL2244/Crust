"""Tested batches at 25 parties with 8 corrupt: false lots against the test lines of proofs/robust-lots.md. Run: python3 robust_lots_toy.py   (about two minutes)

Real: one batch of the row for 25 dealers at the size of ML-DSA-65, packed shares, both tests of a line (a test row here), a dealt coin, the answer of form B and a stock verifier.
Ideal: there are no parties with steps, so no channels, echoes, spares, degree tests or blame. Draws are rounded normals, and a play puts false lots where it wants them.
A nonce is spoiled if the shares of the honest parties give no signature on it.
"""
import itertools

import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

import _fips204 as F
from _robust_lots import matrix
from _robust_lots_fit import _fits
from _freshet import X, bw, lag, mm

Q, N, f, T, E, BW, S1, S2 = F.Q, 25, 8, 17, 12, 13, 5800, 1480
P, SL, rng = list(range(1, N + 1)), [Q - 1 - i for i in range(5)], np.random.default_rng(7)
BAD = list(range(2, 18, 2))
GOOD = [i for i in P if i not in BAD]
MIX = matrix(25, 5, 5, "AbdEeBce0CeCBdbeAaCDacaDbdEbA0cecdCEBaEBC0cbBdDaaa")
DEAL, COIN, FOURS = lag(SL + P[:f], P), lag([0] + P[:f], P), np.array(list(itertools.combinations(range(N), 4)))
ring = lambda a, b: F.centre(F.intt(F.ntt(a) * F.ntt(b % Q) % Q))
enc = lambda w: ((w % Q << (BW + 1)) + Q) // (2 * Q) % (1 << BW)
dec = lambda x: (2 * Q * x + (1 << BW)) >> (BW + 1)
share = lambda x: mm(DEAL, np.concatenate([x % Q, rng.integers(0, Q, (f, 256))]))
slots = lambda who, v: F.centre(mm(lag(who[: E + 1], SL), np.array([v[i] for i in who[: E + 1]])))
vanish = lambda at, more: lag(at + SL[:more], P)[:, len(at)]


def rot(v, e):
    r = np.roll(v, e % 256, -1).copy()
    r[..., : e % 256] *= -1
    return -r if e >= 256 else r


def candidates(sent):
    """All polynomials of degree 12 that fit 17 of the 25 points, as lists of the parties that they fit."""
    mix = rng.integers(0, Q, 256)
    y = np.array([(sent[i] * mix % Q).sum() % Q for i in P])
    first = _fits(y, FOURS[:1])
    found = first if len(first) and bin(first[0]).count("1") >= N - 4 else _fits(y, FOURS)
    return [[i for i in P if m >> (i - 1) & 1] for m in found]


class Batch:
    """One key and one batch. false maps a lot (dealer, number) to a function that changes its vector, shares or body."""

    def __init__(s, false={}, mix=MIX):
        s.rho, s.mix = rng.bytes(32), mix
        s.A = F.expand_a(s.rho)
        s.a1, g = F.intt(s.A[:, 0]), lambda d, n: np.rint(rng.normal(0, d, (n, 256))).astype(np.int64)
        key = [(g(90.5, 5), g(40.5, 6)) for _ in range(f + 1)]
        s.s1 = sum(k[0] for k in key)
        s.t1 = F.power2round((s.times(s.s1) + sum(k[1] for k in key)) % Q)[0]
        s.pk, s.key = F.pk_encode(s.rho, s.t1), sum(share(k[0]) for k in key) % Q
        s.x, s.body, s.points = np.zeros((N, 5, 5, 256), np.int64), np.zeros((N, 5, 6, 256), np.int64), np.zeros((N, 5, N, 256), np.int64)
        s.true = s.points.copy()
        for a, l in itertools.product(range(N), range(5)):
            x, x2, e, how = g(S1, 5), g(S2, 6), rng.integers(512), false.get((a + 1, l), {})
            x, x2 = how.get("lot", lambda u, v: (u, v))(x, x2)
            pts = share(x)
            s.x[a, l], s.true[a, l] = rot(x, e), rot(pts, e) % Q
            s.points[a, l] = rot(pts + how.get("points", 0), e) % Q
            s.body[a, l] = rot(enc(s.times(x) + x2 + how.get("body", 0)) + how.get("bits", 0), e)

    times = lambda s, v: F.intt(F.mat(s.A, F.ntt(v % Q)))
    image = lambda s, j: dec(np.tensordot(s.mix[:, j], s.body, 2) % (1 << BW))
    held = lambda s, j, which=None: dict(zip(P, np.tensordot(s.mix[:, j], s.points if which is None else which, 2) % Q))
    rows = lambda s, a, l: [j for j in range(50) if s.mix[a - 1, j, l]]
    test_row = lambda s, a, l: next(j for j in range(50, 55) if s.mix[a - 1, j, l])

    def short(s, j, who, sent):
        """Whether the slots v are short, and whether w - A v is."""
        v = slots(who, sent)
        parts = (v, 5 * S1), (F.centre((s.image(j) - s.times(v)) % Q), 5 * np.hypot(S2, Q / 2**BW / 12**0.5))
        return [bool(np.abs(p).max() <= 7 * d and np.linalg.norm(p) <= 1.12 * d * p.size**0.5) for p, d in parts]

    def stage(s, j, sent=None):
        """0 for a pass. Stage 1, before images open: one polynomial, short slots. Stage 2: a short rest of the image."""
        sent = sent or s.held(j)
        found = candidates(sent)
        one, two = s.short(j, found[0], sent) if len(found) == 1 else (False, False)
        return 1 if not one else 2 if not two else 0

    test = lambda s, j, sent=None: s.stage(j, sent) == 0

    def coin(s, j, liars=()):
        """Nine openings, dealt at degree 8 and decoded. Each party tests them against the dealers' digests."""
        ops = rng.integers(0, Q, (f + 1, 17))
        digests = [X("cm", bytes([j, a]), o.tobytes(), n=64) for a, o in enumerate(ops)]
        pts = mm(COIN, np.concatenate([ops[None], rng.integers(0, Q, (f, f + 1, 17))]))
        for i in liars:
            pts[i - 1] = rng.integers(0, Q, pts[0].shape)
        mix = rng.integers(0, Q, pts[0].size)
        who = bw(P, [int((p.ravel() * mix % Q).sum() % Q) for p in pts], f)[: f + 1]
        got = mm(lag([P[i] for i in who], [0]), pts[who])[0]
        assert digests == [X("cm", bytes([j, a]), o.tobytes(), n=64) for a, o in enumerate(got)]
        return got.tobytes()

    def challenge(s, j, msg, coin):
        mu, w = F.message_rep(s.pk, msg), s.image(j)
        b = np.frombuffer(X("shift", X("request", s.pk, bytes([j]), mu, w.tobytes(), n=64), coin, n=4096), np.uint8)
        delta = (b[b < 255][:1280] % 3).astype(np.int64).reshape(5, 256) - 1
        moved = [(w + s.times(delta) + rot(s.a1, x)) % Q for x in range(16)]
        low = [np.abs(F.centre(m - 2 * F.G2 * F.high_bits(m))) for m in moved]
        k = int(np.argmin([(np.maximum(0, 43700 + x - F.G2).astype(float) ** 2).sum() for x in low]))
        delta[0, k] += 1
        w1 = F.high_bits(moved[k])
        ct = F.challenge(mu, w1)
        return delta, w1, ct, F.sample_in_ball(ct)

    def answers(s, j, c):
        y, ck = s.held(j), ring(c, s.key)
        return {i: (y[i] + ck[i - 1]) % Q for i in P}

    def valid(s, sig, msg):
        try:
            MLDSA65PublicKey.from_public_bytes(s.pk).verify(sig, msg)
            return True
        except Exception:
            return False

    def finish(s, z, ch, msg):
        delta, w1, ct, c = ch
        z = z + delta
        v = (s.times(z) - ring(c, s.t1 << F.D)) % Q
        h = (F.high_bits(v) != w1).astype(np.int64)
        return np.abs(z).max() < F.G1 - 196 and h.sum() <= F.OMEGA and s.valid(F.sig_encode(ct, z, h), msg)

    def sign(s, j, change=None, who=GOOD):
        msg = b"block %d" % j
        ch = s.challenge(j, msg, s.coin(j, BAD if change else ()))
        sent = s.answers(j, ch[3])
        if change is None:
            return s.finish(slots(list(rng.permutation(who)), sent), ch, msg)
        sent = change(sent)
        return any(s.finish(slots(c, sent), ch, msg) for c in candidates(sent))

    def forge(s, z, c):
        s1 = F.centre(F.intt(F.ntt(z % Q) * np.array([pow(int(x), -1, Q) for x in F.ntt(c % Q)]) % Q))
        ct = F.challenge(F.message_rep(s.pk, b"never approved"), np.zeros((6, 256), np.int64))
        z = ring(F.sample_in_ball(ct), s1)
        return bool(np.abs(z).max() < F.G1 and s.valid(F.sig_encode(ct, z, np.zeros((6, 256), np.int64)), b"never approved"))


def moved(sent, z, who):
    e = rng.integers(1, Q, 256)
    return {i: (v + z[i - 1] * e * (i in who)) % Q for i, v in sent.items()}


def rank(m):
    return int(np.linalg.matrix_rank(np.concatenate([m[a - 1] for a in GOOD], axis=1).astype(float)))


b = Batch()
print("calm: test rows that pass: %d of 5; sessions that the stock verifier accepts: %d of 50" % (sum(b.test(j) for j in range(50, 55)), sum(b.sign(j, who=P) for j in range(50))))
noise = lambda s: {i: rng.integers(0, Q, 256) if i in BAD else v for i, v in s.items()}
rival = lambda s: moved(s, vanish(GOOD[:12], 1), BAD)
print("eight false shares in coin and answer: signed %d of 3 (random), %d of 3 (on a rival polynomial)" % (sum(b.sign(j, noise) for j in range(3)), sum(b.sign(j, rival) for j in range(3, 6))))
print("eight random false shares in a test row: it passes:", b.test(50, noise(b.held(50))))
print("four senders on a rival polynomial: the row passes:", b.test(51, moved(b.held(51), vanish(GOOD[:12], 1), BAD[:4])), "| five: it fails at stage", b.stage(51, moved(b.held(51), vanish(GOOD[:12], 1), BAD[:5])))

half = lambda x, y: (x + np.eye(5, dtype=np.int64)[0][:, None] * ((Q + 1) // 2), y)
for name, how in (("uniform error in a slot", {"lot": lambda x, y: (x + np.eye(5, dtype=np.int64)[2][:, None] * rng.integers(0, Q, 256), y)}), ("false body", {"body": rng.integers(0, Q, (6, 256))}), ("error of half the modulus", {"lot": half})):
    b = Batch({(2, 1): how})
    r = b.rows(2, 1)
    print("false lot, %s: its test row fails at stage %d; control with no test rows: %d of its %d nonces are spoiled" % (name, b.stage(b.test_row(2, 1)), sum(not b.sign(j) for j in r), len(r)))
l4 = next(l for l in range(5) if MIX[3, Batch.test_row(b, 2, 1), l])
b = Batch({(2, 1): {"lot": half}, (4, l4): {"lot": half}})
r = sorted(set(b.rows(2, 1)) | set(b.rows(4, l4)))
print("two such lots in one test row: all test rows pass: %s; %d of their %d nonces are spoiled" % (all(b.test(j) for j in range(50, 55)), sum(not b.sign(j) for j in r), len(r)))

b = Batch({(2, 1): {"points": vanish(GOOD[:9], 4)[:, None] * rng.integers(1, Q, 256) % Q}})
j, r = b.test_row(2, 1), b.rows(2, 1)
sent = {i: b.held(j, b.true if i in BAD else None)[i] for i in P}
found = candidates(sent)
print("slots moved off at eight honest points, eight accomplices: control, some polynomial fits 17 points and is short: %s; the rule of one polynomial fails it at stage %d; %d of %d nonces would be spoiled" % (any(all(b.short(j, c, sent)) for c in found), b.stage(j, sent), sum(not b.sign(x) for x in r), len(r)))

wide = lambda x, y: (x * 5 // 2, y * 5 // 2)
spike = lambda x, y: (x, y + (rng.permutation(1536) < 12).reshape(6, 256) * 31000)
for name, how in (("2.5 times as wide", wide), ("twelve peaks of 31,000", spike)):
    passed = spoiled = tried = 0
    for _ in range(4):
        b = Batch({(2, 1): {"lot": how}})
        passed, spoiled, tried = passed + b.test(b.test_row(2, 1)), spoiled + sum(not b.sign(j) for j in b.rows(2, 1)), tried + len(b.rows(2, 1))
    print("heavy lot, %s: the test row passes %d of 4 times; %d of %d nonces are spoiled" % (name, passed, spoiled, tried))
b = Batch({(2, 1): {"lot": lambda x, y: (x * 3, y * 3)}})
print("heavy lot, three times as wide: the test row fails at stage", b.stage(b.test_row(2, 1)))
b = Batch({(2, 1): {"lot": lambda x, y: (x, y * 3)}})
print("heavy lot, second part three times as wide: the test row fails at stage", b.stage(b.test_row(2, 1)))

b = Batch()
c = b.challenge(0, b"m", b.coin(0))[3]
z, own = slots(GOOD, b.answers(0, c)), [i - 1 for i in BAD]
print("a batch is opened after an answer: key and forgery:", b.forge(z - np.tensordot(b.mix[:, 0], b.x, 2), c), "| control, the lots of the cheaters alone:", b.forge(z - np.tensordot(b.mix[own, 0], b.x[own], 2), c))
c2 = b.challenge(0, b"m", b.coin(0))[3]
two = lambda other: b.forge(slots(GOOD[:9] + BAD, b.answers(0, c)) - slots(GOOD[9:] + BAD, b.answers(0, other)), c - c2)
print("two coins on one nonce, each honest party answers once: key and forgery:", two(c2), "| control, all answer one challenge:", two(c))
flat = MIX.copy()
flat[:, 50:] = np.eye(5, dtype=np.int64)
for name, mix in (("test row y takes lot y - a of dealer a", MIX), ("control, it takes lot y of each dealer", flat)):
    b = Batch(mix=mix)
    cs = [b.challenge(j, b"m", b.coin(j))[3] for j in range(25)]
    z = sum(slots(GOOD, b.answers(j, c)) for j, c in enumerate(cs)) - sum(n * slots(GOOD, b.held(50 + l)) for l, n in enumerate(MIX[0, :25].sum(0)))
    print("%s: rank %d of 55 on the honest lots; 25 answers give key and forgery: %s" % (name, rank(mix), b.forge(z, sum(cs))))

bits = np.eye(6, dtype=np.int64)[0][:, None] * np.full(256, 1 << BW - 1)
one, b = Batch({(2, 1): {"bits": bits}}), Batch({(2, 1): {"bits": bits}, (4, l4): {"bits": bits}})
r = sorted(set(b.rows(2, 1)) | set(b.rows(4, l4)))
print("half the modulus in a body: one fails at stage %d; two in one test row: all test rows pass: %s; %d of their %d nonces are spoiled" % (one.stage(one.test_row(2, 1)), all(b.test(j) for j in range(50, 55)), sum(not b.sign(j) for j in r), len(r)))

tone = np.rint(F.G1 * np.cos(np.pi * np.arange(256) / 256)).astype(np.int64)
b = Batch({(2, 1): {"lot": lambda x, y: (x + np.eye(5, dtype=np.int64)[0][:, None] * tone, y)}})
print("false lot, one tone of height 2^19: its test row fails at stage %d; control with no test rows: %d of its %d nonces are spoiled" % (b.stage(b.test_row(2, 1)), sum(not b.sign(j) for j in b.rows(2, 1)), len(b.rows(2, 1))))
b = Batch()
v = slots(GOOD, b.held(50))
inside = lambda p: np.abs(p).max() <= 7 * 5 * S1 and np.linalg.norm(p) <= 1.12 * 5 * S1 * p.size**0.5
pairs = lambda e: sum(inside(np.concatenate([F.centre(v[:1] + e + rot(e, g)), v[1:]])) for g in range(512))
shapes = [("uniform", rng.integers(0, Q, 256)), ("the tone", tone)] + [("half the modulus on each coefficient in %d" % 2**j, (np.arange(256) % 2**j == 0) * ((Q + 1) // 2)) for j in range(4)]
print("two errors of one shape in a test row, relative rotations of 512 that pass the first test:", "; ".join("%s %d" % (name, pairs(e)) for name, e in shapes))


def late(b, j, who):
    """The stage of row j if the cheaters send on the short polynomial and one honest party is late. A random point fits nothing, as a missing one."""
    sent = {i: b.held(j, b.true if i in BAD else None)[i] for i in P}
    return b.stage(j, sent | ({who: rng.integers(0, Q, 256)} if who else {}))


for at in (9, 10):
    b = Batch({(2, 1): {"points": vanish(GOOD[:at], 13 - at)[:, None] * rng.integers(1, Q, 256) % Q}})
    j, r = b.test_row(2, 1), b.rows(2, 1)
    passed = [i for i in GOOD if late(b, j, i) == 0]
    print("slots moved by a polynomial that vanishes at %d honest points, one honest party late: both tests pass for %d of the 17 parties; %d of %d nonces are spoiled | control, nobody late: it fails at stage %d" % (at, len(passed), sum(not b.sign(x) for x in r), len(r), late(b, j, None)))
b = Batch({(2, l): {"points": vanish(GOOD[:10], 3)[:, None] * rng.integers(1, Q, 256) % Q} for l in range(5)})
print("five such lots, one in each test row, and one late party: test rows that pass: %d of 5; %d of 50 nonces are spoiled" % (sum(late(b, j, GOOD[0]) == 0 for j in range(50, 55)), sum(not b.sign(j) for j in range(50))))
