"""The lengths of Nunatak's messages in bytes, by sections 4 to 6 of specs/nunatak.md, and the chances that an attempt passes.

batch() gives what each party sends in one batch, signing() the messages of an attempt, and chances() the rates of the tests.
A level holds the sizes that FIPS 204 fixes.
"""
from collections import namedtuple

import numpy as np

q = 8380417
GAMMA1, GAMMA2, G = 2**19, (q - 1) // 32, (q - 1) // 16
Level = namedtuple("Level", "name nz nw beta tau omega")
L65 = Level("ML-DSA-65", 1280, 1536, 196, 49, 55)
B, BW, TOP = 16, 14, 16  # precisions of the two roundings; top bits of psi'_B in message 2
MASK, MASKW = (-171, 342), (-9, 18)  # least value and number of values of a piece of m and of m'
LANES, LEVELS, ELEMENT, MAC, DIGEST, ROWS = 16, 5, 32, 32, 64, 9
TAG = 3 * ROWS  # a vector tag
KEY_TAGS, ATTEMPT_TAGS = 256 * TAG, ELEMENT + 2 * TAG
FRAME, START, ITEM = 1 + 4, 1 + 64 + 4 + 4, 1 + 4 + 4  # heads of a frame, of a start and of another item


def cell(b):
    return -(-q >> b)


def packed(count, bits):
    return -(-count * bits // 8)


def side(b, top):
    """For one coordinate, with binary steps after a first digit of three places (Algorithms 4 and 5 and the relations):
    dealt bits, openings, products in the dealer's proof, products in a signer's proof."""
    carries, products, steps = b + top - 1, 4, b - 3
    return carries + products + steps, steps + top, 2 * (carries + products + steps), 7 + 2 * (steps - 1) + 3 * top


def values(slots):
    """The values that a prover sends at each level, for a lane of so many slots (Algorithm C1)."""
    m, out = max(slots, 1), [15]
    for i in range(2, LEVELS + 1):
        size = 1
        while size ** (LEVELS + 1 - i) < m:
            size += 1
        m = -(-m // size)
        out.append(2 * size if i == LEVELS else 2 * size - 2)
    assert m == 1
    return out


def bodies(openings):
    """The bodies that E1 and E2 send, by Take and Send of Algorithm 7 played on counts."""
    new = lambda: dict(formed=0, opened=0, shown=0, coins=0, levels=0, taken=0, ended=False, first=True)
    signers, sent, turn, body = [new(), new()], [0, 0], 0, None
    while True:
        s = signers[turn]
        before = s["formed"]
        if body:
            s["opened"] += body["halves"]
            s["formed"] = max(s["formed"], s["opened"])
            s["coins"] += body["coin"]
            s["taken"] += body["level"]
        if s["opened"] < openings and s["formed"] == s["opened"]:
            s["formed"] += 1
        done = s["opened"] == openings
        coin = done and s["shown"] < LEVELS and s["shown"] <= s["taken"]
        level = done and s["levels"] < s["coins"]
        s["shown"] += coin
        s["levels"] += level
        end = not s["ended"] and s["levels"] == LEVELS and s["taken"] == LEVELS
        s["ended"] |= end
        body = dict(halves=s["formed"] - before, coin=coin, level=level)
        if not (s["first"] or body["halves"] or coin or level or end):
            assert all(x["ended"] for x in signers)
            return sent
        s["first"] = False
        sent[turn] += 1
        turn = 1 - turn


def batch(sides, attempts, old, key_tags=KEY_TAGS, attempt_tags=ATTEMPT_TAGS):
    """Bytes of one batch. sides lists (coordinates, b, top bits) of each side that the batch has. Gives what the dealer,
    E1 and E2 send, E1 without the dealer's part for E2, the bytes that E1 relays, the round trips, the slots of a lane in the
    dealer's proof and in a signer's, and the bodies of E1 and E2 with their bytes."""
    count = [(n, *side(b, top)) for n, b, top in sides if n]
    dealt, halves = sum(n * d for n, d, *_ in count) // 8, sum(n * o for n, _, o, *_ in count) // 8
    slots = sum(n * s for n, _, _, s, _ in count) // LANES, sum(n * s for n, *_, s in count) // LANES
    proof_d, proof_e = (ELEMENT * sum(values(s)) for s in slots)
    plan = 4 + (64 + 4) * old + attempts
    request = len("nunatak/request") + 64 + plan + 2 * 32
    shared = 2 * ELEMENT + LEVELS * ELEMENT + key_tags + attempts * attempt_tags + MAC  # a pair, tags on coins, signing tags
    first, second = (LEVELS + 1) * DIGEST + shared, dealt + proof_d + shared
    sent = bodies(sum(o for _, _, o, *_ in count))
    fields = 3 * ELEMENT + halves + LEVELS * 2 * ELEMENT + proof_e + MAC  # last point and pair, halves, coins, levels, end
    exchange = [fields + n * (5 + MAC) for n in sent]  # a body has four flags, a count and a MAC
    return dict(dealer=4 + first + second, first=plan + 32 + request + 64 + exchange[0], second=64 + exchange[1],
                relayed=4 + second, rounds=2 + sent[1], slots=slots, bodies=sent, exchange=exchange)


def plan(level, fresh, old, attempts):
    """A batch of Nunatak with so many fresh nonces, old nonces and attempts."""
    return batch([(level.nz * fresh, B, 3), (level.nw * attempts, BW, 4)], attempts, old)


def signing(level):
    """The messages of an attempt with their MACs (section 6), and those of the schedule in three messages (proofs/nunatak.md,
    sections 1.2 and 5), which take the same encodings: answer3 from E2, release3 from E1."""
    nu, low, wide = packed(level.nw, 4) + ELEMENT, packed(level.nw, 23), packed(level.nz, 23)
    masks = packed(level.nz, 3) + packed(level.nz, (MASK[1] - 1).bit_length())
    return dict(start=nu + MAC, answer=nu + packed(level.nw, TOP) + MAC, open=low + wide + TAG + MAC,
                release=1 + packed(level.nw, 23 - TOP) + wide + TAG + masks + MAC, reject=1 + MAC, close=MAC, skip=MAC,
                answer3=nu + low + wide + TAG + MAC, release3=1 + low + wide + TAG + masks + MAC)


def windows(level):
    """The margins of (T1) and (T3), and the two terms of (T2)."""
    up, down = -16 * 3 * MASKW[0], 16 * 3 * (MASKW[0] + MASKW[1] - 1) + 3 * 15
    return cell(BW) + 16 * level.beta, cell(B) + 8 * level.beta, up, down


def counted(lo, hi, w1, ct0, level):
    """Whether (T2) counts a coefficient, as Window writes it."""
    _, _, up, down = windows(level)
    return ((hi + w1 - 8 * G + up) // 16 + ct0 > GAMMA2) | (-((down - (lo + w1 - 8 * G)) // 16) + ct0 <= -GAMMA2)


def count_chance(ct0, level, gap):
    """The chance that (T2) counts a coefficient, for uniform w1 and for lo uniform where [lo, lo + gap] passes (T1)."""
    margin, _, up, down = windows(level)
    least, most, total = margin, q - margin - 1 - gap, 0
    for w1 in range(16):
        above = 16 * (GAMMA2 - ct0 + 1) + 8 * G - up - w1 - gap  # counted from here up
        below = 8 * G + down - w1 - 16 * (GAMMA2 + ct0)  # counted up to here
        total = total + np.clip(most - above + 1, 0, None) + np.clip(below - least + 1, 0, None)
    return total / (16 * (most - least + 1))


def products(level, draws, seed):
    """Draws of c t0: t0 from Power2Round of a uniform t, a new key for each draw, and c with tau signs at uniform places."""
    rng = np.random.default_rng(seed)
    t = rng.integers(0, q, (draws, level.nw // 256, 256))
    t0 = (t + 2**12 - 1) % 2**13 - 2**12 + 1
    places = rng.random((draws, 256)).argsort(axis=1)[:, : level.tau]
    signs = 2 * rng.integers(0, 2, (draws, level.tau)) - 1
    twice, out = np.concatenate([-t0, t0], axis=2), np.zeros_like(t0)
    for k in range(level.tau):
        at = (256 - places[:, k])[:, None, None] + np.arange(256)
        out += signs[:, k, None, None] * np.take_along_axis(twice, np.broadcast_to(at, t0.shape), axis=2)
    return out.reshape(draws, -1)


def few(chance, most):
    """For each row of chances of independent events, the chance that at most so many come."""
    law = np.zeros((len(chance), most + 1))
    law[:, 0] = 1
    for p in chance.T:
        law[:, 1:] = law[:, 1:] * (1 - p[:, None]) + law[:, :-1] * p[:, None]
        law[:, 0] *= 1 - p
    return law.sum(axis=1)


def chances(level, draws=4000, seed=1):
    """The chances of (T1) under Early and under Test, of (T2) beside each (a mean over keys and challenges, with its standard
    error), and of (T3). The view is taken as uniform (Lemma 4 of proofs/nunatak.md) and the challenge as drawn apart from w1."""
    m1, m3, _, _ = windows(level)
    gap, ct0, out = 2 ** (23 - TOP) - 1, products(level, draws, seed), {}
    for name, g in (("early", gap), ("whole", 0)):
        share = few(count_chance(ct0, level, g), level.omega)
        out[name] = (1 - (2 * m1 + g) / q) ** level.nw
        out[name + " hints"], out[name + " error"] = share.mean(), share.std() / draws**0.5
    out["wide"] = (1 - 2 * m3 / q) ** level.nz
    return out
