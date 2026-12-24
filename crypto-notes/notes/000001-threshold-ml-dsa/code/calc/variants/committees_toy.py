"""A toy of three signers on pair coins with one joint test (proofs/glaze-committees.md), at ML-DSA-65's parameters, 3 of 5.

Run: python3 committees_toy.py   (about two minutes)
Idealized: a dealer makes the key, nonces are rounded normal draws from a seeded generator, scores use floating point, and
the number E comes from an ideal pool (committees_pool.py runs its circuit). The cryptography package verifies. Each attack drops
one rule, and its control keeps the rule.
"""
import hashlib
import importlib
from itertools import combinations
from math import log, sqrt

import cryptography  # noqa: F401
import numpy as np
from scipy.special import ndtr

from _committees import STEP, V0, statistic

ml, st = importlib.import_module("_mldsa"), importlib.import_module("_steer")
PS, Q, N = ml.SETS[65], ml.Q, 5
V, HID, B, LEVEL, W, CHAIN = 136.4e6, 20500, 0.0855, 1.357, 240, 13
SIG = np.r_[np.full(1280, sqrt(32 * V)), np.full(1536, sqrt(V))]
st.FILTER[65] = 1250
H = lambda *p, n=32: hashlib.shake_256(b"|".join(x if isinstance(x, bytes) else repr(x).encode() for x in p)).digest(n)
gen = lambda *p: np.random.default_rng(list(H(*p)))
xor = lambda *x: bytes(np.bitwise_xor.reduce([np.frombuffer(a, np.uint8) for a in x]))
cell = lambda w: (w + (w >> 10)) >> 13


def padded_score(inner, square, xi):
    """The score of a group with its pad: inner has the variance square, and the pad brings it to B^2."""
    return inner - B * B / 2 + np.sqrt(B * B - square) * xi


class Key:
    def __init__(k, seed):
        for run in range(99):
            k.seed = [H(seed, run, u) for u in range(N)]
            k.s = [gen(x).integers(-4, 5, 2816) for x in k.seed]
            x = np.array([k.share(S, m) / 3 for S in combinations(range(N), 3) for m in S]).reshape(-1, 11, 256)
            if statistic(x)[0].max() <= 32 * B * B * (V - V0):
                break
        rho = H(seed, "rho")
        k.a = ml.expand_a(PS, rho)
        k.t1, k.t0 = ml.power2round(k.image(sum(k.s)))
        k.pk, k.steer = ml.pk_encode(rho, k.t1), st.Key(PS, k.a, k.t0, HID)

    def share(k, S, m): return 3 * k.s[m] + sum(k.s[u] for u in range(N) if u not in S)   # of the group that lacks m
    def key(k, *who): return H("key", sorted(who), *[k.seed[u] for u in range(N) if u not in who])
    def image(k, x): return (ml.mat_vec(k.a, x[:1280], ml.ZETAS) + x[1280:]) % Q


class Pool:
    """Group g is the pair of places g and g + 1 in S. Place i holds groups i and i - 1."""

    def __init__(p, k, S, toss):
        p.k, p.S, p.pid, p.memo = k, S, H("pool", S, toss), {}
        p.gk = [H(k.key(S[g], S[(g + 1) % 3]), p.pid) for g in range(3)]
        p.x = [k.share(S, S[(g + 2) % 3]) for g in range(3)]

    def draw(p, g, j):
        if (g, j) not in p.memo:
            r = gen(p.gk[g], p.pid, j)
            y = np.rint(r.standard_normal(2816) * SIG).astype(np.int64)
            p.memo[g, j] = y, p.k.image(y), r.standard_normal(), 32 * np.log2(1 + r.random() * (2 ** (1 / 32) - 1)), int(r.integers(512))
        return p.memo[g, j]

    def number(p, j):   # the ideal pool: E, and the opened value e
        r = gen("ideal", p.pid, j)
        K = min(int(r.geometric(1 - 2 ** (-1 / 32))) - 1, 32 * CHAIN)
        return K, (K + sum(p.draw(g, j)[4] for g in range(3))) % 512

    def count(p, g, j, c):
        y, _, xi, dither, _ = p.draw(g, j)
        v = ml.times(c, p.x[g]) / 3 / SIG
        score = padded_score(-(y / SIG) @ v, v @ v, xi)
        return int(np.floor((LEVEL / 3 - score) / STEP + dither))

    def z(p, g, j, c): return (p.draw(g, j)[0][:1280] + ml.times(c, p.x[g][:1280]) * pow(3, -1, Q)) % Q


def code(i, get, f=lambda x: x):
    """The half that place i sends, for the values get(g) of its two groups; f rounds a sum of first or second halves."""
    half = lambda g, h: np.split(get(g), 2)[h]
    if i == 0:
        return f(half(0, 0) + half(2, 0)) - f(half(2, 1))
    if i == 1:
        return f(half(0, 1) + half(1, 1)) - f(half(1, 0))
    return f(half(1, 0)) + f(half(2, 1))


decode = lambda m: np.r_[m[0] + m[2], m[1] + m[2]]


class Party:
    def __init__(s, pool, i, **off):
        s.p, s.i, s.off, s.next, s.state, s.sent = pool, i, off, 0, None, 0
        s.others = [l for l in range(3) if l != i]
        s.pair = lambda l: pool.k.key(pool.S[i], pool.S[l])

    def commit(s, first, K):
        assert K >= 1 and (first >= s.next or s.off.get("index"))
        s.next, s.at, s.state = first + K, range(first, first + K), "committed"
        s.sd = H(s.p.k.key(s.p.S[s.i]), s.p.pid, first, K, n=48)
        s.cm, s.sent = H("cm", s.i, s.sd, n=64), s.sent + 64 + 960 * K
        return s.cm, [(code(s.i, lambda g: s.p.draw(g, j)[1], lambda w: cell(w % Q)) + pad(s.i, s.sd, j)) % 1024 for j in s.at]

    def reveal(s, cms, sums, msg):
        assert s.state == "committed" and cms[s.i] == s.cm
        s.state, s.cms, s.sums, s.mu = "bound", cms, sums, ml.message_hash(s.p.k.pk, b"", msg)
        s.ssid = H(s.p.pid, s.at, s.mu, *cms, *[x.tobytes() for x in sums], n=64)
        s.gate = gate = lambda giver, l: bytes(48) if s.off.get("gate") else H("gate", s.pair(l), giver, s.ssid, n=48)
        s.tag = tag = gate if s.off.get("tag") or s.off.get("gate") else lambda giver, l: H("tag", s.pair(l), giver, s.ssid)
        s.sent += 208
        return xor(s.sd, *[gate(l, l) for l in s.others]), {l: gate(s.i, l) for l in s.others}, {l: tag(s.i, l) for l in s.others}

    def score(s, sds, tags):
        assert s.state == "bound"
        s.state = None
        if any(H("cm", l, sds[l], n=64) != s.cms[l] for l in range(3)):
            return None
        if any(tags[l] != s.tag(l, l) for l in s.others) and not s.off.get("test"):
            return None
        s.state, s.picks = "scored", picks(s.p.k, s.mu, s.at, s.sums, sds)
        s.o = {(g, j): (-s.p.draw(g, j)[4] - s.p.count(g, j, x[3])) % 512 for j, x in s.picks.items() if x for g in (s.i, (s.i - 1) % 3)}
        s.sent += (9 * len(s.at) + 7) // 8
        return {j: s.o[s.i, j] for j, x in s.picks.items() if x}

    def respond(s, j, o):
        assert s.state == "scored"
        s.state = None
        if len(o) != 3 or any(o[g] != s.o[g, j] for g in (s.i, (s.i - 1) % 3)) or (s.p.number(j)[1] + sum(o)) % 512 >= W:
            return None
        lb = H(s.ssid, j, s.picks[j][2], o, n=64)
        r = 0 if s.off.get("mask") else gen(s.p.k.key(*s.p.S), lb).integers(0, Q, 640) * (-1 if s.i == 2 else 1)
        key = lambda sender, l: H("seal", s.pair(l), sender, lb)
        seal = 0 if s.off.get("seal") else sum(gen(key(s.i, l)).integers(0, Q, 640) for l in s.others)
        s.sent += 1840 + 64
        return (code(s.i, lambda g: s.p.z(g, j, s.picks[j][3])) + r + seal) % Q, {l: key(l, l) for l in s.others}


def pad(i, sd, j): return gen("pad", i, sd, j).integers(0, 1024, 768)


def picks(k, mu, at, sums, sds):
    opened = [(x - decode([pad(i, sds[i], j) for i in range(3)])) % 1024 for j, x in zip(at, sums)]
    return {j: st.steer(k.steer, mu, ((2 * x + 2) * Q >> 11) % Q) for j, x in zip(at, opened)}


def start(parties, first, K, msgs):
    cms, sw = zip(*[s.commit(first, K) for s in parties])
    sums = [decode([sw[i][j] for i in range(3)]) % 1024 for j in range(K)]
    rv = [s.reveal(cms, sums, m) for s, m in zip(parties, msgs)]
    sds = [xor(rv[i][0], *[rv[l][1][i] for l in range(3) if l != i]) for i in range(3)]
    return [s.score(sds, {l: rv[l][2][s.i] for l in s.others}) for s in parties]


def unseal(replies, i, sealed=True):
    keys = [r[1][i] if r else H("guess") for l, r in enumerate(replies) if l != i]
    return (replies[i][0] - (sum(gen(x).integers(0, Q, 640) for x in keys) if sealed else 0)) % Q


def session(parties, first, K, msg):
    """An honest coordinator. Returns the passing attempts, the called one, its three halves and the signature."""
    p, o = parties[0].p, start(parties, first, K, [msg] * 3)
    good = [j for j in o[0] if (p.number(j)[1] + sum(x[j] for x in o)) % 512 < W]
    if not good:
        return good, None, None, None
    j = good[0]
    replies = [s.respond(j, [x[j] for x in o]) for s in parties]
    m, (u, w1, ct, c) = [unseal(replies, i) for i in range(3)], parties[0].picks[j]
    return good, j, m, st.combine(PS, p.k.a, p.k.t1, w1, ct, c, (decode(m) + u) % Q)


def group(k, S, toss, **off):
    p = Pool(k, S, toss)
    return p, [Party(p, i, **off) for i in range(3)]


def forges(k, s1):
    """With the whole first part of the key, (c~, c s1, no hints) verifies at w1 = 0."""
    ct = hashlib.shake_256(ml.message_hash(k.pk, b"", b"forged") + bytes(768)).digest(48)
    z = ml.times(ml.sample_in_ball(PS, ct), s1)
    return ml.stock_verify(PS, k.pk, b"", b"forged", ml.sig_encode(PS, ct, z, np.zeros(1536, bool)))


def matrix(c): return np.stack([ml.times(c, e) for e in np.eye(256, dtype=np.int64)], 1)


def solve3(a):
    a, row = a % 3, 0
    for col in range(a.shape[1] - 1):
        at = row + np.flatnonzero(a[row:, col])[0]
        a[[row, at]] = a[[at, row]]
        a[row] = a[row] * a[row, col] % 3
        hit = np.flatnonzero(a[:, col])
        hit = hit[hit != row]
        a[hit] = (a[hit] - a[hit, col, None] * a[row]) % 3
        row += 1
    return a[:row, -1]


def honest(k):
    tried = passed = called = signed = valid = wrong = sent = 0
    for S in combinations(range(N), 3):
        p, parties = group(k, S, "honest")
        for n in range(16):
            good, j, _, sig = session(parties, 4 * n, 4, b"m%d" % n)
            tried, passed, called, signed = tried + 4, passed + len(good), called + (j is not None), signed + bool(sig)
            valid += bool(sig) and ml.stock_verify(PS, k.pk, b"", b"m%d" % n, sig)
            wrong += bool(sig) and ml.stock_verify(PS, k.pk, b"", b"other", sig)
        assert len({s.sent for s in parties}) == 1
        sent += parties[0].sent
    model = np.exp(-LEVEL) * (1 - 2 ** (-W / 32))
    assert abs(passed / tried - model) < 3 * sqrt(model / tried) and valid == signed and wrong == 0
    print(f"honest runs on all ten signer sets: {tried} attempts, {passed} pass ({passed / tried:.3f}, model {model:.3f}), {called} called, "
          f"{signed} signed, {valid} verify, {wrong} verify on another message; {sent / signed / 1000:.1f} kB a signer and signature, with no pool")


def false_score(k, **off):
    """Place 0 cheats on the number of group 0, so that a rejected attempt seems to pass. Does half of a hidden response open?"""
    p, parties = group(k, (0, 1, 2), "seal", **off)
    o = start(parties, 0, 4, [b"m"] * 3)
    j = next(j for j in o[0] if (p.number(j)[1] + sum(x[j] for x in o)) % 512 >= W)
    claim = [-(p.number(j)[1] + o[1][j] + o[2][j]) % 512, o[1][j], o[2][j]]
    parties[0].o[0, j] = claim[0]
    replies, c = [s.respond(j, claim) for s in parties], parties[0].picks[j][3]
    r = gen(k.key(0, 1, 2), H(parties[0].ssid, j, parties[0].picks[j][2], claim, n=64)).integers(0, Q, 640)
    return replies[1] is None and bool(((unseal(replies, 2, not off) + r - p.z(2, j, c)[640:] - p.z(1, j, c)[:640]) % Q == 0).all())


def outside(k, **off):
    """Party 3 is corrupt and does not sign. Do the halves show its missing piece modulo 3?"""
    (p, parties), rows, n = group(k, (0, 1, 2), "mask", **off), [], 0
    while len(rows) < 3:
        _, j, m, _ = session(parties, 4 * n, 4, b"m")
        n += 1
        if j is not None:
            c = parties[0].picks[j][3]
            full, known = np.kron(np.eye(5, dtype=np.int8), matrix(c).astype(np.int8)), ml.times(c, k.s[4][:1280])
            rows.append(np.c_[full[:640] + full[640:], (ml.centred(3 * m[2]) - known[:640] - known[640:]) % 3].astype(np.int8))
    return bool((solve3(np.vstack(rows)) == k.s[3][:1280] % 3).all())


def twice(k, **off):
    """Place 0 is corrupt, and both honest signers serve one index twice. Does it get the key?"""
    p, parties = group(k, (0, 1, 2), "index", **off)
    for j in range(60):
        seen = []
        for msg in (b"x", b"y"):
            try:
                _, at, m, _ = session(parties, j, 1, msg)
            except AssertionError:
                return False
            if at is not None:
                c = parties[0].picks[j][3]
                seen.append((c, (decode(m) - p.z(0, j, c) - p.z(2, j, c)) % Q))
        if len(seen) == 2:
            d = ml.centred(3 * (seen[0][1] - seen[1][1])).reshape(5, 256).T.astype(float)
            x = np.rint(np.linalg.solve(matrix(seen[0][0] - seen[1][0]).astype(float), d).T.ravel()).astype(np.int64)
            return forges(k, (x - k.s[3][:1280] - k.s[4][:1280]) // 3 + sum(k.s[u][:1280] for u in range(1, N)))


def split(k, **off):
    """The coordinator shows two messages to the two honest signers. Does one nonce meet two challenges?"""
    _, parties = group(k, (0, 1, 2), "split", **off)
    o = start(parties, 0, 1, [b"x", b"x", b"y"])
    return o[1] is not None and o[2] is not None and parties[1].picks[0][2] != parties[2].picks[0][2]


def foreign(k, **off):
    """Place 0 is corrupt. Each honest signer is shown a digest of the coordinator's own at the place of the other."""
    _, (a, b, c) = group(k, (0, 1, 2), "foreign", **off)
    for s in (a, b, c):
        s.commit(0, 1)
    fake, out = bytes(48), []
    for s, other in ((b, 2), (c, 1)):
        cms, sds = [a.cm, b.cm, c.cm], [a.sd, b.sd, c.sd]     # a signer needs no gate to know its own seed
        cms[other], sds[other] = H("cm", other, fake, n=64), fake
        s.reveal(cms, [np.zeros(1536, int)], b"m")
        out.append(s.score(sds, {0: s.tag(0, 0), other: bytes(32)}))
    return None not in out and b.picks[0][2] != c.picks[0][2]


def restored(k, **off):
    """Place 0 is corrupt, and place 1 is restored to the start of its pool. Does it score a used nonce again?"""
    _, (a, b, c) = group(k, (0, 1, 2), "restored", **off)
    start([a, b, c], 0, 1, [b"m"] * 3)
    first, b.next = b.picks[0][2], 0
    b.commit(0, 1)
    reply = b.reveal([a.cm, b.cm, c.cm], [np.zeros(1536, int)], b"m")[0]
    gate = xor(reply, b.sd, b.gate(0, 0))          # the seed was shown, and the cheater holds its own gate
    return b.score([a.sd, b.sd, c.sd], {0: b.tag(0, 0), 2: gate}) is not None and b.picks[0][2] != first


def spread(k, padded, count=4_000_000):
    """How far, in standard errors, the opened numbers follow the length of c times the true share, and times another share."""
    rng, cs = np.random.default_rng(5), []
    while len(cs) < 5000:
        c = ml.sample_in_ball(PS, rng.bytes(48))
        cs += [c] * st.admissible(PS, c)
    length = lambda x: np.array([np.linalg.norm(ml.times(c, x) / 3 / SIG) for c in cs])
    true, other = length(k.share((0, 1, 2), 0)), length(k.share((2, 3, 4), 4))
    at = rng.integers(0, 5000, count)
    dither = 32 * np.log2(1 + rng.random(count) * (2 ** (1 / 32) - 1))
    inner, number = true[at] * rng.standard_normal(count), rng.geometric(1 - 2 ** (-1 / 32), count) - 1
    score = padded_score(inner, true[at]**2, rng.standard_normal(count)) if padded else inner - true[at]**2 / 2
    v = number - np.floor((LEVEL / 3 - score) / STEP + dither)
    edge = -(v + LEVEL / 3 / STEP) * STEP / true.mean()          # the place of v against the edge that n smooths
    g = edge * np.exp(-edge**2 / 2) / ndtr(-edge)
    return [np.corrcoef(x[at], g)[0, 1] * sqrt(count) for x in (true, other)]


if __name__ == "__main__":
    k = Key("toy")
    honest(k)
    for what, attack, off in (("no seal: half of a rejected response opens", false_score, "seal"), ("no common mask: a piece shows modulo 3", outside, "mask"),
                              ("an index serves twice: forgery", twice, "index"), ("no gates and no tags: one nonce meets two challenges", split, "gate"),
                              ("tags not tested: one nonce meets two challenges", foreign, "test"),
                              ("gates in place of tags: one restored signer scores a nonce twice", restored, "tag")):
        broken, kept = attack(k, **{off: True}), attack(k)
        assert broken and not kept
        print(f"{what}: {broken}; with the rule: {kept}")
    bare, padded = spread(k, False), spread(k, True)
    assert bare[0] > 5 and max(map(abs, padded)) < 3
    print(f"no pad: four million opened numbers follow the true share by {bare[0]:.0f} standard errors and another by {bare[1]:.0f}; "
          f"with the pad by {padded[0]:.1f} and {padded[1]:.1f}")
