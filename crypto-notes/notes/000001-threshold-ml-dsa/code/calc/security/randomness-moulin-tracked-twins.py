"""Tracked Moulin: what twins show to the coordinator alone.

Run: python3 randomness-moulin-tracked-twins.py
Models: the messages that each play reads, at the printed fields (P of 44 bits, q, the ring of degree 16,384 modulo
a 131-bit Q), for 3 of 5. In the first play all honest signers of one batch are copied. In the other three nobody is
corrupt, three parties are hit one after the other, each in a batch whose other signers are good, and three shares
give the key. The MPC, the proofs and the rejection test are ideal, and in the second play one stream of the open seed
stands for the mask of the key step.
Mends: the open seed reads the run's name, which a replay of the peers' first messages brings back; a seed opens, and
the key of a response comes out, only with a part from each peer on the same view.
"""
from _mldsa65 import *

P, T, PARTIES, RING = 240 * Q * 2 ** 13 + 1, 3, 5, 16384
BIGQ = (1 << 131) - 1
H = lambda *x: shake256(b"|".join(x), 48)


def stream(seed, n, m):
    return np.array([int.from_bytes(b, "little") % m for b in zip(*[iter(shake256(seed, 24 * n))] * 24)], dtype=object)


def share(secret, m, rng):
    co = [np.array(secret, dtype=object).reshape(-1)] + [stream(rng.bytes(32), secret.size, m) for _ in range(T - 1)]
    return {i: sum(c * i ** k for k, c in enumerate(co)) % m for i in range(1, PARTIES + 1)}


def ring_mul(a, s):
    """a s in Z_Q[X]/(X^16384 + 1), for a short s, by one product of integers."""
    w = 160
    big = lambda v: int.from_bytes(b"".join(int(x).to_bytes(w // 8, "little") for x in v), "little")
    f = (big(a) * big(s + 32)).to_bytes(2 * RING * w // 8, "little")
    f = np.array([int.from_bytes(f[i:i + w // 8], "little") for i in range(0, len(f), w // 8)], dtype=object)
    run = np.cumsum(a)
    return (f[:RING] - f[RING:] - 32 * (2 * run - run[-1])) % BIGQ


def finish_play(key, got, m, rng):
    w = lagrange(list(got), 0, m)
    s1 = sum(x * got[i] for x, i in zip(w, got)) % m
    s1 = np.array([int(v) if v < m // 2 else int(v - m) for v in s1[:L * N]], dtype=object)
    if max(abs(v) for v in s1) > ETA:
        return False
    return forges(key.pk, s1.astype(np.int64).reshape(L, N), rng)


def weight(i, m):
    signers = [i, 4, 5]
    return lagrange(signers, 0, m)[0]


def exit_play(seed, repeat, mend, replay=False):
    """A draw repeats on a replayed request. One run ends by an exit, and the next reaches the key step."""
    rng = np.random.default_rng(seed)
    key = Key(rng)
    shares, got = share(np.concatenate([key.s1, key.s2]), P, rng), {}
    for i in (1, 2, 3):
        stored, draw = rng.bytes(32), rng.bytes(64)
        runs = [rng.bytes(48), rng.bytes(48)]  # good peers make the names of the two runs differ
        if replay:  # the run with the key step comes first, and the exit follows on its recorded first messages
            runs[0] = runs[1]
        draws = [draw, draw if repeat else rng.bytes(64)]
        opened = [H(b"open", H(stored, d, b"request"), run if mend else b"") for d, run in zip(draws, runs)]
        mask = lambda sd: stream(H(b"mask", sd, runs[1]), shares[i].size, P)
        sent = (weight(i, P) * shares[i] - mask(opened[1])) % P
        got[i] = (sent + mask(opened[0])) * pow(weight(i, P), -1, P) % P
    return finish_play(key, got, P, rng)


def engine_play(seed, hit, corrupt=()):
    """Copies answer the engine's second step on a false sum h + 1. The masks of the key step carry a sharing of
    zero, so only the sum over all three signers is of use."""
    rng = np.random.default_rng(seed)
    key = Key(rng)
    s_all = np.concatenate([key.s1, key.s2]).reshape(-1).astype(object)
    shares, n = share(np.concatenate([key.s1, key.s2]), P, rng), s_all.size
    a, h, b = (stream(rng.bytes(32), RING, BIGQ) for _ in range(3))
    zero = [stream(rng.bytes(32), n, P) for _ in range(2)]
    zero.append(-zero[0] - zero[1])
    total = 0
    for i, w in zip((1, 2, 3), lagrange([1, 2, 3], 0, P)):
        s, u = (np.rint(rng.normal(0, 2, RING)).astype(np.int64) for _ in range(2))
        v = np.array([int(x) for x in np.rint(rng.normal(0, 10.5 * P, RING))], dtype=object)
        upload, wide = (ring_mul(a, s) + v) % BIGQ, stream(rng.bytes(32), RING, BIGQ)
        step = lambda hh: (ring_mul(hh, s) + ring_mul(b, u) + wide) % BIGQ
        h2 = h.copy()
        h2[0] += i in hit
        diff = (step(h2) - step(h)) % BIGQ
        guess = np.array([int(x) if x < 32 else int(x - BIGQ) for x in diff], dtype=np.int64)
        noise = (upload - ring_mul(a, guess)) % BIGQ
        noise = np.array([x if x < BIGQ // 2 else x - BIGQ for x in noise], dtype=object)
        total = total + (w * shares[i] - v[:n] - zero[i - 1]) + (v if i in corrupt else noise)[:n]
    return finish_play(key, {1: total % P}, P, rng)


def ball(rng):
    return sample_in_ball(rng.bytes(48))


def as_poly(v):
    return np.array(v, dtype=np.int64).reshape(L, N)


def audit_play(seed, other_view, mend):
    """A copy opens the pieces that another view picks. One of them serves in the true run, and its attempt passes."""
    rng = np.random.default_rng(seed)
    key = Key(rng)
    shares, got = share(key.s1, Q, rng), {}
    for i in (1, 2, 3):
        seeds = [rng.bytes(48) for _ in range(38)]
        pick = lambda view: set(np.random.default_rng(list(H(b"audit", view))).choice(38, 8, replace=False))
        pairs, views = [rng.bytes(32) for _ in range(2)], [b"true", b"false%d" % i if other_view else b"true"]
        echo = [H(k, views[0]) for k in pairs]  # the good peers tag one view, and the coordinator hands these tags on
        opens = lambda view: pick(view) if not mend or echo == [H(k, view) for k in pairs] else set()
        true, twin = map(opens, views)
        assert len(true) == 8
        shown = true | twin
        use = min(shown - true) if shown - true else min(set(range(38)) - true)
        piece = lambda sd: as_poly(stream(H(b"piece", sd), L * N, Q))
        c = ball(rng)
        z = (piece(seeds[use]) + mul(c, weight(i, Q) * as_poly(shares[i]) % Q)) % Q
        known = piece(seeds[use] if use in shown else rng.bytes(48))
        got[i] = (divide(z - known, c) % Q * pow(weight(i, Q), -1, Q) % Q).reshape(-1).astype(object)
    return finish_play(key, got, Q, rng)


def label_play(seed, two_messages, mend):
    """A ready batch is copied. The true run accepts and shows the accept label, which opens the copy's response."""
    rng = np.random.default_rng(seed)
    key = Key(rng)
    shares, got = share(key.s1, Q, rng), {}
    for i in (1, 2, 3):
        y, label, pair = rng.integers(0, Q, (L, N)), rng.bytes(28), rng.bytes(32)
        c1 = ball(rng)
        c2 = ball(rng) if two_messages else c1
        part = lambda c: H(pair, c.tobytes()) if mend else b""
        pad = lambda c, extra: as_poly(stream(H(b"seal", c.tobytes(), label, extra), L * N, Q))
        z = lambda c: (y + mul(c, weight(i, Q) * as_poly(shares[i]) % Q) + pad(c, part(c))) % Q
        z1, z2 = z(c1) - pad(c1, part(c1)), z(c2) - pad(c2, part(c1))  # the good peer sent its part for c1 alone
        d = divide(z1 - z2, c1 - c2) if (c1 != c2).any() else None
        got[i] = (0 * y if d is None else d % Q * pow(weight(i, Q), -1, Q) % Q).reshape(-1).astype(object)
    return finish_play(key, got, Q, rng)


for seed in (1, 2):
    report("event", f"false reply in the engine, all three signers copied, seed {seed}", engine_play(seed, (1, 2, 3)))
report("event", "false reply in the engine, two signers corrupt and one copied", engine_play(1, (1,), (2, 3)))
report("control", "false reply in the engine, one good signer", engine_play(1, (1, 2)))
report("control", "true reply in the engine, two signers corrupt", engine_play(1, (), (2, 3)))
for name, play in [("exit after a repeated draw", exit_play), ("audit on another view", audit_play),
                   ("accept label on two challenges", label_play)]:
    for seed in (1, 2):
        report("event", f"{name}, seed {seed}", play(seed, True, False))
    report("control", f"{name}, no event", play(1, False, False))
    report("mend", f"{name}, mended", play(1, True, True))
report("event", "exit after a repeated draw, mended, on the peers' replayed first messages", exit_play(1, True, True, True))
report("control", "the same with a fresh draw", exit_play(1, False, True, True))
