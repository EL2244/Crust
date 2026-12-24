#!/usr/bin/env python3
"""Gyre on a log: one false frame in the name of an honest member, beside f corrupt members, gives the key (specs/gyre-async.md, section 8.1, item 1).

Run: python3 adaptive-gyre-log-false-frame.py   (about two minutes)

N = 3f + 1 members run step 12 and the first delay of step 13 of one attempt, by rules O2, O1 and R9 of that file, on points of degree f. Frames of step 12 toward the member under attack carry
a tag under the key of their link. Real: the sizes of ML-DSA-65, the packed digits, the challenge and OpenSSL's verifier. Ideal: the prepared attempt of _gyre_model.py with its widths of masks,
the gate (R8) and the logs. Decoding tests one random combination of the coordinates, and the test on the last packed value is left out.
The adversary is the network and holds f members. In the event it also gets one valid tag of one honest link, on a body of its choice.
"""
from multiprocessing import get_context

from _gyre_model import *
from _adaptive_plays import H, at, read, report, the_key


def decode(points, f, rng):
    """Rule R9: the value at 0 of polynomials of degree f on which 2f + 1 senders lie, or None."""
    weights = rng.integers(0, Q, len(next(iter(points.values()))))
    short = {j: (v * weights % Q).sum() % Q for j, v in points.items()}
    for _ in range(4000 * (len(points) > 2 * f)):
        base = [int(j) for j in rng.choice(list(points), f + 1, replace=False)]
        if sum(read({j: short[j] for j in base}, l) == short[l] for l in points) > 2 * f:
            return read({j: points[j] for j in base})


def columns(f, *parts):
    """The polynomials in parts, as one list of values that is filled with zeros and cut into columns of f + 1. Leading axes stay."""
    flat = np.concatenate([p.reshape(*p.shape[:-2], -1) for p in parts], -1) % Q
    return np.pad(flat, [(0, 0)] * (flat.ndim - 1) + [(0, -flat.shape[-1] % (f + 1))]).reshape(*flat.shape[:-1], -1, f + 1)


def play(f, forged, lying, seed):
    rng = np.random.default_rng(seed)
    key, members = Key(rng), list(range(1, 3 * f + 2))
    corrupt, h, g, a = members[:f], f + 1, f + 2, Attempt(key, rng)

    def share(v):
        poly = np.concatenate([[v % Q], rng.integers(0, Q, (f,) + v.shape)])
        return {j: at(poly, j) for j in members}

    opened = rng.integers(0, 16, K * N)      # the opened D modulo 16
    digits = np.append((a.w1.reshape(-1) + opened - 1) % 16, [0] * 4).reshape(-1, 5)
    S, X1, X2, E = share(key.s1), share(a.xi), share(a.x), share(digits @ 16 ** np.arange(5))
    link = {j: rng.bytes(32) for j in members}      # the keys of the links toward h
    frame = lambda j, body: (j, body, H(link[j], j, h, body))

    def challenge_from(values):
        w1 = ((values[:, None] >> 4 * np.arange(5)) % 16).reshape(-1)[:K * N] + 1 - opened
        return challenge(message_hash(key.pk, b"approved"), w1.reshape(K, N) % 16)[1] if values.max() < 16 ** 5 else None

    # Step 12. The corrupt members see the points first. The false polynomial meets the true one at h and at f - 1 more honest members, and moves one digit.
    true = read({j: E[j] for j in members[f:2 * f + 1]})
    meet = [h] + members[f + 2:2 * f + 1]
    false = {0: true + np.eye(1, len(true), dtype=np.int64)[0] * (1 if true[0] % 16 < 15 else -1)} | {j: E[j] for j in meet}
    first = [frame(j, read(false, j) if j in corrupt[:lying] else E[j]) for j in corrupt] + [frame(j, E[j]) for j in meet]
    first.append(frame(g, read(false, g)) if forged else (g, read(false, g), bytes(64)))
    taken, dropped, value = {}, 0, None
    for j, body, tag in first + [frame(j, E[j]) for j in members[f:]]:      # the frames that were held back come last
        if tag != H(link[j], j, h, body):
            dropped += 1
        elif j not in taken and value is None:
            taken[j] = body
            value = decode(taken, f, rng)
    c, used, guess = challenge_from(true), challenge_from(value), challenge_from(false[0])

    # Step 13. Each member sends each member k its point of the sum of k^g v_g over each column.
    V = np.array([[pow(k, e, Q) for e in range(f + 1)] for k in corrupt])
    sent = lambda j, ch: columns(f, X1[j] + 8 * mul(ch, S[j]), X2[j] - 16 * mul(ch, key.t - apply(key.A, S[j]))) @ V.T % Q
    error = (sent(h, used) - read({j: sent(j, c) for j in corrupt + [g]}, h)) % Q
    unit, d = np.eye(L * N, dtype=np.int64).reshape(-1, L, N), guess - c
    images = np.concatenate([apply(key.A, part) for part in np.split(unit, 20)])
    M = (columns(f, 8 * mul(d, unit), 16 * mul(d, images)) @ V.T % Q).reshape(L * N, -1).T
    y = (error - columns(f, 0 * key.s1, -16 * mul(d, key.t)) @ V.T % Q).ravel() % Q
    rows = np.sort(rng.permutation(len(y))[:L * N + 40])      # 1,320 of the 2,816 f / (f + 1) equations
    point, _ = solve(M[rows], y[rows])
    return f"frames dropped at the tag {dropped}, challenge of the member {'true' if (used == c).all() else 'false'}", the_key(key, read({j: S[j].reshape(-1) for j in corrupt} | {h: point}))


if __name__ == "__main__":
    rows = [(kind, text, f, forged, f - fewer) for f in (1, 8) for kind, text, forged, fewer in (
        ("event", "one false frame and f false points", True, 0), ("control", "the false frame has no valid tag", False, 0), ("control", "one false frame and f - 1 false points", True, 1))]
    with get_context("fork").Pool(4) as pool:
        for (kind, text, f, *_), (seen, won) in zip(rows, pool.starmap(play, [(f, forged, lying, 1) for _, _, f, forged, lying in rows], 1)):
            report(kind, f"f = {f}: {text}; {seen}", int(won), 1)
