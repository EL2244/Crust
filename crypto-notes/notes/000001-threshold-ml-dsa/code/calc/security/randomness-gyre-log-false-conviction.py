"""Gyre on a log: one false conviction of an honest dealer gives the key to f members.

Run: python3 randomness-gyre-log-false-conviction.py
Event: more than T members are listed, T dealings count, and a member whose good DEAL 1 lacks complains of the honest dealer
i. A fault makes the honest member h convict i, so h sends its help (D15 of specs/gyre-async.md). Each of the f corrupt
members gets k_h(0), which gives h's stream, and one slice of h's item. This h has a full item (D3), the hardest case.
A column holds f + 1 rows (D4), so f slices leave one unknown. Each row gives T - f values whose squares open, and i's
value is a known linear form of them. The attacker tries the signs of each row, and keeps the unknown on which all rows
agree. It also holds its points and dealings, and sees psi. Hashes and links are ideal.
Control: no help leaves. The attacker has the slices from asks (D10), and lacks the stream.
"""
from _gyre_model import *


def play(f, helped, seed):
    rng = np.random.default_rng(seed)
    key, parties, Y = Key(rng), list(range(1, 2 * f + 2)), f + 1
    corrupt, honest = parties[-f:], parties[:-f]
    i, h, columns = honest[-1], honest[1], -(-BITS // (Y * Y))
    value = {k: rng.integers(0, Q, columns * Y) for k in parties}
    a = extract(value, parties, Y)
    r = root(a * a % Q)
    c, psi, _, _ = Attempt(key, rng, nonce_from_bits((a == r).astype(np.int64))).run(b"approved")
    points = rng.integers(0, Q, (f, columns * Y))  # of i's rows, at the corrupt members
    stream = rng.integers(0, Q, columns * Y)
    item = (interpolate([0] + corrupt, [value[i], *points], h) - stream) % Q
    slice_at = lambda v, z: v.reshape(columns, Y) @ np.array([pow(z, g, Q) for g in range(Y)]) % Q
    slices = {z: slice_at(item, z) for z in corrupt}
    stream = stream if helped else rng.integers(0, Q, columns * Y)

    # h's point of a row is w0 times i's value plus a known part, so the slices give the sum of z^g times i's values.
    w = lagrange([0] + corrupt, h)
    known = (sum(x * p % Q for x, p in zip(w[1:], points)) - stream) % Q
    sums = np.array([(slices[z] - slice_at(known, z)) * pow(w[0], -1, Q) % Q for z in corrupt])
    V = np.array([[pow(z, g, Q) for g in range(1, Y)] for z in corrupt])
    back = np.stack([solve(V, unit)[0] for unit in np.eye(f, dtype=np.int64)], 1)
    offset = np.concatenate([np.zeros((1, columns), dtype=np.int64), back @ sums % Q]).T
    slope = np.append(1, -back.sum(1) % Q)  # row g of a column is offset + slope times row 0
    form = solve(np.array([[pow(k, g, Q) for g in range(Y)] for k in honest]), np.array([k == i for k in honest], dtype=np.int64))[0]
    own = extract(value, corrupt, Y).reshape(-1, Y) @ form % Q
    S = all_signs(Y)
    tried = ((r.reshape(-1, Y) * form % Q) @ S.T - own[:, None]) % Q
    unknown = (tried.reshape(columns, Y, -1) - offset[..., None]) * inverse(slope)[:, None] % Q
    guess = np.zeros((columns, Y, Y), dtype=np.int64)
    for u in range(columns):
        common = set.intersection(*map(set, unknown[u].tolist()))
        if len(common) == 1:
            guess[u] = S[(unknown[u] == common.pop()).argmax(1)] == 1
    return key_from_nonce(key, nonce_from_bits(guess.reshape(-1)), psi, c, rng)


for f in (2, 8):
    report("event", f"f = {f}, T = {2 * f + 1}, one help on an honest dealer: forgery", play(f, True, 1))
    report("control", f"f = {f}, T = {2 * f + 1}, no help", play(f, False, 1))
