"""Gyre on a log: copies of one process whose salts read fresh bytes prove again under the same masks.

Run: python3 randomness-gyre-log-salt-copies.py
Dropped: the rule of M1 in specs/gyre-async.md that a salt reads the member's point of iota. Here it reads bytes that each
process draws at its join. Member j runs box M on a step of squares (M1, M2, P1) at the true q, with K of degree 12 and
SHAKE256 for the hash. T + 1 members are listed, and the network keeps j's dealings back, so none counts and D13 silences
no copy. The copies hold the same points, zeros and masks. The attacker holds f members with their points,
and sees the opened squares and the proof of each copy. Dealings and links are ideal.
Two proofs differ in their challenges, so the difference of U_0, and of g_k(0) and g_k(2), holds no mask. A claim has the
index (g, column), so round k of the proof cuts on bit k of g. The values then fall in blocks, each with 12 equations for a
further copy. At f = 8 they are g = 0 from U_0, g = 8 from g_1(2) - g_1(0), g = 1 to 3 from g_2(0) and g = 4 to 7 from g_1(0).
This count suffices and is no lower bound, since each unknown is only a sign. All bits of an attempt give the key, as in
randomness-gyre-known-dealer.py.
Control: the same copies under the rule send one proof.
"""
from math import ceil, log2

from _gyre_model import *

E = 12


def times(a, b):
    """The product in K = F_q[X]/(X^12 - 10), along the last axis."""
    wide = np.zeros(np.broadcast_shapes(a.shape, b.shape)[:-1] + (2 * E,), dtype=np.int64)
    for i in range(E):
        wide[..., i:i + E] += a[..., i:i + 1] * b % Q
    return (wide[..., :E] + 10 * wide[..., E:]) % Q


def call(count, *inputs):
    """A digest and count challenges in K."""
    out = shake256(b"".join(x if isinstance(x, bytes) else np.asarray(x, dtype=np.int64).tobytes() for x in inputs), 64 + 4 * E * count + 90)
    b = np.frombuffer(out[64:64 + (len(out) - 64) // 3 * 3], dtype=np.uint8).astype(np.int64)
    v = b[0::3] | b[1::3] << 8 | (b[2::3] & 127) << 16
    return out[:64], v[v < Q][:E * count].reshape(count, E)


def over_bits(challenges):
    """For each index, the product of the challenges over its one bits, first bit highest."""
    out = np.eye(E, dtype=np.int64)[:1]
    for x in challenges[::-1]:
        out = np.concatenate([out, times(out, x)])
    return out


def weights(digests, columns, bits, U):
    """Calls 0 and 1 of the chain, which anyone can make from a proof: the weights of columns and of g."""
    state, x = call(bits[1] + 1, digests)
    w = times(over_bits(x[:-1])[:columns], x[-1])
    U = U(w)
    state, x = call(bits[0], state, U)
    return state, w, U, over_bits(x)


def prove(a, v, phi, masks, kings, secret, bits):
    """a holds j's points of the values and v those of the products with their zeros, by g and column."""
    digests = b""
    for k in kings:
        powers = np.array([pow(k, g, Q) for g in range(len(v))])
        vector = np.append(powers @ v % Q, powers @ phi % Q).tobytes()
        digests += shake256(vector + shake256(secret + bytes([k]) + vector, 32), 64)
    state, w, U, upsilon = weights(digests, a.shape[1], bits, lambda w: (phi + v @ w % Q) % Q)
    G = np.zeros((1 << bits[0], 1 << bits[1], E), dtype=np.int64)
    G[:len(a), :a.shape[1], 0] = a
    F = G.copy()
    F[:len(a), :a.shape[1]] = times(upsilon[:len(a), None], w[None]) * a[..., None] % Q
    F, G, shown = F.reshape(-1, E), G.reshape(-1, E), []
    for k in range(sum(bits)):
        h = len(F) // 2
        at = lambda z: times((F[:h] + z * (F[h:] - F[:h])) % Q, (G[:h] + z * (G[h:] - G[:h])) % Q).sum(0)
        shown.append(((at(0) - masks[2 * k]) % Q, (at(2) - masks[2 * k + 1]) % Q))
        state, r = call(1, state, *shown[-1])
        F, G = (F[:h] + times(F[h:] - F[:h], r[0])) % Q, (G[:h] + times(G[h:] - G[:h], r[0])) % Q
    return digests, U, shown


def read(proofs, f, columns, bits):
    """The squares of j's points, from the differences of these proofs. f is a power of two, so that the top half of g
    holds f alone. None if the equations do not suffice."""
    one, half, rows = np.eye(E, dtype=np.int64)[0], 1 << bits[0] - 1, []
    for digests, U, shown in proofs:
        state, w, _, upsilon = weights(digests, columns, bits, lambda w: U)
        r = []
        for pair in shown[:bits[0]]:
            state, x = call(1, state, *pair)
            r.append(x[0])
        rows.append((w, upsilon, r, U, shown))

    def block(coefficients, value):
        """Solves the sum of coefficients times unknowns = value + a mask that all proofs share."""
        M = np.concatenate([(coefficients(p) - coefficients(rows[0])).T for p in rows[1:]])
        return solve(M, np.concatenate([value(p) - value(rows[0]) for p in rows[1:]]))[0] if len(M) >= M.shape[1] else None

    known = {(0, 0): block(lambda p: p[0], lambda p: p[3][0])}
    # g_1(2) - g_1(0) = 4 F_f G_f - 2 F_f G_0 - 2 F_0 G_f
    top = block(lambda p: np.concatenate([4 * times(p[1][f], p[0]), -2 * times(p[1][f] + p[1][0], p[0])]) % Q, lambda p: p[4][0][1] - p[4][0][0])
    if known[0, 0] is None or top is None:
        return None
    known[f, f], known[0, f] = top[:columns], top[columns:]
    for k in (1, 0):  # g(0) of round k + 1 sums over the g whose bit k + 1 is zero, after k folds
        size = half >> k

        def fold(p, g):
            """The weight that k folds leave on g."""
            out = one
            for t in range(k):
                out = times(out, p[2][t] if g >> bits[0] - 1 - t & 1 else (one - p[2][t]) % Q)
            return out

        def term(p, g, h):
            """The coefficient of a_g a_h in g(0), by column."""
            both = times(fold(p, g), fold(p, h))
            return times(times(both, p[1][g] if g == h else p[1][g] + p[1][h]), p[0])

        met = lambda g, h: g % (2 * size) == h % (2 * size) < size
        new = [g for g in range(f + 1) if met(g, g) and (g, g) not in known]
        if new:
            rest = lambda p: sum(known[g, h] @ term(p, g, h) % Q for g, h in known if met(g, h))
            got = block(lambda p: np.concatenate([term(p, g, g) for g in new]), lambda p: p[4][k][0] - rest(p))
            if got is None:
                return None
            known.update({(g, g): got[n * columns:(n + 1) * columns] for n, g in enumerate(new)})
    return np.array([known[g, g] for g in range(f + 1)])


def play(f, columns, copies, fresh, seed):
    """The count of bits that the attacker reads rightly."""
    rng = np.random.default_rng(seed)
    members, j = list(range(1, 2 * f + 3)), 1
    corrupt, bits = members[-f:], (f.bit_length(), (columns - 1).bit_length())
    co = rng.integers(0, Q, (f + 1, f + 1, columns))
    point = {x: sum(pow(x, d, Q) * co[d] % Q for d in range(f + 1)) % Q for x in [0, j] + corrupt}
    zeros, phi, masks = rng.integers(0, Q, (f + 1, columns)), rng.integers(0, Q, (f + 1, E)), rng.integers(0, Q, (2 * sum(bits), E))
    zeros[0] = 0
    disk, iota = rng.bytes(64), rng.integers(0, Q, E).tobytes()
    v = (point[j] * point[j] + zeros) % Q
    proofs = [prove(point[j], v, phi, masks, members, disk + (rng.bytes(64) if fresh else iota), bits) for _ in range(copies)]
    r = root(point[0] * point[0] % Q)

    squares, w = read(proofs, f, columns, bits), lagrange([0] + corrupt, j)
    if squares is None:
        return 0
    plus = (sum(w[n + 1] * point[x] % Q for n, x in enumerate(corrupt)) + w[0] * r) % Q
    return int(((plus * plus % Q == squares) == (point[0] == r)).sum())


rule = lambda f, columns: 1 + ceil(max(2, f // 2) * columns / E)
for f, columns in ((2, 48), (2, 24), (8, 6), (8, 12)):
    n, values = rule(f, columns), (f + 1) * columns
    report("event", f"f = {f}, {values} values, {n} processes on fresh salts: all bits", play(f, columns, n, True, 1) == values)
    report("mend", f"f = {f}, {values} values, {n} processes under the rule", play(f, columns, n, False, 1) == values)
for attempts in (15, 17):
    count = rule(8, -(-86088 * attempts // 9))
    print(f"scaled by 1 + max(2, f/2) C / 12 for C columns, step 1 at f = 8 and {attempts} attempts: {count} = 2^{log2(count):.1f} processes suffice")
