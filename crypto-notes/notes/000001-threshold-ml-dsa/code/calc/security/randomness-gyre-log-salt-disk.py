"""Gyre on a log: if salts read the disk alone, f members and one disk that is read later give the key.

Run: python3 randomness-gyre-log-salt-disk.py
Dropped: the rule of M1 in specs/gyre-async.md that a salt reads the member's point of iota. Sizes are those of 17 of 25
with f = 8 and 17 attempts a session, all spent. The f corrupt members force box M at step 10 (K9), and keep their points,
the vectors that an honest member j sent them, its U_g and the hash of its vector for an honest king. Later they read j's
storage seed, which opens a ninth share of a sharing of degree f + a = 16. Step 10 multiplies two bits of the comparison of R with its cell (group 22 in A.6 of specs/gyre.md), and
R = psi' + 16 c s2 - D, so these bits are public except near a boundary. Part 1 searches the vector against its hash. Part 2
takes the true bits at the first value of each column, as if each such search had ended, and fits s2 to the bounds that
they set. Its count of sessions suffices and is no lower bound.
Dealings, links and the rest of the proof are ideal, and uniform values stand for the weights of columns.
Controls: a salt that reads the point of iota, and bits that carry no secret.
"""
import heapq

from _gyre_model import *

F, ATTEMPTS, E = 8, 17, 12
FIRST = np.arange(0, K * N * ATTEMPTS, F + 1)  # the places of v_0
SHIFTS = np.arange(-BETA, BETA + 1)


def factors(R, D):
    """The two factors of group 22, as 2 x + y."""
    cell = Q - D >> 8
    return 2 * (R >> 19 == cell >> 11) + (R >> 8 & 2047 >= cell & 2047)


def challenges(rng):
    return [sample_in_ball(rng.bytes(48)) for _ in range(ATTEMPTS)]


def search(seed, ruled, most):
    """The entropy of the factors in bits, and the count of guesses until the hash fits and all are right, or None."""
    rng = np.random.default_rng(seed)
    key, corrupt, j, king = Key(rng), list(range(1, F + 1)), 12, 20
    shift = np.concatenate([zmul(c, key.s2).reshape(-1) for c in challenges(rng)])[FIRST]
    x, R, l = rng.integers(0, Q, (3, len(FIRST)))
    D, psi = (x - R) % Q, (x - 16 * shift) % Q
    true = factors(R, D)
    opened = ((true >> 1) * (true & 1) - l) % Q
    points = rng.integers(0, Q, (3, F, len(FIRST)))  # of the two factors and of l, at the corrupt members
    at_j = lambda value, k: interpolate([0] + corrupt, [value, *points[k]], j)
    v0 = lambda z: (at_j(z >> 1, 0) * at_j(z & 1, 1) - at_j(((z >> 1) * (z & 1) - opened) % Q, 2)) % Q
    v = np.array([v0(true), *rng.integers(0, Q, (F, len(FIRST)))])  # the zeros make v_g uniform at j for g > 0
    phi, w = rng.integers(0, Q, (F + 1, E)), rng.integers(0, Q, (len(FIRST), E))
    weighed = lambda a: (a[..., None] * w % Q).sum(-2) % Q
    mix = lambda a, k: sum(pow(k, g, Q) * a[g] % Q for g in range(F + 1)) % Q
    U, disk, iota = (phi + weighed(v)) % Q, rng.bytes(64), rng.integers(0, Q, E).tobytes()
    digest = lambda vector, point: shake256(vector.tobytes() + shake256(disk + point + vector.tobytes(), 32), 64)
    shown = digest(np.append(mix(v, king), mix(phi, king)), iota if ruled else b"")
    seen = [mix(v, k) for k in corrupt]

    # A column of the king's vector is a polynomial in k with the value v_0 at 0, and M3 gives the last value.
    chance = np.exp(-SHIFTS ** 2 / (2 * TAU * 20 / 3))
    cases = factors((psi[:, None] + 16 * SHIFTS - D[:, None]) % Q, D[:, None])
    p = np.stack([(cases == z) @ chance for z in range(4)], 1) / chance.sum()
    best, entropy = p.argmax(1), -(p[p > 0] * np.log2(p[p > 0])).sum()
    others = sorted((np.log(p[u, best[u]] / p[u, z]), u, z) for u, z in zip(*np.nonzero(p > 1e-7)) if z != best[u])
    queue, tries = [(0.0, ())], 0
    while queue and tries < most:
        cost, picked = heapq.heappop(queue)
        guess, tries = best.copy(), tries + 1
        for k in picked:
            guess[others[k][1]] = others[k][2]
        columns = interpolate([0] + corrupt, [v0(guess), *seen], king)
        if digest(np.append(columns, (mix(U, king) - weighed(columns)) % Q), b"") == shown:
            return entropy, tries if (guess == true).all() else None
        last = picked[-1] if picked else -1
        if last + 1 < len(others):
            heapq.heappush(queue, (cost + others[last + 1][0], picked + (last + 1,)))
            if picked:
                heapq.heappush(queue, (cost - others[last][0] + others[last + 1][0], picked[:-1] + (last + 1,)))
    return entropy, None


def bounds(key, rng, blind, out):
    """One session: each uncertain column bounds a coefficient of c s2 from one side or both."""
    cs, near = challenges(rng), np.arange(-120, 121)
    psi, D = rng.integers(0, Q, (2, len(FIRST)))  # psi' and D are uniform whatever the key
    cases = factors((psi[:, None] + 16 * near - D[:, None]) % Q, D[:, None])
    for u in np.flatnonzero((cases != cases[:, :1]).any(1)):
        attempt, element, i = FIRST[u] // (K * N), FIRST[u] // N % K, FIRST[u] % N
        row = np.where(np.arange(N) <= i, 1, -1) * cs[attempt][(i - np.arange(N)) % N]
        shift = int(rng.normal(0, 18)) if blind else int(row @ key.s2[element])
        edges = near[1:][cases[u, 1:] != cases[u, :-1]] - 0.5
        same = [z for z in range(len(edges) + 1) if cases[u, [0, *(edges + 120.5).astype(int)][z]] == cases[u, shift + 120]]
        if len(same) == 1:  # the factors fix the range between two edges
            out[element] += [(row, edges[same[0] - 1], 1)] * (same[0] > 0) + [(row, edges[same[0] % len(edges)], -1)] * (same[0] < len(edges))


def fit(found):
    """A logistic fit with rising slope, then steps of one that lower the sum of the breaches."""
    A, t, y = (np.array(x, dtype=float) for x in zip(*[b for b in found if abs(b[1]) < 70]))
    s = np.zeros(N)
    for slope, pull in ((0.08, 0.15), (0.15, 0.1), (0.3, 0.05), (0.6, 0.03), (1.2, 0.02), (2.5, 0.02)):
        loss = lambda v: np.logaddexp(0, -slope * y * (A @ v - t)).sum() + pull * v @ v / 2
        for _ in range(10):
            p = 1 / (1 + np.exp(np.clip(slope * y * (A @ s - t), -40, 40)))
            step = np.linalg.solve((A * (slope * slope * p * (1 - p))[:, None]).T @ A + pull * np.eye(N), pull * s - A.T @ (slope * y * p))
            size = next((2.0 ** -k for k in range(14) if loss(s - 2.0 ** -k * step) <= loss(s)), 0)
            s = s - size * step
    r = np.clip(np.rint(s), -ETA, ETA)
    for _ in range(40):
        breach = lambda k, e: np.maximum(0, -y * (A @ r - t + A[:, k] * e)).sum()
        moves = [(breach(k, e), k, e) for k in np.argsort(-np.abs(s - r))[:80] for e in (-1, 1) if abs(r[k] + e) <= ETA]
        if min(moves)[0] >= breach(0, 0):
            break
        r[min(moves)[1]] += min(moves)[2]
    return r.astype(np.int64)


def signs(key, s2, rng):
    """Five right elements of s2 give s1 from t = A s1 + s2."""
    rest = ntt(key.t - s2)
    for out in range(K):
        rows = [r for r in range(K) if r != out]
        s1 = centre(intt(np.stack([solve(key.A[rows, :, n], rest[rows, n])[0] for n in range(N)], 1)))
        if np.abs(s1).max() <= ETA:
            return forges(key.pk, s1, rng)
    return False


for seed in range(1, 6):
    entropy, tries = search(seed, False, 1 << 16)
    report("event", f"salt on the disk alone, session {seed}: {entropy:.0f} unknown bits, all {len(FIRST)} pairs of factors after {tries} guesses", tries)
report("mend", "salt on the point of iota, 2,000 guesses", search(1, True, 2000)[1])
for seed, blind in ((7, False), (8, False), (7, True)):
    rng = np.random.default_rng(seed)
    key, found = Key(rng), [[] for _ in range(K)]
    for _ in range(4000):
        bounds(key, rng, blind, found)
    s2 = np.array([fit(x) for x in found])
    right = [int(x) for x in (s2 == key.s2).sum(1)]
    report("control" if blind else "event",
           f"4,000 sessions{', bits with no secret' * blind}: right of 256 in each element of s2 {right}: forgery", signs(key, s2, rng))
