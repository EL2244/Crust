"""Helped Gyre: one resumed copy of a helper, beside the full bound of corrupt helpers, at 17 to 32 slots.

Run: python3 randomness-gyre-helped-slots.py   (about seven minutes on four cores)
Models: the play of randomness-gyre-helped-copy.py on more slots. Real: packed sharings of degree h + k - 1 over F_q,
1,292 candidates of 23 bits for each slot, the two squares of helper M under one cover, and the response
psi = xi + 8 c s1 of each slot that is used. Ideal: dealing, covers, the check, the range test (its verdict is public),
the hand-off and the challenge, which is drawn at random. No slot is void. Each play reads one group of k attempts.
The h + 1 points leave one equation modulo q in the k signs of each polynomial, with 2^k / q false solutions in the mean,
and a meeting in the middle lists all solutions. Each value of c s1 in range gives one candidate for xi, and bits 3 to 11
tell these apart. The solutions and the candidates weigh each other, since c s1 is near 0, and message passing on the
weights finds s1. From 28 slots on only bits 9 to 11 are searched. The counts of responses suffice on these seeds.
Control: h - 1 corrupt helpers, with a random value in place of the missing point.
"""
from multiprocessing import Pool

from _gyre_model import *

SLOTS, SHIFTS = 1292, np.arange(-BETA, BETA + 1)
PRIOR = np.exp(-SHIFTS ** 2 / (2 * TAU * 20 / 3))


def solutions(job):
    """For each column, all vectors of signs with signs . terms = target, as rows of bits."""
    terms, target = job
    k = len(terms)
    a, b, out = all_signs(k // 2), all_signs(k - k // 2), []
    for t, y in zip(terms.T, target):
        x, y = a @ t[:k // 2] % Q, (y - b @ t[k // 2:]) % Q
        order = np.argsort(x)
        lo, hi = np.searchsorted(x[order], y), np.searchsorted(x[order], y, "right")
        right = np.repeat(np.arange(len(y)), hi - lo)
        left = order[np.repeat(lo, hi - lo) + np.arange(len(right)) - np.repeat(np.cumsum(hi - lo) - (hi - lo), hi - lo)]
        out.append(np.hstack([a[left], b[right]]) == 1)
    return out


def view(M, h, k, corrupt, bits, key, rng, pool):
    """What the adversary holds: the solutions for each candidate and searched bit, and for each slot its picks, the
    matrix whose row n gives coefficient n of c s, and psi."""
    slots, places, n = [-s for s in range(k)], list(range(1, h + 1)), 23 * SLOTS
    co = rng.integers(0, Q, (h + k, n))
    at = lambda x: sum(co[d] * pow(x, d, Q) % Q for d in range(h + k)) % Q
    lanes = np.array([at(s) for s in slots])
    roots = root(lanes * lanes % Q)
    values = ((lanes == roots).astype(np.int64).reshape(k, SLOTS, 23) << np.arange(23)).sum(2)
    cover, move = rng.integers(0, Q, n), rng.integers(1, Q, n)
    true, twin = (at(M) ** 2 - cover) % Q, ((at(M) + move) % Q) ** 2 % Q - cover
    picks = [np.flatnonzero(v < Q)[:L * N] for v in values]
    cs = [sample_in_ball(rng.bytes(48)) for _ in slots]
    psi = [(v[p].reshape(L, N) + 8 * zmul(c, key.s1)).reshape(-1) % Q for v, p, c in zip(values, picks, cs)]
    # From here on only public values, the two messages of helper M, the move and the corrupt points are read.
    point = (twin - true - move * move) % Q * inverse(2 * move) % Q
    known = [at(x) if x <= corrupt else rng.integers(0, Q, n) for x in places]
    w = lagrange(slots + places, M)
    target = (point - sum(a * v % Q for a, v in zip(w[k:], known))) % Q
    terms = roots * np.array(w[:k])[:, None] % Q
    columns = [[23 * j + i for i in bits] for j in range(SLOTS)]
    return pool.map(solutions, [(terms[:, c], target[c]) for c in columns], 16), picks, [zmul(c, np.eye(N, dtype=np.int64)).T for c in cs], psi


def weigh(job):
    """For one candidate: the weight of each value of c s1 in each slot that is used, by three turns over the bits."""
    found, xi, seen, bits = job
    ones, belief = [xi >> i & 1 == 1 for i in bits], np.full((len(bits), len(xi)), 0.5)
    factor = lambda r: np.where(ones[r], belief[r][:, None], 1 - belief[r][:, None])
    for r in 3 * list(reversed(range(len(bits)))):
        signs = found[r][:, :len(xi)]
        if len(signs):
            odds = PRIOR * np.prod([factor(x) for x in range(len(bits)) if x != r], 0)
            one = np.where(seen, (odds * ones[r]).sum(1) / odds.sum(1), 0.5).clip(1e-12, 1 - 1e-12)
            score = np.where(signs, np.log(one), np.log(1 - one))
            score = score.sum(1)[:, None] - score
            weight = np.exp(score - score.max(0))
            belief[r] = ((weight * signs).sum(0) / weight.sum(0)).clip(1e-12, 1 - 1e-12)
    return np.log(np.prod([factor(r) for r in range(len(bits))], 0) + 1e-300)


def passing(job):
    """The likeliest s on [-4, 4], given log weights on the values of each row of a s, by damped message passing."""
    a, weights = job
    values = np.arange(-ETA, ETA + 1.0)
    mean, spread, pull = np.zeros(N), np.full(N, 20 / 3), np.zeros(len(a))
    for _ in range(100):
        v = a * a @ spread + 0.3
        at = a @ mean - v * pull
        e = weights - (SHIFTS - at[:, None]) ** 2 / (2 * v[:, None])
        e = np.exp(e - e.max(1)[:, None])
        e /= e.sum(1)[:, None]
        pull = (pull + (e @ SHIFTS - at) / v) / 2
        firm = (a * a).T @ ((1 - (e @ SHIFTS ** 2 - (e @ SHIFTS) ** 2) / v) / v).clip(0) + 1e-9
        square = (values - (mean + a.T @ pull / firm)[:, None]) ** 2 * firm[:, None] / 2
        odds = np.exp(square.min(1)[:, None] - square)
        odds /= odds.sum(1)[:, None]
        mean, spread = (mean + odds @ values) / 2, (spread + odds @ values ** 2 - (odds @ values) ** 2) / 2
    return values[odds.argmax(1)].astype(np.int64)


def play(M, h, k, corrupt, use, seed, pool):
    """True if the responses of the first use slots give s1 and a forgery."""
    rng = np.random.default_rng(seed)
    key, bits = Key(rng), range(3 if k < 28 else 9, 12)
    found, picks, cs, psi = view(M, h, k, corrupt, bits, key, rng, pool)
    xi, seen = np.zeros((SLOTS, use, len(SHIFTS)), dtype=np.int64), np.zeros((SLOTS, use), dtype=bool)
    for s in range(use):
        xi[picks[s], s], seen[picks[s], s] = (psi[s][:, None] - 8 * SHIFTS) % Q, True
    weights = np.array(pool.map(weigh, [(found[j], xi[j], seen[j], bits) for j in range(SLOTS)], 16))
    rows = lambda p: np.concatenate([weights[picks[s][p * N:(p + 1) * N], s] for s in range(use)])
    s1 = np.array(pool.map(passing, [(np.concatenate(cs[:use]).astype(float), rows(p)) for p in range(L)], 1))
    return bool((s1 == key.s1).all()) and forges(key.pk, s1, rng)


if __name__ == "__main__":
    with Pool(4) as pool:
        for M, h, k, use, seeds, control in [
                (100, 33, 17, 1, (1, 2), 17), (81, 20, 21, 2, (1, 2), 0), (128, 42, 22, 3, (1, 2), 0), (89, 22, 23, 3, (1, 2), 0),
                (101, 25, 26, 16, (1,), 0), (128, 32, 32, 32, (1,), 32)]:
            for seed in seeds:
                report("event", f"{M} helpers, {h} corrupt, {k} slots, responses of {use}, seed {seed}", play(M, h, k, h, use, seed, pool))
            if control:
                report("control", f"{M} helpers, {h - 1} corrupt, {k} slots, responses of {control}", play(M, h, k, h - 1, control, 1, pool))
