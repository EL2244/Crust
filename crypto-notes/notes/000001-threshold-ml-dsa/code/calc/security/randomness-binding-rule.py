"""Binding factors: the count of uses over a field, and the rule by which the search for equal factors grows with the number of parts.

Run: python3 randomness-binding-rule.py   (about one minute on four cores)
Models: responses z = y_1 + sum_k b_k y_k + c s of an honest signer on one set of K parts (security/randomness.md, Limit B).
Part 1 takes parts that are uniform modulo q. Part 2 takes short parts and two uses. Factors and challenge come from SHAKE256
on a name of the set and a counter, which stands for the corrupt signer's choice of its own nonce, by SampleInBall or as one
of 512 monomials. A search ends at the first two choices with equal factors, at one fixed root modulo 7681 or as monomials,
and the script then tests what the two responses show. randomness-binding-birthday.py has the whole attack at K = 3.
The rule is sqrt(pi / 2) M^((K - 1) / 2) hashes for a search, with M = 7681 or 512. Control: two choices with no search.
"""
from math import pi, sqrt
from multiprocessing import Pool

from numba import njit

from _mldsa65 import *

P, STEP = 7681, 160  # bytes of the stream for one factor
ROOT = next(x for x in range(2, P) if pow(x, 256, P) == P - 1)
POWERS = np.array([pow(ROOT, e, P) for e in range(N)])
at_root = lambda a: (a % P * POWERS).sum(-1) % P


@njit
def balls(stream):
    """SampleInBall on each row of bytes."""
    out = np.zeros((len(stream), N), np.int8)
    for r in range(len(stream)):
        at = 8
        for i in range(N - TAU, N):
            while stream[r, at] > i:
                at += 1
            j, bit = stream[r, at], i - N + TAU
            at += 1
            out[r, i] = out[r, j]
            out[r, j] = 1 - 2 * (stream[r, bit >> 3] >> (bit & 7) & 1)
    return out


def factors(name, choices, parts, monomial):
    """For each choice the K - 1 factors: numbers below 512 that name monomials, or polynomials of weight 49."""
    size = (2 if monomial else STEP) * (parts - 1)
    raw = np.frombuffer(b"".join(shake256(name + int(j).to_bytes(4, "little"), size) for j in choices), np.uint8)
    if monomial:
        return raw.view("<u2").reshape(-1, parts - 1).astype(np.int64) % 512
    return balls(raw.reshape(-1, STEP)).reshape(-1, parts - 1, N)


def search(name, parts, monomial):
    """The first two choices with equal factors."""
    keys, block = np.zeros(0, np.int64), 1 << 8
    while True:
        f = factors(name, range(len(keys), len(keys) + block), parts, monomial)
        v = f if monomial else f.astype(np.int64) @ POWERS % P
        keys = np.concatenate([keys, v @ P ** np.arange(parts - 1)])
        order = np.argsort(keys, kind="stable")
        same = np.flatnonzero(keys[order][1:] == keys[order][:-1])
        if len(same):
            k = same[np.argmin(order[same + 1])]
            return order[k], order[k + 1]
        block = min(len(keys), 1 << 17)


def trial(seed, parts, monomial, searching=True):
    """The number of hashes, and whether the two responses show s, whole or at the root."""
    rng = np.random.default_rng([seed, parts, monomial])
    s, y, name = rng.integers(-ETA, ETA + 1, (L, N)), np.rint(rng.normal(0, 9000, (parts, L, N))).astype(np.int64), rng.bytes(32)
    pair, got = search(name, parts, monomial) if searching else (0, 1), []
    for j in pair:
        b = factors(name, [j], parts, monomial)[0]
        b = [(np.arange(N) == e % N) * (1 - 2 * (e // N)) for e in b] if monomial else b.astype(np.int64)
        c = sample_in_ball(shake256(name + b"c" + int(j).to_bytes(4, "little"), 48))
        got += [y[0] + sum(zmul(x, part) for x, part in zip(b, y[1:])) + zmul(c, s), c]
    z, d = got[0] - got[2], got[1] - got[3]
    return pair[1] + 1, bool((divide(z, d) == s).all() if monomial else (at_root(z) == at_root(d) * at_root(s) % P).all() and at_root(d))


def over_a_field(seed, parts, uses):
    """At each root modulo q the uses are equations in the parts and s. With more uses than parts: True if the solution is s.
    Else: True if another short key does not give the same responses with parts of its own."""
    rng = np.random.default_rng(seed)
    s, y = rng.integers(-ETA, ETA + 1, N), rng.integers(0, Q, (parts, N))
    rows = ntt([[np.arange(N) == 0] + [sample_in_ball(rng.bytes(48)) for _ in range(parts)] for _ in range(uses)])
    z = (rows * ntt(np.vstack([y, s])) % Q).sum(1) % Q
    if uses > parts:
        return bool((centre(intt(np.array([solve(rows[:, :, t], z[:, t])[0][-1] for t in range(N)]))) == s).all())
    other = ntt(rng.integers(-ETA, ETA + 1, N))
    fitted = np.array([solve(rows[:, :-1, t], z[:, t] - rows[:, -1, t] * other[t])[0] for t in range(N)]).T
    return bool(((rows * np.vstack([fitted, other]) % Q).sum(1) % Q != z).any())


if __name__ == "__main__":
    x = np.frombuffer(b"".join(shake256(bytes([j]), STEP) for j in range(50)), np.uint8).reshape(-1, STEP)
    assert all((a == sample_in_ball(bytes([j]))).all() for j, a in enumerate(balls(x)))
    for parts in (2, 3, 8):
        report("event", f"parts modulo q, K = {parts}, K + 1 uses: a polynomial of the key", all(over_a_field(s, parts, parts + 1) for s in range(3)))
        report("control", f"K = {parts}, K uses: another short polynomial is ruled out", any(over_a_field(s, parts, parts) for s in range(3)), ("yes", "no"))
    with Pool(4) as pool:
        for monomial, sizes in ((False, ((2, 400), (3, 400), (4, 24))), (True, ((2, 400), (3, 400), (4, 400), (5, 60)))):
            for parts, count in sizes:
                hashes, shown = np.array(pool.starmap(trial, [(s, parts, monomial) for s in range(count)])).T
                blind = sum(x[1] for x in pool.starmap(trial, [(s, parts, monomial, False) for s in range(count)]))
                rule, error = sqrt(pi / 2) * (512 if monomial else P) ** ((parts - 1) / 2), hashes.std() / sqrt(count)
                print(f"{'monomials' if monomial else 'weight 49'}, K = {parts}, {count} searches: a mean of {hashes.mean():.0f} +- {error:.0f} hashes, rule {rule:.0f};",
                      f"s shows {'whole' if monomial else 'at the root'} in {shown.sum()}, and with no search in {blind}", flush=True)
                assert abs(hashes.mean() - rule) < 3 * error + 2 and shown.sum() >= count - 1 and blind <= 4
