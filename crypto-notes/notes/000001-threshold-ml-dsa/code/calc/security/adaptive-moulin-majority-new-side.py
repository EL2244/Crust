#!/usr/bin/env python3
"""The second choice in a resharing of majority Moulin, among the new parties (security/adaptive-attacks-majority.md, section 2).

Run:  python3 adaptive-moulin-majority-new-side.py      (about seven minutes, 2 GB)

As in that section, coin and blinds lie in the field of degree 4. The coordinator returns one false value, d + delta at place M,
and adds errors to forwarded entries of both deals. Then Agree holds if delta gamma(H)^M equals the shift of the new blind,
up to sign, where H are the old parties and J the new parties that stay honest. If M divides P^2 + 1, each nonzero shift in
the subfield of P^2 elements has M roots, and for shifts in F_P it is enough that M divides (P + 1)(P^2 + 1).

Part 1 plays steps 2 to 7 of Algorithm 14 over a prime p = 157 that stands for P, with f = 8, 17 old parties and 495 stored values.
It leaves out pads (errors add through them), tags (a party that falls may change its own entries and no others) and the
run modulo q, in which nobody lies. The adversary reads the listed values and its own errors. A run passes if all tests
pass and the shares stored by J give a false value. The expected count of good pairs (H, J) is exact. The expected rate
takes the coins of the sets H as independent. Part 2 searches for sets J at the true prime.
Part 3 counts at true sizes. It takes distinct sets to give distinct coins and shifts. No search for H is run there,
and no toy plays degree 8 or two coins.
"""
import itertools
from functools import lru_cache
from math import comb, exp, log2, sqrt

import numpy as np
from _index_products import P, q, search, shift

p, ROOT, f, m, LENGTH, M, DELTA, RUNS = 157, 5, 8, 17, 495, 493, 3, 1000
assert pow(ROOT, (p - 1) // 2, p) == p - 1 and p % 4 == 1 and (p * p + 1) % M == 0 and LENGTH % (m - f) == 0
rng = np.random.default_rng(1)
OLD, WIDTH, PLACE = list(range(1, m + 1)), m - f, p ** np.arange(4)


def weights(points, x):
    """Lagrange weights of the points at x."""
    out = []
    for a in points:
        top = bottom = 1
        for b in points:
            if b != a:
                top, bottom = top * (x - b), bottom * (a - b)
        out.append(top * pow(bottom, -1, p) % p)
    return out


@lru_cache(None)
def spread(points, at):
    return np.array([weights(points, x) for x in at])


def mul(a, b):
    """Product in F_p[Z]/(Z^4 - ROOT), on the last axis."""
    out = [0] * 4
    for i in range(4):
        for j in range(4):
            out[(i + j) % 4] = out[(i + j) % 4] + a[..., i] * b[..., j] * (ROOT if i + j > 3 else 1)
    return np.stack(out, -1) % p


def powers(x, count):
    """x^1, ..., x^count."""
    out = x[None]
    while len(out) < count:
        out = np.concatenate([out, mul(out, out[-1])])
    return out[:count]


def power(x, e):
    out = np.zeros_like(x)
    out[..., 0] = 1
    while e:
        out, x, e = (mul(out, x) if e & 1 else out), mul(x, x), e >> 1
    return out


def fit(points, values, degree):
    """The value at 0 if the rows of values lie on one polynomial of this degree, else None."""
    due = spread(tuple(points[:degree + 1]), (0, *points[degree + 1:])) @ values[:degree + 1] % p
    return due[0] if (due[1:] == values[degree + 1:] % p).all() else None


def entries(forwarded, first, want, free):
    """Errors on forwarded entries that move outputs first, first + 1, ... of one dealing by want. The last entries take free."""
    used, rest = forwarded[:len(want)], dict(zip(forwarded[len(want):], free))
    assert len(used) == len(want)
    rows = [[pow(i, h, p) for i in used] + [(int(w) - sum(pow(i, h, p) * e for i, e in rest.items())) % p] for h, w in enumerate(want, first)]
    for c in range(len(rows)):
        k = next(r for r in range(c, len(rows)) if rows[r][c])
        rows[c], rows[k] = rows[k], rows[c]
        rows[c] = [v * pow(rows[c][c], -1, p) % p for v in rows[c]]
        rows = [r if n == c else [(v - r[c] * w) % p for v, w in zip(r, rows[c])] for n, r in enumerate(rows)]
    return rest | {i: r[-1] for i, r in zip(used, rows)}


class Deal:
    """Algorithm 1 from all old parties. lies(j, dealers) gives errors on the entries of the last dealing that are forwarded to j."""

    def __init__(self, receivers, degree, count, own, lies=None):
        self.shape, self.count = (m, -(-count // WIDTH), degree + 1), count
        seeded = [tuple(receivers[(d + 1 + t) % len(receivers)] for t in range(degree + 1)) for d in range(m)]
        self.spread = np.array([spread(s, (0, *receivers)) for s in seeded])
        self.errors = np.zeros((m, len(receivers)), dtype=np.int64)
        for j in receivers if lies else []:
            for i, e in lies(j, [i for i in OLD if j not in seeded[i - 1] and not (own and i == j)]).items():
                self.errors[i - 1, j - 1] = e
        self.extract = np.array([[pow(i, h, p) for i in OLD] for h in range(WIDTH)])

    def run(self):
        """The shares of each receiver, and the sum of the dealers' parts of each secret."""
        points = np.einsum("ixt,igt->igx", self.spread, rng.integers(0, p, self.shape)) % p
        points[:, -1, 1:] += self.errors
        values = np.einsum("hi,igx->xgh", self.extract, points).reshape(points.shape[2], -1)[:, :self.count] % p
        return values[1:], values[0]


# All coins whose power M lies in the subfield spanned by 1 and Z^2, with the two coordinates of delta gamma^M.
low = np.array([(a, 0, b, 0) for a in range(p) for b in range(p)][1:])
order = M * (p * p - 1)
base = next(g for g in (power(rng.integers(0, p, 4), (p**4 - 1) // order) for _ in range(99))
            if all((power(g, order // r) != [1, 0, 0, 0]).any() for r in (2, 3, 13, 79, 17, 29)))
low_m, codes, values = power(low, M), [], []
for z in powers(base, M):
    codes.append((mul(low, z) @ PLACE).astype(np.int32))
    v = mul(low_m, power(z, M)) * DELTA % p
    values.append((v[:, 0] + p * v[:, 2]).astype(np.int32))
codes, values = np.concatenate(codes), np.concatenate(values)
by_code = np.argsort(codes)
codes, values = codes[by_code], values[by_code]
assert (np.diff(codes) > 0).all() and (np.bincount(values)[1:] == M).all()

# Old side: each party has f - 1 = 7 forwarded entries. Three take random errors, and four keep the blind clean.
first_deal = {True: Deal(OLD, f, 8, True, lambda j, by: entries(by, 4, [0] * 4, rng.integers(0, p, 3).tolist())), False: Deal(OLD, f, 8, True)}
coin_errors = (first_deal[True].extract[:4] @ first_deal[True].errors % p).T
SETS = np.array(list(itertools.combinations(OLD, f + 1)))
AT_ZERO = np.array([weights(H, 0) for H in SETS.tolist()])
MOVES = np.einsum("hk,hkc->hc", AT_ZERO, coin_errors[SETS - 1]) % p
COINS = len(np.unique(MOVES @ PLACE))
L = np.array(weights(OLD, 0))
key = rng.integers(0, p, (f + 1, LENGTH))
stored = np.array([[pow(i, h, p) for h in range(f + 1)] for i in OLD]) @ key % p
UNMOVED = np.array(weights(OLD[:f + 1], 0))


def move(points, listed, keep, degree):
    """The parties outside keep fall, and put their entries on the polynomial of the others."""
    fall, base = tuple(x for x in points if x not in keep), tuple(keep[:degree + 1])
    assert len(fall) <= degree
    listed[np.array(fall) - 1] = spread(base, fall) @ listed[np.array(base) - 1] % p


def side(n, degree, want):
    """The sets of n - degree new parties whose errors fit, each with its shift of the blind as a + p b."""
    out = []
    for J in itertools.combinations(range(1, n + 1), n - degree):
        by = fit(list(J), want[np.array(J) - 1], degree)
        if by is not None:
            assert by[1] == by[3] == 0
            out.append((J, int(by[0] + p * by[2])))
    return out


def play(n, degree, want, mode, runs):
    new, lie = list(range(1, n + 1)), mode != "honest"
    second_deal = Deal(new, degree, LENGTH + 4, False, None if want is None else lambda j, by: entries(by, 0, want[j - 1], []))
    fits = [(tuple(new[:n - degree]), 0)] if want is None else side(n, degree, want)
    lone = 7 if want is None and lie else 0     # with no errors on the new side, d_b takes a false constant
    due = np.array([(-(s % p) - lone) % p + p * (-(s // p) % p) for _, s in fits])
    live = due > 0
    if mode == "static":                        # both sets are fixed before the run
        live[np.flatnonzero(live)[1:]] = False
    times = np.bincount(due[live], minlength=p * p)
    which = {int(v): J for v, (J, _), ok in zip(due, fits, live) if ok}
    passes, pairs = 0, []
    for _ in range(runs):
        (a, _), (b, parts) = first_deal[lie].run(), second_deal.run()
        d = (L @ np.concatenate([stored, a[:, 4:]], 1) - parts) % p                     # step 4
        d[M - 1], d[LENGTH] = (d[M - 1] + DELTA * lie) % p, (d[LENGTH] + lone) % p
        coin = a[:, :4].copy()                                                          # step 5
        H, J = SETS[0].tolist(), fits[0][0]
        if lie:
            true = UNMOVED @ (coin - coin_errors)[:f + 1] % p
            each = ((true + MOVES[:1 if mode == "static" else None]) % p @ PLACE).astype(np.int32)
            at = np.minimum(np.searchsorted(codes, each), len(codes) - 1)
            value = np.where(codes[at] == each, values[at], 0)
            good = (value == due) & live if mode == "same" else times[value] * (value > 0)
            pairs.append(int(good.sum()))
            if pairs[-1]:
                k = int(np.flatnonzero(good)[0])
                H, J = SETS[k].tolist(), (fits[k][0] if mode == "same" else which[int(value[k])])
            move(OLD, coin, H, f)
        gamma = fit(OLD, coin, f)
        weigh = powers(gamma, LENGTH)
        old_list, new_list = (a[:, 4:] + stored @ weigh) % p, (b[:, LENGTH:] + b[:, :LENGTH] @ weigh) % p  # step 6
        if lie:
            move(new, new_list, J, degree)
        x, y = fit(OLD, old_list, f), fit(new, new_list, degree)
        if x is None or y is None or ((x - y - d[LENGTH:] - d[:LENGTH] @ weigh) % p).any():
            continue
        kept = fit(list(J), (b[np.array(J) - 1, :LENGTH] + d[:LENGTH]) % p, degree)     # step 7
        passes += kept is not None and (kept != key[0]).any() == lie
    if not lie:
        return f"{passes} of {runs} pass with the true key", passes == runs
    old_sets = 1 if mode == "static" else len(SETS)
    mean = old_sets * (live.mean() if mode == "same" else live.sum()) * M / p**4
    rate = 1 - exp(-mean if mode == "same" else -min(old_sets, COINS) * np.count_nonzero(times) * M / p**4)
    error, wide = sqrt(rate * (1 - rate) * runs), np.std(pairs) / sqrt(runs)
    text = (f"{live.sum()} sets J, {np.count_nonzero(times)} shifts; {passes} of {runs} pass, {rate * runs:.1f} +- {error:.1f} expected;"
            f" good pairs a run {np.mean(pairs):.3f} +- {wide:.3f}, {mean:.3f} expected")
    return text, abs(passes - rate * runs) <= 4 * error + 1 and passes == np.count_nonzero(pairs)


def subfield(n):
    return rng.integers(0, p, (n, 4)) * [1, 0, 1, 0]


def on_first(values):
    return np.array([[v % p, 0, 0, 0] for v in values])


def two_polynomials(n):
    """Degree 2: the constant 1 at all parties, plus (x - 3)(x - 4) from party 5 on."""
    return on_first([1 + (x - 3) * (x - 4) * (x > 4) for x in range(1, n + 1)])


print(f"1. Toy: p = {p}, {m} old parties, {len(SETS):,} sets H with {COINS:,} coins, a false value at place {M}")
ok = True
for name, n, degree, want, mode, runs in (
        ("honest run, N' = 18", 18, 8, None, "honest", 20),
        ("old side alone, N' = 18", 18, 8, None, "adaptive", RUNS),
        ("N' = 18 = 2f' + 2, errors j^10 - 95 j^9", 18, 8, on_first([j**10 - 95 * j**9 for j in range(1, 19)]), "adaptive", RUNS),
        ("control, the same errors with both sets fixed", 18, 8, on_first([j**10 - 95 * j**9 for j in range(1, 19)]), "static", RUNS),
        ("N' = 3 = 2f' + 1", 3, 1, subfield(3), "adaptive", RUNS),
        ("N' = 5 = 2f' + 1", 5, 2, subfield(5), "adaptive", RUNS),
        ("N' = 7 = 2f' + 1", 7, 3, subfield(7), "adaptive", RUNS),
        ("N' = 17 = 2f' + 1, other machines", 17, 8, same := subfield(17), "adaptive", RUNS),
        ("control, N' = 17 on the same machines, so J = H", 17, 8, same, "same", RUNS),
        ("N' = 6 = 3f', errors on two polynomials", 6, 2, two_polynomials(6), "adaptive", 4 * RUNS),
        ("control, N' = 7 = 3f' + 1, the same errors", 7, 2, two_polynomials(7), "adaptive", 4 * RUNS)):
    text, good = play(n, degree, want, mode, runs)
    ok &= good
    print(f"{name}: {text}", flush=True)
print("all counts lie within four standard errors, and each run with a good pair passed:", "ok" if ok else "FAIL")

# 2. At 127 of 128 the errors are j^65 - s j^64, and a set of 65 new parties with sum s shifts the blind by the product of its indices.
n, size, total, TARGETS = 128, 65, 4193, 200
forwarded = min(sum((j - d - 1) % n >= 64 for d in range(127)) for j in range(n))
count = [[0] * (total + 1) for _ in range(size + 1)]
count[0][0] = 1
for j in range(1, n + 1):
    for k in range(size, 0, -1):
        count[k][j:] = [a + b for a, b in zip(count[k][j:], count[k - 1])]
print(f"\n2. True prime, 127 of 128: the blind starts a dealing (2944 = 46 * 64), and each new party has {forwarded} or more forwarded entries")
print(f"sets of {size} new parties with sum {total}: 2^{log2(count[size][total]):.1f}, against P = 2^{log2(P):.1f}")
bits, found = search([range(r, n + 1, 4) for r in (1, 4, 3, 2)], (17, 16, 16, 16), (2125, total - 2125), 45000, TARGETS, rng)
print(f"two lists of 2^{bits[0]:.1f} and 2^{bits[1]:.1f} half sets")
reached = sum(J is not None and len(set(J)) == size and shift(J, 63, 65, [(64, total)]) == target for target, J in found)
misfits = sum(J is not None and shift(J, 63, 65, [(64, total + 1)]) is None for _, J in found)
print(f"random nonzero values modulo P that a fitting set gives as its shift: {reached} of {TARGETS}", "ok" if reached == TARGETS else "FAIL")
print(f"control, the same sets under errors for another sum: {misfits} of {TARGETS} do not fit")

# 3. Counts. A false value can stand at places 1 to 2944, and the first 2816 hold s.
best = lambda x, bound: max(d for d in range(1, bound + 1) if x % d == 0)
lp, sets = log2(P), lambda f_: log2(comb(2 * f_ + 1, f_))
print("\n3. True sizes: log2 of the expected count of sets H that have a set J. Below 0 this is the chance of one run")
for place in (best((P + 1) * (P * P + 1), 2944), best((P + 1) * (P * P + 1), 2816)):    # each value of F_P has this many roots
    mean = 2 ** (sets(63) + log2(place * (P - 1)) - 4 * lp)
    print(f"127 of 128, place {place}: {log2(mean):.1f} if the shifts reach all of F_P, so a run passes with chance {1 - exp(-mean):.4f}")
print(f"search for H with errors j/(j - a) on three coordinates, one table of 2^66 and lists of 2^61: 2^{log2(2**66 + 2 ** (3 * lp - sets(63) + 61)):.1f} steps")
M_true = best(P * P + 1, 2944)
row = log2(2944 / P**4 + 1280 / q**8)           # the term of Lemma 7 in proofs/adaptive-moulin-majority.md has 2^(2f) sets on each side
room = lambda f_: 2944 % (f_ + 1) + 4 <= f_     # enough forwarded entries to keep the masks of the blind's dealing clean
attack = lambda f_: sets(f_) + min(sets(f_), 2 * lp) + log2(M_true) - 4 * lp
print("T = N = N' = 2f + 1: T | old side alone | both sides, any errors | both sides, shifts in the subfield | bound of Lemma 7")
for f_ in (8, 27, 33, 42, 63):
    assert room(f_)
    print(f"{2 * f_ + 1} | {sets(f_) + log2(M_true) - 4 * lp:.1f} | {2 * sets(f_) - 4 * lp:.1f} | {attack(f_):.1f} | {4 * f_ + row:.1f}")
print(f"over 2^64 runs the bound is void from T = {min(2 * f_ + 1 for f_ in range(8, 64) if 4 * f_ + row >= -64)},"
      f" and the attack passes from T = {min(2 * f_ + 1 for f_ in range(8, 64) if room(f_) and attack(f_) >= -64)}")
both, M8 = 2 * sets(63), best(P**4 + 1, 2944)
print(f"127 of 127, degree 8: any errors {both - 8 * lp:.1f}, shifts in the field of P^4 elements (place {M8}) {both + log2(M8) - 8 * lp:.1f},"
      f" and 2944 roots for each pair would give {both + log2(2944) - 8 * lp:.1f}")
print(f"127 of 127, two coins of degree 4: any errors {both - 8 * lp:.1f}, shifts in the subfield (place {M_true}) {both + 2 * log2(M_true) - 8 * lp:.1f}")
print(f"127 of 127, degree 16 as specified: 2944 roots for each pair would give {both + log2(2944) - 16 * lp:.1f}")
