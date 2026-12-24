"""Leaks of weaker rules for an honest majority, and of parties whose implementations differ.

Run, from code/calc/moulin: python3 majority-leaks.py   (a few seconds)

Each attack is played by a corrupt coordinator beside f corrupt parties, on real moduli and short
vectors. A count says how often the attacker's output equals the secret. Each attack has a control,
in which the count must be 0. Where the mend is an echo on the value that the coordinator splits,
the control lets it try both ways: split views, which the echo stops, and equal views, on which
the same algorithm runs and finds nothing. In case 3 equal views give no dispute, so nothing is
opened and only the split half of the control tests the mend.
"""
import random

from _majority_shamir import *

rng = random.Random(1)


def parties(f, n=None):
    s = list(range(1, (n or 2 * f + 1) + 1))
    bad = sorted(rng.sample(s, f))
    return s, bad, [i for i in s if i not in bad]


def echo(views):
    """An echo passes if the tags of all honest parties are on one hash."""
    return len({digest(v) for v in views}) == 1


def both_ways(play):
    """The attack splits the views under a weak echo. The control faces the full echo."""
    return lambda f, mended: play(f, True, True) or play(f, False, True) if mended else play(f, True, False)


# 1. A dispute after the key has entered, settled by weighted polynomials under spare masks.
# Party k's key share is shared once more by a row R_k of degree f. For each of two public weights,
# dealer k and holder j reveal weight * R_k(j) + spare(j). The coordinator gives two groups of
# honest parties the weights (1, 0) in opposite orders, so one spare meets both weights.
@both_ways
def weights_in_two_orders(f, split, echo_binds_order):
    s, bad, good = parties(f)
    key = rng.randint(-4, 4) % q
    sh = share(key, f, s, q, rng)
    row = {k: share(sh[k], f, s, q, rng) for k in s}
    spare = {k: [share(rng.randrange(q), f, s, q, rng) for _ in range(2)] for k in s}
    order = {j: (1, 0) if j == good[0] or not split else (0, 1) for j in good}
    if not echo(order[j] if echo_binds_order else sorted(order[j]) for j in good):
        return False
    k, j = good[0], good[1]
    from_dealer = order[k][0] * row[k][j] + spare[k][0][j]
    from_holder = order[j][0] * row[k][j] + spare[k][0][j]
    point = (from_dealer - from_holder) % q
    share_k = at({**{c: row[k][c] for c in bad}, j: point}, 0, q)
    return at({**{c: sh[c] for c in bad}, k: share_k}, 0, q) == key


# 2. A dispute on the opened scalar v = <c, u> + mask. Each dealer and holder reveal a weighted
# point of the dealer's part of v under one spare. The coordinator gives honest parties different
# challenges, so the spare cancels and v(c1) - v(c2) shows, with the mask gone.
@both_ways
def one_spare_two_challenges(f, split, echo_binds_challenge):
    s, bad, good = parties(f)
    n = 6
    part = {d: [share(rng.randrange(P), f, [0] + s, P, rng) for _ in range(n + 1)] for d in s}
    spare = {d: share(rng.randrange(P), f, s, P, rng) for d in s}
    c1 = [rng.choice((-1, 0, 1)) for _ in range(n)] + [1]
    c2 = [-c1[0] or 1] + [rng.choice((-1, 0, 1)) for _ in range(n - 1)] + [1]
    c = {i: c1 if i == good[0] and split else c2 for i in good}
    if not echo(c[i] if echo_binds_challenge else "" for i in good):
        return False
    g = rng.randrange(1, P)

    def sent(who, d, i):
        return (g * sum(a * part[d][k][i] for k, a in enumerate(c[who])) + spare[d][i]) % P

    diff = [a - b for a, b in zip(c1, c2)]

    def form(d, i):
        return g * sum(a * part[d][k][i] for k, a in enumerate(diff)) % P

    got = 0
    for d in s:
        if d in bad:
            got += form(d, 0)
            continue
        i, sign = (good[1], 1) if d == good[0] else (good[0], -1)
        one = sign * (sent(d, d, i) - sent(i, d, i)) % P
        got += at({**{j: form(d, j) for j in bad}, i: one}, 0, P)
    truth = sum(a * sum(part[d][k][0] for d in s) for k, a in enumerate(diff)) % P
    return got * inv(g, P) % P == truth


# 3. Two honest parties who hold valid tags on unequal values open their entries of each other's
# rows, on the ground that one of them must be a cheater. The coordinator asks two groups about
# two different claims under one transcript hash, so honest parties disagree.
@both_ways
def two_claims_one_request(f, split, hash_names_claim):
    s, bad, good = parties(f)
    key = rng.randint(-4, 4) % P
    sh = share(key, f, s, P, rng)
    row = {k: share(sh[k], f, s, P, rng) for k in s}
    value = {claim: {d: share(rng.randrange(P), f, s, P, rng) for d in s} for claim in "ab"}
    claim = {i: "a" if i == good[0] and split else "b" for i in good}
    if not echo(claim[i] if hash_names_claim else "" for i in good):
        return False
    i, j = good[0], good[1]
    if value[claim[i]][i][j] == value[claim[j]][i][j]:
        return False
    share_i = at({**{c: row[i][c] for c in bad}, j: row[i][j]}, 0, P)
    return at({**{c: sh[c] for c in bad}, i: share_i}, 0, P) == key


# 4 and 5. A variant of the three-round phase. Speaker i sends its share of z under a PRG mask,
# and the seed leaves in the sum of L_j a_ij delta_j + [j = i] seed + mask_j. Here delta is nonzero,
# since the attempt was rejected.
class Locked:
    def __init__(self, f, label):
        self.f, self.label = f, label
        self.s, self.bad, self.good = parties(f)
        self.keys = pair_keys(self.s, rng)
        self.th = rng.randbytes(32)
        self.w = {j: weight(self.s, j, 0, P) for j in self.s}
        self.delta0 = [0, P - 1, 0, 0]
        self.delta = share_vec(self.delta0, f, self.s, P, rng)
        self.a = {i: share_vec([rng.randrange(P) for _ in range(8)], f, [0] + self.s, P, rng) for i in self.s}
        self.seed = {i: [rng.randrange(P) for _ in range(8)] for i in self.s}
        self.z = share_vec([rng.randrange(q) for _ in range(8)], f, [0] + self.s, q, rng)

    def round_keys(self, attempt):
        return {p: digest(k, self.th, self.label(attempt)) for p, k in self.keys.items()}

    def message(self, j, i, attempt, place):
        x = scale(self.w[j], ext_times(self.a[i][j], self.delta[j], P), P)
        x = add(x, mask(j, self.s, self.round_keys(attempt), place, 8, P), P)
        return add(x, self.seed[i], P) if i == j else x

    def hidden(self, i):
        return add(self.z[i], stream(digest(self.seed[i]), "G", 8, q), q)

    def read_z(self, i, seed):
        point = sub(self.hidden(i), stream(digest(seed), "G", 8, q), q)
        return at_vec({**{c: self.z[c] for c in self.bad}, i: point}, 0, q) == self.z[0]

    def delta_at(self, j):
        return at_vec({0: self.delta0, **{c: self.delta[c] for c in self.bad}}, j, P)


def key_of_masks_for_two_attempts(f, keys_for_each_attempt):
    run = Locked(f, (lambda a: a) if keys_for_each_attempt else (lambda a: ""))
    opened = run.round_keys(0)  # revealed to trace attempt 0; attempt 1 was rejected
    i, j = run.good[0], run.good[1]

    def bare(x):
        return sub(run.message(x, i, 1, (1, i)), mask(x, run.s, opened, (1, i), 8, P), P)

    a_j = ext_times(scale(inv(run.w[j], P), bare(j), P), ext_inv(run.delta_at(j), P), P)
    a_i = at_vec({**{c: run.a[i][c] for c in run.bad}, j: a_j}, i, P)
    seed = sub(bare(i), scale(run.w[i], ext_times(a_i, run.delta_at(i), P), P), P)
    return run.read_z(i, seed)


def one_mask_for_all_speakers(f, mask_for_each_speaker):
    run = Locked(f, lambda a: a)
    i, j, c = run.good[0], run.good[1], run.bad[0]

    def place(x):
        return x if mask_for_each_speaker else ""

    def column(x):
        return total((run.message(k, x, 0, place(x)) for k in run.s), P)

    gap = sub(run.message(j, i, 0, place(i)), run.message(j, c, 0, place(c)), P)
    gap = ext_times(scale(inv(run.w[j], P), gap, P), ext_inv(run.delta_at(j), P), P)
    known = {k: sub(run.a[i][k], run.a[c][k], P) for k in run.bad}
    a_c = ext_times(sub(column(c), run.seed[c], P), ext_inv(run.delta0, P), P)
    a_i = add(at_vec({**known, j: gap}, 0, P), a_c, P)
    return run.read_z(i, sub(column(i), ext_times(a_i, run.delta0, P), P))


# 6. One honest implementation derives another challenge on a rare input.
def challenge(n):
    return [rng.choice((-1, 0, 1)) for _ in range(n)]


@both_ways
def unequal_challenge_in_v(f, split, challenge_compared_first):
    s, bad, good = parties(f)
    n = 8
    u = share_vec([rng.randrange(P) for _ in range(n + 1)], f, [0] + s, P, rng)  # the last entry is E + r
    c1 = challenge(n) + [1]
    c2 = [-c1[0] or 1] + c1[1:]
    held = {i: c2 if i == good[1] and split else c1 for i in good}
    if not echo(held[i] if challenge_compared_first else "" for i in good):
        return False

    def v(c, i):
        return sum(a * b for a, b in zip(c, u[i])) % P

    got = [at({**{k: v(c, k) for k in bad}, i: v(held[i], i)}, 0, P) for c, i in ((c1, good[0]), (c2, good[1]))]
    return (got[0] - got[1]) % P == (c1[0] - c2[0]) * u[0][0] % P


def unequal_challenge_in_z(f, equal):
    s, bad, good = parties(f)
    n = 16
    key = [rng.randint(-4, 4) % q for _ in range(n)]
    s1 = share_vec(key, f, s, q, rng)
    y = share_vec([rng.randrange(q) for _ in range(n)], f, s, q, rng)
    c, odd = challenge(n), good[0]
    other = [-c[0] or 1] + c[1:]
    c2 = c if equal else other
    sent = {i: add(y[i], negacyclic(c2 if i == odd else c, s1[i], q), q) for i in s}
    due = at_vec({i: sent[i] for i in s if i != odd}, odd, q)
    d = [a - b for a, b in zip(other, c)]
    rows = [[d[(k - j) % n] * (1 if k >= j else -1) % q for j in range(n)] for k in range(n)]
    got = solve(rows, sub(sent[odd], due, q), q)
    return got is not None and at_vec({**{k: s1[k] for k in bad}, odd: got}, 0, q) == key


# 7. Resharing. Each party lists blind + sum of weight * share. One old party weighs one entry
# otherwise on a rare coin, and each failed run shows one entry of its share.
@both_ways
def unequal_weights_in_resharing(f, split, echo_on_weights):
    s, bad, good = parties(f)
    n = 6
    key = [rng.randint(-4, 4) % P for _ in range(n)]
    k = share_vec(key, f, s, P, rng)
    odd, got = good[0], []
    for place in range(n):
        g = rng.randrange(P)
        w = {i: [pow(g, e + 1, P) + (split and i == odd and e == place) for e in range(n)] for i in s}
        if not echo(w[i] if echo_on_weights else g for i in good):
            return False
        blind = share(rng.randrange(P), f, s, P, rng)
        listed = {i: (blind[i] + sum(a * b for a, b in zip(w[i], k[i]))) % P for i in s}
        got.append((listed[odd] - at({i: listed[i] for i in s if i != odd}, odd, P)) % P)
    return at_vec({**{c: k[c] for c in bad}, odd: got}, 0, P) == key


# 8. A copied process. If the copies of f + 1 parties spend one attempt on two messages, two
# responses on one nonce give the key.
def one_attempt_spent_twice(f, spent_once):
    n = 16
    key = [rng.randint(-4, 4) % q for _ in range(n)]
    y = [rng.randrange(q) for _ in range(n)]
    c1, c2 = challenge(n), challenge(n)
    y2 = [rng.randrange(q) for _ in range(n)] if spent_once else y
    z1, z2 = add(y, negacyclic(c1, key, q), q), add(y2, negacyclic(c2, key, q), q)
    d = [a - b for a, b in zip(c1, c2)]
    rows = [[d[(k - j) % n] * (1 if k >= j else -1) % q for j in range(n)] for k in range(n)]
    return solve(rows, sub(z1, z2, q), q) == key


CASES = [
    ("1. weights in two orders give a key coefficient", weights_in_two_orders),
    ("2. one spare on two challenges gives v(c1) - v(c2)", one_spare_two_challenges),
    ("3. two claims on one request give a key coefficient", two_claims_one_request),
    ("4. a key of masks for two attempts gives a rejected z", key_of_masks_for_two_attempts),
    ("5. one mask for all speakers gives a rejected z", one_mask_for_all_speakers),
    ("6a. unequal challenges in v remove the mask r", unequal_challenge_in_v),
    ("6b. unequal challenges in z give the key", unequal_challenge_in_z),
    ("7. unequal weights in resharing give the key", unequal_weights_in_resharing),
    ("8. one attempt spent twice gives the key", one_attempt_spent_twice),
]

if __name__ == "__main__":
    report = Report()
    for name, case in CASES:
        print(name)
        for f, runs in ((1, 20), (2, 20), (8, 5)):
            report.line(f"f = {f}, attack", runs, lambda: case(f, False), True)
            report.line(f"f = {f}, control", runs, lambda: case(f, True), False)
    report.end()
