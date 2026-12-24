# Three small models behind proofs/adaptive-other-forms.md (sections 2 and 4), each under all rules and with one rule dropped.
# Run: python3 adaptive-other-forms-toys.py   (about two minutes)
#
# 1. The gate runs as specified, on keys, seeds and digests, with SHAKE256 for the PRF and for G. Nothing else of the signer runs, and the coordinator has one way to read seeds.
# 2. The map of step 4 runs on one view over a prime of 89 bits. Ciphertexts are drawn with their noise, so nothing is encrypted, evaluated or proved.
# 3. The lock has dealt polynomials over a prime field of 31 bits, and random multipliers in place of the hash of a message. Salts, tags, checks and pads are left out.
import random
from fractions import Fraction
from functools import lru_cache, reduce
from hashlib import shake_256
from itertools import combinations, permutations, product
from math import factorial
from operator import xor


# 1. The gate of three-round unaided Moulin. Each party sends round 1 on one of two digests, or stays silent, and up to n - 1 parties fall.
def guards(n):
    """The pairs (j, i) such that j guards i."""
    g = {(p, (p + k) % n) for p in range(n) for k in range(1, (n - 1) // 2 + 1)}
    return g | ({(p, p + n // 2) for p in range(n // 2)} if n % 2 == 0 else set())


@lru_cache(None)
def oracle(size, *x):
    return int.from_bytes(shake_256(repr(x).encode()).digest(size), "big")


def part(key, i, j, digest):
    return oracle(32, key, "gate", i, j, digest)


def round_one(g, i, keys, seed, digest):
    """The message of an honest party: its seed under the gate stream, and the parts for the parties that it guards."""
    gate_key = reduce(xor, (part(keys[j], i, j, digest) for j, b in g if b == i), 0)
    return seed ^ oracle(64, "gate", digest, i, gate_key), {b: part(keys[b], b, i, digest) for j, b in g if j == i}


def read_seed(g, i, digest, sent, states):
    """The coordinator takes each part from the keys of a fallen guard, or else from the message of the guard, and removes the stream."""
    gate_key = 0
    for j, b in g:
        if b == i and (j in states or j in sent):
            gate_key ^= part(states[j][i], i, j, digest) if j in states else sent[j][1][i]
    return sent[i][0] ^ oracle(64, "gate", digest, i, gate_key)


def split_openings(n, g):
    """Schedules in which the coordinator reads the true seeds of all honest parties, those among them in which these parties hold two digests,
    and steps at which the seeds that it reads are not those that step 1 of Theorem 1 names."""
    pair = {e: random.getrandbits(256) for e in combinations(range(n), 2)}
    keys = [{j: pair[min(i, j), max(i, j)] for j in range(n) if j != i} for i in range(n)]
    seeds = [random.getrandbits(512) for _ in range(n)]
    total = split = other = 0
    for digest in product((0, 1, None), repeat=n):
        message = {i: round_one(g, i, keys[i], seeds[i], digest[i]) for i in range(n) if digest[i] is not None}
        for size in range(n):
            for fallen in combinations(range(n), size):
                events = [("send", i) for i in message] + [("fall", i) for i in fallen]
                orders = permutations(events) if len(events) <= 5 else (random.sample(events, len(events)) for _ in range(6))
                for order in orders:
                    sent, states = {}, {}
                    for kind, i in order:
                        if kind == "send" and i in states:
                            continue
                        if kind == "send":
                            sent[i] = message[i]
                        else:
                            states[i] = keys[i]
                        honest = set(range(n)) - states.keys()
                        shown = {j for j in honest & sent.keys() if read_seed(g, j, digest[j], sent, states) == seeds[j]}
                        other += shown != {j for j in honest & sent.keys() if all(a in states or (a in sent and digest[a] == digest[j]) for a, b in g if b == j)}
                        if shown == honest:
                            total += 1
                            split += len({digest[j] for j in honest}) > 1
                            break
    return total, split, other


random.seed(1)
print("gate: each pair has exactly one guard up to 128 signers:",
      all(len(guards(n)) == n * (n - 1) // 2 and len({frozenset(e) for e in guards(n)}) == n * (n - 1) // 2 for n in range(2, 129)))
print("gate: all orders of up to five sends and falls, so all orders for two and three signers, and six sampled orders of longer schedules")
for n in (2, 3, 4, 5):
    g = guards(n)
    whole, edges, none = split_openings(n, g), [split_openings(n, g - {e}) for e in sorted(g)], split_openings(n, set())
    least, other = min(x[1] for x in edges), sum(x[2] for x in [whole, none] + edges)
    print(f"gate, {n} signers: {whole[0]} openings, {whole[1]} on two digests; on two digests with any one edge removed: {least} or more; with no gate: {none[1]};",
          f"steps that show other seeds than step 1 names: {other}")
    assert whole[0] and not whole[1] and least and none[1] and not other


# 2. The map of step 4 in Theorem 4 (zero-share mask): the true sharing against a dummy key, on one view, at N = 5 and T = 4.
def lagrange0(d, x):
    v = Fraction(1)
    for j in d:
        v *= Fraction(x - j, -j)
    return v


def zero_share_trial(vanish_on_approver, clear):
    """Gives D and the kind of message at which an answer first leaves its range, or None. Two parties have fallen, and one approves the forged message."""
    n, t, dim, p = 5, 4, 3, 2 ** 89 - 1
    f = factorial(n)
    scale = f * f if clear else f                       # the noises of ciphertexts and of G come in multiples of (N!)^2, or of N! alone
    big, small = 2 ** 50, 2 ** 8                        # B_sm; B' and B_chi
    edge = big - (2 * n) ** n * 2 * small               # the largest flooding noise that step 1 lets pass
    dot = lambda a, b: sum(x * y for x, y in zip(a, b, strict=True)) % p
    vec = lambda m: [random.randrange(p) for _ in range(m)]
    k, dummy, s = vec(dim - 1) + [1], vec(dim - 1) + [1], vec(dim - 1)
    u0 = [-x % p for x in s] + [1]
    poly = lambda c: [c] + [vec(dim) for _ in range(t - 1)]
    at = lambda q, x: [sum(c[r] * pow(x, e, p) for e, c in enumerate(q)) % p for r in range(dim)]
    kp, up = poly(k), poly([0] * dim)
    fallen = random.sample(range(1, n + 1), 2)
    approver, another = random.sample([i for i in range(1, n + 1) if i not in fallen], 2)
    d = fallen + [approver if vanish_on_approver else another]
    move = lambda i, x, y: [(a + lagrange0(d, i).numerator * pow(lagrange0(d, i).denominator, -1, p) * b) % p for a, b in zip(x, y)]
    diff = [(a - b) % p for a, b in zip(dummy, k)]
    assert all(move(i, at(kp, i), diff) == at(kp, i) and move(i, at(up, i), u0) == at(up, i) for i in d)
    for marked in (False,) * 6 + (True,):
        bit, a, ct = random.randrange(2), vec(dim - 1), vec(dim - 1)
        ct.append((bit * (p + 1) // 2 + scale * random.randint(-small, small) - dot(ct, k[:-1])) % p)
        last = random.randrange(p) if marked else (dot(a, s) + scale * random.randint(-small, small) + bit * (p + 1) // 2 - dot(ct, dummy)) % p
        g = a + [last]
        for i in ([approver] if marked else [j for j in range(1, n + 1) if j not in fallen]):
            answer = (dot(ct, at(kp, i)) + dot(g, at(up, i)) + f * random.choice((-edge, edge))) % p
            rest = (answer - dot(ct, move(i, at(kp, i), diff)) - dot(g, move(i, at(up, i), u0))) * pow(f, -1, p) % p
            if min(rest, p - rest) > big:
                return sorted(d), "marked" if marked else "unmarked"
    return sorted(d), None


random.seed(2)
good, ignored, short = ([zero_share_trial(*x) for _ in range(200)] for x in ((True, True), (False, True), (True, False)))
kept = lambda runs: sum(where is None for _, where in runs)
print(f"zero-share map: all answers stay in range in {kept(good)} of 200 runs")
print(f"with a polynomial that ignores the approver of the forged message: {kept(ignored)} of 200, and the answer on this message leaves the range in {sum(w == 'marked' for _, w in ignored)}")
whole = [where for d, where in short if all(lagrange0(d, i).denominator == 1 for i in range(1, 6))]
print(f"with one factor N! too few: {kept(short)} of 200, of which {whole.count(None)} in the {len(whole)} runs whose set D has integer weights")
assert kept(good) == 200 and all(w == "marked" for _, w in ignored) and kept(short) == whole.count(None) == len(whole) < 200


# 3. The quorum lock under falls at any time, with history: does the view give the key of an honest voter before its message is full?
def reduce_row(basis, row, p):
    for lead, b in basis:
        if row[lead]:
            c = row[lead]
            row = [(x - c * y) % p for x, y in zip(row, b)]
    return row


def lock_trial(n, kk, falls, split=None, line=False):
    """Counts, over all steps and honest voters: keys read early, keys on full messages, those among them that are not read, and keys on messages that are not full.
    Falls and votes are random, or the last parties fall first and the others vote as split says. With line, the multipliers of the three messages lie on a line."""
    p, f = 2 ** 31 - 1, (n - 1) // 3
    t = n - f
    secret = [random.randrange(p) for _ in range((kk + 1) * t * (f + 1))]
    form = lambda al, x, y: [a * pow(x, l, p) * pow(y, e, p) % p for a in al for l in range(t) for e in range(f + 1)]
    value = lambda row: sum(a * b for a, b in zip(row, secret, strict=True)) % p
    unit = lambda j: [int(i == j) for i in range(kk + 1)]
    basis = []

    def show(row):
        """The view gains a linear form with its value."""
        row = reduce_row(basis, row + [value(row)], p)
        lead = next((i for i, x in enumerate(row[:-1]) if x), None)
        if lead is not None:
            basis.append((lead, [x * pow(row[lead], -1, p) % p for x in row]))

    messages = 3 if split else random.choice((1, 2, 3, n))
    alphas = [[1] + [random.randrange(p) for _ in range(kk)] for _ in range(messages)]
    if line:
        c = random.randrange(2, p)
        alphas[0] = [(c * x + (1 - c) * y) % p for x, y in zip(alphas[1], alphas[2])]
    order = split or random.sample(range(n), n)         # with n messages each party votes for its own
    events = [("vote", i) for i in range(1, n + 1)] + [("fall", i) for i in random.sample(range(1, n + 1), falls)]
    random.shuffle(events)
    if split:
        events = [("fall", i) for i in range(n - falls + 1, n + 1)] + [("vote", i) for i in range(1, n - falls + 1)]
    down, votes, early, fulls, late, waits = set(), {}, 0, 0, 0, 0
    for kind, i in events:
        if kind == "fall":
            down.add(i)
            for j in range(kk + 1):
                for y in range(f + 1):
                    show(form(unit(j), i, y + 1))
                for x in range(t):
                    show(form(unit(j), x + 1, i))
        elif i not in down:
            votes[i] = order[i - 1] if split or messages == n else random.randrange(messages)
            for y in range(f + 1):
                show(form(alphas[votes[i]], i, y + 1))
        for j, m in votes.items():
            if j not in down:
                key = form(alphas[m], 0, j)
                read = -reduce_row(basis, key + [0], p)[-1] % p == value(key)
                full = len(down | {a for a in votes if votes[a] == m}) >= t
                early, fulls, late, waits = early + (read and not full), fulls + full, late + (full and not read), waits + (not full)
    return early, fulls, late, waits


random.seed(3)
for n in (7, 8):
    f = (n - 1) // 3
    runs = lambda kk, falls: [lock_trial(n, kk, falls) for _ in range(24)]
    good, one, more = [sum(x) for x in zip(*runs(5, f))], sum(x[0] > 0 for x in runs(0, f)), sum(x[0] > 0 for x in runs(5, f + 1))
    print(f"quorum lock, N = {n}, six polynomials, f falls, 24 runs: keys read before the message is full {good[0]} of {good[3]}, after it {good[1] - good[2]} of {good[1]};",
          f"runs with a key read early: {one} of 24 with one polynomial, {more} of 24 with f + 1 falls")
    assert good[1] and good[3] and not good[0] and not good[2] and one and more
split = lambda kk, line: sum(lock_trial(7, kk, 2, (1, 2, 2, 1, 0), line)[0] > 0 for _ in range(12))
chosen = split(5, False), split(1, False), split(5, True)
print("quorum lock, N = 7, parties 6 and 7 fallen, party 5 on one message, 1 and 4 on a second, 2 and 3 on a third (proofs/quorum-lock.md), runs with a key read early:",
      "%d of 12 with six polynomials, %d with two, %d with six if the multipliers lie on a line" % chosen)
assert chosen == (0, 12, 12)
