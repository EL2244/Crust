"""Figures of the lower bounds on rounds and delays, and a toy forgery by the birthday search.

Run: python3 rounds.py            prints each figure and asserts it
     python3 rounds.py --controls also changes one constant at a time and shows that an assertion then fails
"""
import hashlib
import random
import sys
from math import ceil, comb, exp, floor, log2, sqrt

BASE = dict(
    tau44=39, tau65=49, tau87=60,  # signs in a challenge
    constant=4,         # the forger's cost is at most constant * sqrt(K L G B) / p
    attempts=5.1,       # expected attempts of the ML-DSA-65 signer (FIPS 204, Table 1)
    digest=511,         # a call touches a message of 64 random bytes with chance at most 2^-digest
    signers=17,
    eta=4,
    monomials=512,      # signed monomials at degree 256
    quorum_less=1,      # a pair is answered by all owners but this many
    toy_match=True,     # the toy forger converts at a target whose challenge matches
    toy_shift=True,     # the toy forger moves the response when the shift is public
)


def down(x, digits=1):
    return floor(x * 10 ** digits) / 10 ** digits


def ball(tau, n=256):
    return comb(n, tau) * 2 ** tau


def runs_out(tau, cap):
    """The chance that SampleInBall places fewer than tau signs with cap bytes, of which the first 8 give the signs."""
    placed = [1.0] + [0.0] * (tau - 1)
    for _ in range(cap - 8):
        placed = [p * (tau - 1 - k) / 256 + (placed[k - 1] * (256 - tau + k) / 256 if k else 0) for k, p in enumerate(placed)]
    return sum(placed)


def schoenheim(v, k, j):
    """Schoenheim's lower bound on the number of sets of at most k points that cover every j-set of v points."""
    bound = 1
    for i in range(j - 1, -1, -1):
        bound = -(-(v - i) * bound // (k - i))
    return bound


def figures(c, show):
    def row(name, value, expected):
        show(f"{name}: {value}")
        assert value == expected, f"{name}: {value} is not {expected}"

    show("Challenge spaces, and the bits of K L G / p^2 that a level needs")
    for name, tau, level, hash_bits, size, need, mean in (
            ("ML-DSA-44", c["tau44"], 128, 256, 192.76, 59.2, 63.2), ("ML-DSA-65", c["tau65"], 192, 384, 225.35, 154.6, 158.6),
            ("ML-DSA-87", c["tau87"], 256, 512, 257.01, 250.9, 254.9), ("ML-DSA-87", c["tau87"], 192, 512, 257.01, 122.9, 254.9)):
        bits = log2(ball(tau))
        row(f"  {name}, bits of the challenge space", round(bits, 2), size)
        row(f"  {name}, bits needed at level {level}", down(2 * (level - log2(c["constant"])) - bits), need)
        row(f"  {name}, log2 of the hash values for each challenge", down(hash_bits - bits), mean)
    b44, b65 = log2(ball(c["tau44"])), log2(ball(c["tau65"]))
    row("  ML-DSA-44, log2 of Chernoff's exponent at a thousandth", floor(256 - b44 - log2(3e6)), 41)
    row("  ML-DSA-44, log2 of the cost with one public commitment", round(log2(c["constant"]) + b44 / 2, 1), 98.4)
    row("  ML-DSA-87, log2 of the cost with one public commitment", round(log2(c["constant"]) + log2(ball(c["tau87"])) / 2, 1), 130.5)
    row("  ML-DSA-65, log2 of the cost with one public commitment", round(log2(c["constant"]) + b65 / 2, 1), 114.7)
    row("  the same at the stock rate of attempts", round(log2(c["constant"] * c["attempts"]) + b65 / 2, 1), 117.0)
    row("  bits needed if digest, hash and stream count as three calls", down(2 * (192 - log2(3 * c["constant"])) - b65), 151.4)
    row("  bits of K G / p^2 that Lean's 154.6, 146.4, 151.4 and 143.2 leave at L = 3",
        [down(x - log2(3)) for x in (154.6, 146.4, 151.4, 143.2)], [153.0, 144.8, 149.8, 141.6])
    row("  log2 of the hash values on which SampleInBall runs out, in the mean, at 221, 256 and 300 bytes",
        [round(384 + log2(runs_out(c["tau65"], cap)), 1) for cap in (221, 256, 300)], [43.1, -41.0, -147.1])

    show("The constant")
    ratio = 2.071 / (0.998 * 0.632 * 0.849)
    row("  calls over success, in units of sqrt(K L G B) / p, as proved", round(ratio, 2), 3.87)
    assert ratio <= c["constant"]
    assert 1.3 + 1 / 1.3 <= 2.07 and 1 - exp(-1) >= 0.632 and 0.999 / 1.001 >= 0.998 and 1 - 0.15 * 1.001 >= 0.849
    best, rate = min((2 * sqrt(x / 1000) / (1 - exp(-x / 1000)), x / 1000) for x in range(1, 4000))
    row("  the best constant for lists of fixed size", round(best, 2), 3.13)
    row("  mean number of matches at that point", round(rate, 2), 1.26)
    row("  bits needed at ML-DSA-65 with it", down(2 * (192 - log2(best)) - b65), 155.3)
    row("  the search with the public key alone, in units of B", round(1.001 / (0.999 * 0.9995), 4), 1.0025)

    show("Fresh messages (log2 of each loss beside its main term, at a cost under 2^192)")
    assert 2.08 ** 2 / 2 + (0.001 + 1.3) * 2.08 <= 5
    row("  two chosen messages meet, or the set-up or a lister touches one", ceil(log2(5) + 380 - c["digest"]), -128)
    row("  a session touches another chosen message", ceil(100 + log2(2.08) + 190 - c["digest"]), -219)
    b87 = log2(ball(c["tau87"]))

    def cost87(bits):  # log2 of the cost at K = L = p = 1 and m = m' = W, with the loss for fresh messages
        w = (bits + b87) / 2
        chance = 0.999 / 1.001 * (1 - exp(-1.001)) * (1 - 1.001 * 2 ** (w - b87) / 2) - 4 * 2 ** (2 * w - c["digest"])
        return 1 + w - log2(chance) if chance > 0 else float("inf")
    row("  ML-DSA-87, bits needed at level 256 with that loss", max((t / 10 for t in range(2000, 2510) if cost87(t / 10) < 256), default=0), 249.9)
    row("  omitted-query forgers at level 192 with 2^90 calls", ceil(log2((2 ** 90 + 1) * 2 ** 90) - 192 + 1e-9), -11)

    show("Fewer corrupt parties")
    row("  bits needed with one corrupt signer of 17", down(380 - b65 - 2 * log2(c["signers"])), 146.4)
    for parties, choose, share, lost in ((25, 14.6, 0.44, 2.4), (100, 63.6, 0.48, 2.1)):
        f = (parties - 1) // 3
        row(f"  {parties} validators, log2 of the f-subsets of a quorum", round(log2(comb(2 * f + 1, f)), 1), choose)
        row(f"  {parties} validators, (f - 1)/(2f)", round((f - 1) / (2 * f), 2), share)
        row(f"  {parties} validators, bits that this share costs", round(2 * log2(2 * f / (f - 1)), 1), lost)

    show("A certificate in the same hop, 100 validators")
    n, f, less = 100, 33, c["quorum_less"]
    row("  pairs, finalize step, j = 1..6", [schoenheim(n, f, j) for j in range(1, 7)], [4, 13, 40, 125, 394, 1370])
    row("  answers at some party", [-(-(n - f - less) * schoenheim(n, f, j) // n) for j in range(1, 7)], [3, 9, 27, 83, 261, 905])
    row("  pairs, notarize step", [schoenheim(n - 1, f, j) for j in range(1, 7)], [3, 12, 39, 120, 378, 1296])
    row("  answers at some party", [-(-(n - f - less) * schoenheim(n - 1, f, j) // n) for j in range(1, 7)], [2, 8, 26, 80, 250, 856])
    row("  pairs in the mean, finalize step, j = 1..6", [comb(n, j) // comb(f, j) for j in range(1, 7)], [3, 9, 29, 95, 317, 1076])
    row("  log2 of the silent sets at j = 6", round(log2(comb(n, 6)), 1), 30.2)
    row("  log2 of the error that level 192 gives with 2^39.77 calls", round(log2(n) + 2 * 39.77 - 192, 1), -105.8)
    small = lambda j, sets, calls: log2(sets * n) + 2 * log2(calls) < 192
    row("  largest j at which level 192 makes the errors small, for each set and in the mean",
        (max(j for j in range(1, f + 1) if small(j, comb(n, j), (n - f - less) * schoenheim(n, f, j))),
         max(j for j in range(1, f + 1) if small(j, 1, (n - f - less) * comb(n, j) / comb(f, j)))), (23, 32))
    row("  log2 of the calls of set-up and view that the first two rows allow at j = 6 and 23",
        [int((192 - log2(comb(n, j) * n)) / 2) for j in (6, 23)], [77, 55])
    row("  the same at j = 6 with N^2 for N, as in Lean", int((192 - log2(comb(n, 6) * n * n)) / 2), 74)
    for n, pairs, answers, split, first in ((25, 20.04, 19.4, 7.17, 6), (100, 87.93, 87.33, 39.77, 23)):
        f = (n - 1) // 3
        row(f"  {n} validators, log2 of the pairs for every silent f-set", round(log2(comb(n, f)), 2), pairs)
        row(f"  {n} validators, log2 of the answers at some party", round(log2((n - f - less) * comb(n, f) / n), 2), answers)
        value, j0 = max((min(-(-schoenheim(n - 1, f, j) // n), -(-(n - f - less) * comb(n - j, f - j) // (n - j))), j)
                        for j in range(f + 1))
        row(f"  {n} validators, log2 of the answers for every split", round(log2(value), 2), split)
        row(f"  {n} validators, parties silent from the first step in the worst split", j0, first)
        if n == 25:
            row("  25 validators, answers for every split", value, 144)
            row("  25 validators, log2 of the number of such splits", round(log2(comb(n - 1, j0) * comb(n - j0, f - j0)), 1), 24.5)
        else:
            row("  100 validators, log2 of the number of such splits", round(log2(comb(n - 1, j0) * comb(n - j0, f - j0)), 2), 114.02)

    show("A short binding factor at ML-DSA-65")
    need = 380 - b65
    weight = next(k for k in range(257) if log2(ball(k)) > need)
    row("  least number of signs in a sparse factor", weight, 29)
    row("  bits of a dense ternary factor", round(256 * log2(3), 1), 405.8)
    deviation = sqrt(c["eta"] * (c["eta"] + 1) / 3)
    row("  deviation of a coefficient of c s1", round(sqrt(c["tau65"]) * deviation, 1), 18.1)
    row("  deviation that a column as narrow as the key adds, sparse factor", round(sqrt(weight) * deviation, 1), 13.9)
    row("  the same, dense factor", round(sqrt(256 * 2 / 3) * deviation, 1), 33.7)
    row("  largest value that it adds, sparse factor", weight * c["eta"], 116)
    for signers, added in ((2, 19.7), (17, 57.3)):
        row(f"  the same, summed over {signers} signers, sparse factor", round(sqrt(signers * weight) * deviation, 1), added)
    row("  growth of the shift if a test must hide both terms", round(sqrt((c["tau65"] + weight) / c["tau65"]), 2), 1.26)
    for beta, tries in ((c["tau65"] * c["eta"], 5.1), ((c["tau65"] + weight) * c["eta"], 13.4)):
        row(f"  attempts of the stock tests at beta = {beta}", round(1 / ((1 - beta / 2 ** 19) ** 1280 * (1 - beta / 261888) ** 1536), 1), tries)
    weights = ceil(need / log2(c["monomials"]))
    row("  deviation that narrow columns with monomial weights add", round(sqrt(weights) * deviation, 1), 11.0)
    for signers, corrupt, each in ((17, 8, 2), (67, 33, 1)):
        row(f"  monomial weights per signer, {corrupt} of {signers} corrupt", ceil(need / (log2(c["monomials"]) * (signers - corrupt))), each)
    row("  monomial weights", weights, 18)
    row("  growth of the summed nonce with equal columns", round(sqrt(weights + 1), 2), 4.36)
    row("  bytes of one commitment", 6 * 256 * 23 // 8, 4416)
    row("  bytes of all commitments with monomial weights", (weights + 1) * 6 * 256 * 23 // 8, 83904)

    show("Examples outside the class, and quantum queries")
    row("  largest coefficient of c (t0 - s2)", c["tau65"] * (2 ** 12 + c["eta"]), 200900)
    row("  log2 of the prepared commitments that level 192 needs", down((380 - b65) / 2), 77.3)
    row("  log2 of the cost with puzzles of 200 bits", round(-log2(2.0 ** -199 + 2.0 ** -193), 2), 192.98)
    row("  log2 of the cost with 2^12 dealt commitments", down((12 + b65) / 2), 118.6)
    row("  log2 of the acceptable requests from which B / m is under 2^192", ceil(b65 - 192), 34)
    row("  log2 of the queries of a quantum claw search", round(b65 / 3, 1), 75.1)
    row("  bits of G that lift it to 2^96 queries", round(3 * 96 - b65, 1), 62.7)


# ---- The toy: ML-DSA's verifier on a small ring, and a strawman signer with one round ----
N, Q, D, TAU, K, L = 32, 8380417, 13, 3, 2, 2
GAMMA1, GAMMA2, ETA, OMEGA = 2 ** 19, (Q - 1) // 32, 4, 3
BETA, WIDE, NOISE = TAU * ETA, 2 ** 17, 2 ** 14
TOY_B = ball(TAU, N)


def mul(a, b):
    out = [0] * N
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j < N:
                    out[i + j] += x * y
                else:
                    out[i + j - N] -= x * y
    return out


def scale(a, v):
    return [mul(a, x) for x in v]


def add(*vs):
    return [[sum(x) for x in zip(*ps)] for ps in zip(*vs)]


def image(A, v):
    return [[x % Q for x in add(*[[mul(a, p)] for a, p in zip(row, v)])[0]] for row in A]


def decompose(r):
    r %= Q
    r0 = r % (2 * GAMMA2)
    r0 -= 2 * GAMMA2 if r0 > GAMMA2 else 0
    return (0, r0 - 1) if r - r0 == Q - 1 else ((r - r0) // (2 * GAMMA2), r0)


def high(w):
    return bytes(decompose(x)[0] for p in w for x in p)


def use_hint(h, r):
    r1, r0 = decompose(r)
    return (r1 + (1 if r0 > 0 else -1)) % 16 if h else r1


def sample_in_ball(ct):
    stream = hashlib.shake_256(ct).digest(72)
    c, i = [0] * N, N - TAU
    for byte in stream[8:]:
        if i < N and byte % N <= i:
            c[i], c[byte % N] = c[byte % N], 1 - 2 * (stream[0] >> (i + TAU - N) & 1)
            i += 1
    return tuple(c)


def point(mu, w1):
    """One call: the hash value at a point, with its challenge."""
    ct = hashlib.shake_256(mu + w1).digest(48)
    return ct, sample_in_ball(ct)


def approx(key, c, z):
    A, t1 = key
    return add(image(A, z), scale([-x for x in c], [[x << D for x in p] for p in t1]))


def verify(key, mu, sig):
    ct, z, h = sig
    if len(h) != K * N or max(abs(x) for p in z for x in p) >= GAMMA1 - BETA or min(h, default=0) < 0 or sum(h) > OMEGA:
        return False
    w = [x for p in approx(key, sample_in_ball(ct), z) for x in p]
    return ct == point(mu, bytes(use_hint(a, x) for a, x in zip(h, w)))[0]


def finish(key, mu, w1, z):
    """The coordinator's last step: the hint that leads the verifier to w1."""
    ct, c = point(mu, w1)
    w = [x for p in approx(key, c, z) for x in p]
    return ct, z, [int(decompose(x)[0] != a) for a, x in zip(w1, w)]


class Group:
    """Two signers with additive shares. Each publishes two whole commitments ahead of the message. A request for mu
    uses w = wd + rho we, with rho hashed from the request among a number of monomials, and each signer answers once with no test."""

    def __init__(self, rng, classes, public):
        def box(rows, width):
            return [[rng.randint(-width, width) for _ in range(N)] for _ in range(rows)]
        A = [[[rng.randrange(Q) for _ in range(N)] for _ in range(L)] for _ in range(K)]
        self.s1 = [box(L, ETA // 2) for _ in range(2)]
        t = add(image(A, add(*self.s1)), box(K, ETA))
        self.key = (A, [[(x % Q + (1 << D - 1) - 1) >> D for x in p] for p in t])
        self.yd = [box(L, WIDE) for _ in range(2)]
        self.ye = [box(L, ETA) for _ in range(2)]
        wd = add(*[add(image(A, y), box(K, NOISE)) for y in self.yd])
        we = add(*[image(A, y) if public else add(image(A, y), box(K, ETA)) for y in self.ye])
        self.rho = [[0] * N] if classes == 1 else [[int(i == j) for i in range(N)] for j in range(classes)]
        self.w1 = [high(add(wd, scale(r, we))) for r in self.rho]

    def binder(self, mu):
        return hashlib.shake_256(b"bind" + mu).digest(1)[0] % len(self.rho)

    def sign(self, mu):
        k = self.binder(mu)
        c = point(mu, self.w1[k])[1]
        z = add(*[add(yd, scale(self.rho[k], ye), scale(c, s)) for yd, ye, s in zip(self.yd, self.ye, self.s1)])
        return finish(self.key, mu, self.w1[k], z)


def search(rng, classes, public, m, targets, c):
    """One run of the birthday forger. Returns whether the session signed and whether the forgery verifies."""
    group = Group(rng, classes, public)
    cells = {}
    for i in range(m):
        mu = rng.randbytes(64)
        k = group.binder(mu)
        cells.setdefault((0 if public else k, point(mu, group.w1[k])[1]), mu)
    match = None
    for u in range(targets):
        mu2, k = rng.randbytes(64), 0 if public else rng.randrange(classes)
        ct, ch = point(mu2, group.w1[k])
        if match is None and (k, ch) in cells:
            match = (cells[k, ch], mu2, k, ct)
    probe = rng.randbytes(64)  # a further session, which measures p and which the forger does not see
    signed = verify(group.key, probe, group.sign(probe))
    if match is None:
        return signed, False
    mu, mu2, k, ct = match
    if not c["toy_match"]:
        mu = probe
    _, z, h = group.sign(mu)
    if public and c["toy_shift"]:
        step = [a - b for a, b in zip(group.rho[0], group.rho[group.binder(mu)])]
        return signed, verify(group.key, mu2, finish(group.key, mu2, group.w1[0], add(z, scale(step, add(*group.ye)))))
    return signed, verify(group.key, mu2, (ct, z, h))


def two_rounds(rng, calls):
    """The commitment opens after the message is fixed, so the forger can only hash targets against one challenge."""
    group = Group(rng, 1, False)
    mu = rng.randbytes(64)
    ct, z, h = group.sign(mu)
    for u in range(calls):
        mu2 = rng.randbytes(64)
        ct2, ch = point(mu2, group.w1[0])
        if ch == sample_in_ball(ct):
            return verify(group.key, mu2, (ct2, z, h))
    return False


def sizes(classes, calls):
    m = ceil(sqrt(classes * TOY_B / calls))
    return m, ceil(classes * TOY_B / m)


def toy(c, show, runs):
    show(f"Toy: degree {N}, {TAU} signs, {TOY_B} challenges, two signers, K = 1, {runs} runs a row, standard error {sqrt(0.25 / runs):.2f}")
    show("  scheme; classes that the forger meets; calls; session signs; forged; lower bound of the theorem")
    small = sizes(1, 2)
    for name, classes, public, calls, (m, targets), met in (
            ("one commitment", 1, False, 1, sizes(1, 1), 1),
            ("secret column, lists sized for one class", 16, False, 2, small, 16),
            ("secret column, lists sized for 16 classes", 16, False, 2, sizes(16, 2), 16),
            ("public shift among 16, lists sized for one class", 16, True, 2, small, 1)):
        rng = random.Random(name)
        results = [search(rng, classes, public, m, targets, c) for _ in range(runs)]
        p, won = (sum(x[i] for x in results) / runs for i in (0, 1))
        bound = (1 - (1 - m / (met * TOY_B)) ** targets) * (p - (m - 1) * calls / (2 * TOY_B))
        show(f"  {name}; {met}; {m * calls + targets}; {p:.2f}; {won:.2f}; {bound:.2f}")
        assert abs(won - bound) <= 4 * sqrt(0.25 / runs), f"toy, {name}: {won:.2f} is far from {bound:.2f}"
    rng, calls = random.Random("two rounds"), sum(sizes(1, 1))
    won = sum(two_rounds(rng, calls) for _ in range(runs)) / runs
    show(f"  commitment opened after the message; -; {calls}; -; {won:.2f}; calls over challenges {calls / TOY_B:.2f}")
    assert won <= 0.03


def main():
    figures(BASE, print)
    toy(BASE, print, 600)
    if "--controls" in sys.argv:
        print("Controls")
        changes = dict(tau44=40, tau65=48, tau87=59, constant=3, attempts=4, digest=255, signers=16, eta=2, monomials=256,
                       quorum_less=2, toy_match=False, toy_shift=False)
        for name, value in changes.items():
            try:
                (toy if name.startswith("toy") else lambda c, show, runs: figures(c, show))({**BASE, name: value}, lambda s: None, 100)
            except AssertionError as error:
                print(f"  {name} = {value}: fails, as it must ({error})")
            else:
                sys.exit(f"  {name} = {value}: the control did not fail")


if __name__ == "__main__":
    main()
