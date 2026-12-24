"""Figures of the lower bounds on plain reductions to the stock signer, on linear locks and on rounding.

Run: python3 reductions.py            prints each figure and asserts it (about a minute)
     python3 reductions.py --controls also changes one constant at a time and shows that an assertion then fails

Sampled figures use a model: given the key and the challenge, the low bits of w - c s2 are independent and uniform on
the values that pass the signer's test, and t0 is the low part of a uniform t.
"""
import itertools
import math
import random
import sys
from fractions import Fraction

import numpy as np

BASE = dict(
    q=8380417, gamma1=2 ** 19, gamma2=261888, beta=196, tau=49, omega=55, eta=4,
    n1=5 * 256,             # coefficients of y and z
    n2=6 * 256,             # coefficients of w
    rows=6, cols=5,         # shape of A
    wrap=1,                 # q = 16 * 2 gamma2 + wrap
    log_calls=64,           # calls of the reduction to the signer, and to the adversary
    log_factor=10,          # the factor F of the reduction's bound
    log_passes=10,          # the bound L on the signer's attempts
    log_message=256,        # random bits of a fresh message
    hint_edge=197,          # a positive c t0 of size x sets a hint on x - 197 values
    sigma=124000,           # deviation of a Gaussian response
    outer=128,              # coefficients allowed in the outer half of the range
    window1=3136,           # residues on which one coefficient of the opened response fails
    window2=6561,           # the same for the opened low bits, in the Gyre circuit
    hint_pass=0.996,        # chance that the count of hints passes there
    bits=23,                # bits of one value mod q
    claim=Fraction(1),      # factor on the left side of the bound on a line, in the toy checks
    mean_slack=Fraction(1, 4),  # the slack of the mean over lines, times the difference of the shares
    mask=9,                 # neighbouring integers on which the wider mask is uniform
    pass_rate=0.1297,       # least pass rate of an attempt in the bound on distance
    slope=5,                # nu0 = slope * m + 10
    log_offers=198,
)
LOG2 = math.log(2)


def lg(x):
    """log2 of a positive Fraction or integer of any size."""
    x = Fraction(x)
    return math.log2(x.numerator >> max(x.numerator.bit_length() - 60, 0)) + max(x.numerator.bit_length() - 60, 0) \
        - math.log2(x.denominator >> max(x.denominator.bit_length() - 60, 0)) - max(x.denominator.bit_length() - 60, 0)


# FIPS 204, Algorithms 36, 37, 39 and 40, on arrays.
def decompose(r, q, g):
    r = r % q
    r0 = r % (2 * g)
    r0 = np.where(r0 > g, r0 - 2 * g, r0)
    top = r - r0 == q - 1
    return np.where(top, 0, (r - r0) // (2 * g)), np.where(top, r0 - 1, r0)


def high(r, q, g):
    return decompose(r, q, g)[0]


def make_hint(z, r, q, g):
    return high(r, q, g) != high(r + z, q, g)


def use_hint(h, r, q, g):
    r1, r0 = decompose(r, q, g)
    return np.where(h, np.where(r0 > 0, r1 + 1, r1 - 1) % ((q - 1) // (2 * g)), r1)


# 1. Rounding
def pairs_at_most(n, m, s):
    """Pairs (x, y) with 0 <= x < n, 0 <= y < m and x + y <= s."""
    def tri(t):
        return (t + 1) * (t + 2) // 2 if t >= 0 else 0
    return tri(s) - tri(s - n) - tri(s - m) + tri(s - n - m)


def no_carry(g, wrap):
    """Pairs of residues mod 32 g + 1 whose sum has the sum of their high bits as its high bits."""
    total = 0
    for u, v in itertools.product(range(16), repeat=2):
        lo = [-g if x == 0 else -g + 1 for x in (u, v, (u + v) % 16)]   # cell 0 holds one more value
        shift = lo[0] + lo[1] - (wrap if u + v >= 16 else 0)
        size = (g - lo[0] + 1, g - lo[1] + 1)
        total += pairs_at_most(*size, g - shift) - pairs_at_most(*size, lo[2] - 1 - shift)
    return total


def irwin_hall_middle(n):
    """The chance that a sum of n uniform values on (-1/2, 1/2) lies in (-1/2, 1/2)."""
    def cdf(x):
        return sum((-1) ** k * math.comb(n, k) * (x - k) ** n for k in range(n + 1) if x > k) / math.factorial(n)
    return cdf(Fraction(n + 1, 2)) - cdf(Fraction(n - 1, 2))


def rounding(c):
    g = 6
    a = np.arange(32 * g + 1)
    h = high(a, 32 * g + 1, g)
    direct = int(np.sum(high(a[:, None] + a[None, :], 32 * g + 1, g) == (h[:, None] + h[None, :]) % 16))
    keep = Fraction(no_carry(c["gamma2"], c["wrap"]), c["q"] ** 2)
    return [
        ("pairs with no carry mod 193, formula and direct count agree", str(no_carry(g, c["wrap"]) == direct), "True"),
        ("chance of a carry, two uniform pieces", f"{float(1 - keep):.4f}", "0.2500"),
        ("chance of a carry, 3 pieces", f"{float(1 - irwin_hall_middle(3)):.3f}", "0.333"),
        ("chance of a carry, 17 pieces", f"{float(1 - irwin_hall_middle(17)):.3f}", "0.677"),
        ("log2 of the chance of no carry in all of w, two pieces", f"{c['n2'] * lg(keep):.1f}", "-637.5"),
        ("the same for 17 pieces", f"{c['n2'] * lg(irwin_hall_middle(17)):.0f}", "-2504"),
    ]


# 2. The mass of one value of w1
def fresh_point(c):
    q, cell = c["q"], 2 * c["gamma2"] + 1
    full = Fraction(1)
    for i in range(c["cols"]):
        full *= 1 - Fraction(1, q ** (c["rows"] - i))
    plain, fine = c["n1"] * lg(Fraction(cell, 2 * c["gamma1"])), c["n2"] * lg(Fraction(cell, q))
    mass = math.ceil(fine) + 1                    # a regular matrix at most doubles the uniform mass
    pairs = 2 * c["log_calls"] + 1                # Q N (b + 1) with b = 1
    budget = pairs + c["log_factor"] + c["log_passes"]

    def term(log_list):
        a, b = -c["log_message"], log_list + c["log_passes"] + mass
        return pairs + max(a, b) + math.log2(1 + 2.0 ** -abs(a - b))
    return [
        ("log2 of the mass of w1 in one attempt, A of full rank", f"{plain:.1f}", "-1281.8"),
        ("log2 of the share of matrices that lack full rank", f"{lg(1 - full ** 256):.1f}", "-38.0"),
        ("log2 of the mass of w1 for a uniform w", f"{fine:.3f}", "-6143.996"),
        ("log2 of the mass of w1 in one attempt, A regular", f"{mass}", "-6142"),
        ("log2 of Q_s N_G (eps_M + K L eps) at Q_s = K = 2^64, N_G = 2^65, L = 2^10", f"{term(64):.1f}", "-127.0"),
        ("the same at K = 2^4096", f"{term(4096):.1f}", "-127.0"),
        ("the same at K = 2^6000", f"{term(6000):.1f}", "-3.0"),
        ("bits of a list that reaches chance 1/2 at F = 2^10", f"{-mass - budget - 1}", "5992"),
        ("the same in bytes", f"{(-mass - budget - 1) // 8}", "749"),
        ("the same in bits, from full rank alone", f"{math.floor(-plain) - budget - 1}", "1131"),
    ]


# 3. Hints
def window(c):
    return 2 * (c["gamma2"] - c["beta"]) - 1


def hint_values(x, c):
    """16 times the number of passing low parts on which c t0 = x sets a hint, summed over the 16 cells."""
    a, e = np.abs(x), c["hint_edge"]
    return np.where(x > 0, 16 * np.maximum(0, a - e), 15 * np.maximum(0, a - e + 1) + np.maximum(0, a - e))


def hint_formula(c):
    q, g, e = c["q"], c["gamma2"], c["gamma2"] - c["beta"] - 1
    r = (np.arange(16)[:, None] * 2 * g + np.arange(-e, e + 1)[None, :]) % q      # w - c s2 after its test
    top = high(r, q, g)
    points = (-200704, -5000, -198, -197, -196, 0, 196, 197, 198, 5000, 200704)
    agree = back = 0
    for x in points:
        h = make_hint(-x, r + x, q, g)
        agree += int(h.sum()) == int(hint_values(np.array(x), c))
        back += bool(np.all(use_hint(h, r + x, q, g) == top))
    return [
        ("low parts that pass the test, in each cell", f"{window(c)}", "523383"),
        ("values of c t0 at which the formula equals the direct count", f"{agree} of {len(points)}", "11 of 11"),
        ("values at which UseHint gives the high bits back", f"{back} of {len(points)}", "11 of 11"),
    ]


def hint_chances(c, rng, challenges):
    """For one key, the chance of a hint at each coefficient, one row for each challenge."""
    t0 = (rng.integers(0, c["q"], size=(c["rows"], 256)) + 4095) % 8192 - 4095
    i, j = np.arange(256)[:, None], np.arange(256)[None, :]
    shifts = np.concatenate([np.where(j >= i, 1.0, -1.0) * t[(j - i) % 256] for t in t0], axis=1)
    places = np.argsort(rng.random((challenges, 256)), axis=1)[:, :c["tau"]]
    ch = np.zeros((challenges, 256))
    np.put_along_axis(ch, places, rng.integers(0, 2, size=places.shape) * 2.0 - 1, axis=1)
    return hint_values(ch @ shifts, c) / (16.0 * window(c))


def over_by_sums(p, omega, terms=24):
    """The chance of more than omega hints, by Newton's identities on the odds."""
    odds, power, sums = p / (1 - p), 1.0, []
    for _ in range(terms):
        power = power * odds
        sums.append(power.sum(axis=1))
    e = [np.ones(len(p))]
    for m in range(1, omega + 1):
        e.append(sum((-1) ** k * e[m - 1 - k] * sums[k] for k in range(min(m, terms))) / m)
    return 1 - np.exp(np.log1p(-p).sum(axis=1)) * sum(e)


def over_by_steps(p, omega):
    """The same chance for each prefix of the columns, by adding one coefficient at a time."""
    dist = np.zeros((len(p), omega + 2))
    dist[:, 0] = 1
    tails = np.zeros((len(p), p.shape[1] + 1))
    for j in range(p.shape[1]):
        moved = dist[:, :-1] * p[:, j:j + 1]
        dist[:, :-1] -= moved
        dist[:, 1:] += moved
        tails[:, j + 1] = dist[:, -1]
    return tails


def norms_pass(c):
    return ((2 * (c["gamma1"] - c["beta"]) - 1) / (2 * c["gamma1"])) ** c["n1"] * (window(c) / (2 * c["gamma2"])) ** c["n2"]


def hint_share(c):
    rng = np.random.default_rng(1)
    share, mean = [], []
    for key in range(1500):
        p = hint_chances(c, rng, 40)
        over = over_by_sums(p, c["omega"])
        if key == 0:
            same = np.allclose(over, over_by_steps(p, c["omega"])[:, -1], rtol=1e-8, atol=0)
        share.append(over.mean())
        mean.append(p.sum(axis=1))
    share, mean, rate = np.array(share), np.array(mean), norms_pass(c)
    out = rate * share.mean()
    half = next(n for n in range(1, 10 ** 6) if np.mean((1 - rate * share) ** n) <= 0.5)
    return [
        ("two ways to count the tail agree", str(same), "True"),
        ("mean number of hints after the norm tests", f"{mean.mean():.1f}", "38.2"),
        ("largest mean for one key and challenge, of 60,000", f"{mean.max():.0f}", "42"),
        ("share of passing attempts with more than 55 hints, %", f"{100 * share.mean():.3f}", "0.380"),
        ("its standard error over 1,500 keys, %", f"{100 * share.std(ddof=1) / math.sqrt(len(share)):.3f}", "0.002"),
        ("chance that an attempt passes both norm tests", f"{rate:.4f}", "0.1954"),
        ("attempts for one stock signature", f"{1 / (rate - out):.2f}", "5.14"),
        ("log2 of the chance that an attempt shows too many hints", f"{math.log2(out):.1f}", "-10.4"),
        ("one attempt in about", f"{50 * round(1 / out / 50)}", "1350"),
        ("attempts until one is seen with chance 1/2, about", f"{round(half, -1)}", "950"),
    ]


# 4. Narrow responses
def log2_binomial(n, p, ks):
    logs = [math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1) + k * math.log(p) + (n - k) * math.log1p(-p)
            for k in ks]
    return (max(logs) + math.log(sum(math.exp(x - max(logs)) for x in logs))) / LOG2


def narrow(c):
    n, k, half = c["n1"], c["outer"], c["gamma1"] // 2
    p = math.erfc(half / c["sigma"] / math.sqrt(2))
    inner = Fraction(2 * (half + c["beta"]) + 1, 2 * c["gamma1"])
    return [
        ("coefficients above 2^18 in size at deviation 124,000, mean", f"{n * p:.0f}", "44"),
        ("log2 of the chance of more than 128 there", f"{log2_binomial(n, p, range(k + 1, n + 1)):.0f}", "-86"),
        ("log2 of the union bound for one attempt of the stock signer", f"{lg(math.comb(n, k) * inner ** (n - k)):.1f}", "-555.2"),
        ("log2 of the exact chance for a uniform nonce", f"{log2_binomial(n, float(1 - inner), range(k + 1)):.0f}", "-683"),
        ("log2 of the chance that two uniform pieces of full width stay in the box", f"{n * math.log2(3 / 4):.0f}", "-531"),
    ]


# 5. Locks
def older_bound(k, g, b):
    """The bound that counts the two kinds of points apart."""
    return min(max(j * g, (k - j) * b) for j in range(k + 1))


def lock_sizes(c):
    q, bits = c["q"], c["bits"]
    g1, g2 = (1 - c["window1"] / q) ** c["n1"], (1 - c["window2"] / q) ** c["n2"]
    b1, slack = 1 - g1, math.sqrt(q / 2)

    def mb(values):
        return f"{values * bits / 8e6:.0f}"
    rows = [
        ("share of points that pass the range test on z", f"{g1:.5f}", "0.61936"),
        ("share that fail it", f"{b1:.5f}", "0.38064"),
        ("root of q/2", f"{slack:.0f}", "2047"),
    ]
    for k, want in ((1, ("0.380", "9", "0.479", "12")), (8, ("3.042", "73", "3.832", "92")),
                    (9, ("3.422", "82", "4.311", "104")), (12, ("4.563", "110", "5.748", "138"))):
        erring, perfect = k * (q * (min(g1, b1) - 1e-4) - slack), k * c["n1"] * c["window1"]
        rows += [
            (f"k = {k}: least rows over q, errors on 1 point in 10,000", f"{math.floor(1000 * erring / q) / 1000:.3f}", want[0]),
            (f"k = {k}: the same in MB", mb(erring), want[1]),
            (f"k = {k}: rows over q of a lock that never errs, and of the chain lock", f"{perfect / q:.3f}", want[2]),
            (f"k = {k}: the same in MB", mb(perfect), want[3]),
        ]
    # Both tests. Fix the opened values outside a set J. On that slice the lock releases on a share u of at most g(J) and
    # hides on at least 1 - g(J), so it has k q min(u, 1 - g(J)) rows, and the rest passes with chance g1 g2 / g(J).
    k, both = 9, g1 * g2
    rate = both * c["hint_pass"]
    extra = max(range(c["n2"] + 1), key=lambda n: min(x := g1 * (1 - c["window2"] / q) ** n, 1 - x))
    even = g1 * (1 - c["window2"] / q) ** extra
    rows += [
        ("share of points that pass both range tests", f"{both:.5f}", "0.18599"),
        ("attempts for one signature, with the count of hints", f"{1 / rate:.2f}", "5.40"),
        ("k = 9: MB per signature, from the bound on z alone, all passes released", mb(k * (q * (b1 - 1e-4) - slack) / rate), "445"),
        ("k = 9: rows over q per signature, any passes released, J all values", f"{k * min(both, 1 - both) / both:.1f}", "9.0"),
        ("the same in MB", mb(k * q), "217"),
        ("k = 9: rows over q per signature, any passes released, J the values of z", f"{k * b1 / both:.1f}", "18.4"),
        ("the same in MB", mb(k * q * b1 / both), "444"),
        ("coefficients of the second test that bring g(J) nearest to 1/2", f"{extra}", "273"),
        ("k = 9: rows over q per signature with that J", f"{k * min(even, 1 - even) / both:.1f}", "24.2"),
        ("the same in MB", mb(k * q * min(even, 1 - even) / both), "583"),
        ("k = 9: rows over q per attempt with that J, all passes released", f"{k * min(even, 1 - even) / both * rate:.2f}", "4.48"),
        ("the same in MB", mb(k * q * min(even, 1 - even) / both * rate), "108"),
        ("slack of the mean over lines, 1/(4 (share G - share B)), on z alone", f"{1 / (4 * (g1 - b1)):.2f}", "1.05"),
        ("largest share of these bounds that the slack takes beyond the opened values, %",
         f"{100 * k * slack / (k * q * (0.5 - k / (4 * (c['n1'] + c['n2'])))):.2f}", "0.05"),
        ("rows over q of chains for both range tests, for one value of the key",
         f"{(c['n1'] * c['window1'] + c['n2'] * c['window2']) / q:.2f}", "1.68"),
    ]
    return rows


def rank(m, p):
    m, r = [row[:] for row in m], 0
    for col in range(len(m[0]) if m else 0):
        pivot = next((i for i in range(r, len(m)) if m[i][col] % p), None)
        if pivot is None:
            continue
        m[r], m[pivot] = m[pivot], m[r]
        inv = pow(m[r][col], -1, p)
        for i in range(r + 1, len(m)):
            f = m[i][col] * inv % p
            m[i] = [(a - f * b) % p for a, b in zip(m[i], m[r])]
        r += 1
    return r


def gap(m, theta, p):
    return rank(m + theta, p) - rank(m, p)


def chain(k, fails, x):
    """The chain lock at the point x, where coordinate l fails on the values fails[l]."""
    places = [(i, l, j) for i in range(k) for l in range(len(fails)) for j in range(len(fails[l]))]
    m = [[(x[l] - fails[l][j]) * (o == (i, l, j)) + (o == (i, l, j + 1)) for o in places] for i, l, j in places]
    return m, [[int(o[0] == i and o[2] == 0) for o in places] for i in range(k)]


def times(a, b, p):
    return [[sum(x * y for x, y in zip(row, col)) % p for col in zip(*b)] for row in a]


def random_lock(rng, p):
    """A lock on one line: chains with failing sets of their own for each value of the key, or sparse random rows,
    with rows and secrets mixed by random constant matrices. Returns rows, degree and the gap at each point."""
    k, degree = rng.randint(2, 3), 1
    if rng.random() < 0.5:
        common = rng.sample(range(p), rng.randint(1, p // 2))
        sets = [common if rng.random() < 0.7 else rng.sample(range(p), rng.randint(1, 3)) for _ in range(k)]
        d = sum(map(len, sets))
        start = [sum(map(len, sets[:i])) for i in range(k)]
        theta = [[int(j == start[i]) for j in range(d)] for i in range(k)]

        def at(t):
            return [[(t - s[j]) * (o == start[i] + j) + (o == start[i] + j + 1 and j + 1 < len(s)) for o in range(d)]
                    for i, s in enumerate(sets) for j in range(len(s))]
        rows = d
    else:
        rows, d, degree = rng.randint(1, 5), rng.randint(k, 6), rng.randint(1, 3)
        roots = [[[rng.randrange(p) for _ in range(rng.randint(0, degree))] if rng.random() < 0.5 else None
                  for _ in range(d)] for _ in range(rows)]
        theta = [[int(i == j) for j in range(d)] for i in range(k)]

        def at(t):
            return [[0 if e is None else math.prod(t - a for a in e) for e in row] for row in roots]
    kept = rows if rng.random() < 0.7 else rng.randint(1, rows)
    left = [[rng.randrange(p) for _ in range(rows)] for _ in range(kept)]
    right = [[rng.randrange(p) for _ in range(d)] for _ in range(d)]
    theta = times(theta, right, p)
    return k, kept, degree, [gap(times(times(left, at(t), p), right, p), theta, p) for t in range(p)]


def lock_toys(c):
    rng = random.Random(3)
    cases = tight = broken = beats = 0
    for _ in range(1500):
        k, rows, degree, gaps = random_lock(rng, rng.choice((5, 7, 11)))
        for g, b in itertools.combinations(range(k + 1), 2):
            released, hidden = sum(x <= g for x in gaps), sum(x >= b for x in gaps)
            need = c["claim"] * (b - g) * min(released, hidden)
            cases += need > 0
            tight += need == degree * rows and b - g > 1
            broken += need > degree * rows
            beats += need > older_bound(b - g, released, hidden)
    # Over all lines a + t v, the mean of min(X_G, X_B) is at least q min(shares) - 1/(4 |difference of the shares|).
    plane, low = list(itertools.product(range(7), repeat=2)), 0
    for _ in range(200):
        points = rng.sample(plane, 49)
        n, m = sorted(rng.sample(range(1, 49), 2))
        small, large = (set(points[:n]), set(points[m:])) if n < 49 - m else (set(points[m:]), set(points[:n]))
        if len(small) == len(large):
            continue
        lines = [[((a + t * v) % 7, (b + t * w) % 7) for t in range(7)] for (a, b) in plane for (v, w) in plane]
        mean = Fraction(sum(min(sum(x in small for x in s), sum(x in large for x in s)) for s in lines), len(lines))
        low += mean < Fraction(7 * len(small), 49) - c["mean_slack"] * Fraction(49, len(large) - len(small))
    p, k, fails = 13, 2, ([0, 1, 2], [5, 6, 7])
    right = all(gap(*chain(k, fails, x), p) == (k if any(x[l] in fails[l] for l in range(2)) else 0)
                for x in itertools.product(range(p), repeat=2))
    line = [gap(*chain(k, fails, (t, (t + 2) % p)), p) for t in range(p)]
    released, hidden = line.count(0), line.count(k)
    return [
        ("toy locks and pairs g < b with points of both kinds", f"{cases}", "2163"),
        ("cases with b - g > 1 that meet the bound on a line with equality", f"{tight}", "179"),
        ("cases in which it is above the bound that counts the kinds apart", f"{beats}", "207"),
        ("cases in which it fails", f"{broken}", "0"),
        ("pairs of sets in a plane mod 7, of 200, with a mean over lines below its bound", f"{low}", "0"),
        ("a chain lock mod 13 on two values, k = 2, is right at all 169 points", str(right), "True"),
        ("its rows, the bound on a line, and the bound that counts the kinds apart",
         f"{len(chain(k, fails, (0, 0))[0])}, {c['claim'] * k * min(released, hidden)}, {older_bound(k, released, hidden)}", "12, 12, 7"),
    ]


# 6. An open w inside the set of stock signatures
def open_commitment(c):
    """The parties open w plus a mask e, so z' = e + c s2 is public on a pass. A stock signature needs the low part
    of the opened value, less z', inside the signer's test."""
    g, beta, n = c["gamma2"], c["beta"], c["n2"]
    top = 60000
    e = np.arange(-top, top + 1)
    inside = (np.minimum(g, e + g - beta - 1) - np.maximum(-g + 1, e - g + beta + 1) + 1) / (2 * g)
    on_z = -c["n1"] * math.log1p(-c["window1"] / c["q"])
    sums = np.concatenate([[0], np.cumsum(inside)])

    def box(width):
        s = width - beta
        return -n * math.log((2 * s + 1) / (2 * width + 1)), -n * math.log((sums[top + s + 1] - sums[top - s]) / (2 * s + 1))
    width = min(range(2000, top, 50), key=lambda w: sum(box(w)))
    shift = math.sqrt(n * c["tau"] * c["eta"] * (c["eta"] + 1) / 3)      # the root mean square of the norm of c s2

    def tail_point(bits):
        lo, hi = 0.0, 40.0
        for _ in range(60):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if math.erfc(mid / math.sqrt(2)) / 2 > 2.0 ** -bits else (lo, mid)
        return hi

    def gauss(sigma, t):
        weight = np.exp(-(e / sigma) ** 2 / 2)
        b = shift / sigma
        return t * b + b * b / 2, -n * math.log(float(weight @ inside / weight.sum()))
    rows = [
        ("box mask: best half-width", f"{width}", "14350"),
        ("box mask: nats lost to the test that hides c s2, and to the cell", "%.1f, %.1f" % box(width), "21.1, 21.5"),
        ("box mask: log2 of the pass rate, with the test on z", f"{-(sum(box(width)) + on_z) / LOG2:.1f}", "-62.2"),
        ("root mean square of the norm of c s2", f"{shift:.0f}", "708"),
    ]
    for bits, want in ((64, ("1700", "3.9, 4.6", "-12.9")), (128, ("2000", "4.7, 5.3", "-15.1"))):
        t = tail_point(bits)
        sigma = min(range(500, 6000, 50), key=lambda s: sum(gauss(s, t)))
        rows += [
            (f"Gaussian mask, one joint test with error 2^-{bits}: best deviation", f"{sigma}", want[0]),
            ("nats lost to the test, and to the cell", "%.1f, %.1f" % gauss(sigma, t), want[1]),
            ("log2 of the pass rate, with the test on z", f"{-(sum(gauss(sigma, t)) + on_z) / LOG2:.1f}", want[2]),
        ]
    return rows


# 7. Near the stock distribution
def distance(c):
    """E[p (share_j - delta)] <= n ((j + 1)(j + 2) a / W + (j + 1) out), where share_j is the share of stock signatures
    with a coefficient within j of the edge, and a is 8/q for z and 16/q for the low bits."""
    q, w, p = c["q"], c["mask"], c["pass_rate"]
    rows = []
    for name, n, size, a, want in (("z", c["n1"], 2 * (c["gamma1"] - c["beta"]) - 1, 8 / q, ("-11.5", "-24.8")),
                                   ("the low bits", c["n2"], window(c), 16 / q, ("-10.2", "-23.8"))):
        def share(j):
            return 1 - (1 - 2 * (j + 1) / size) ** n

        def term(j):
            return n * (j + 1) * (j + 2) * a / w
        far = max(share(j) - term(j) / p for j in range(w))
        out = max((p * (share(j) - 2.0 ** -20) - term(j)) / (n * (j + 1)) for j in range(w))
        rows += [(f"mask of 9 values on {name}: log2 of the least distance if nothing outside is shown",
                  f"{math.log2(far):.1f}" if far > 0 else "none", want[0]),
                 (f"mask of 9 values on {name}: log2 of the least chance outside at distance 2^-20",
                  f"{math.log2(out):.1f}" if out > 0 else "none", want[1])]
    size = 2 * (c["gamma1"] - c["beta"]) - 1
    gyre = max(1 - (1 - 2 * (j + 1) / size) ** c["n1"] - c["n1"] * (j + 1) * (j + 2) * 8 / q / 576 / 0.185 for j in range(576))
    rows.append(("least distance for a mask of 576 values on z at pass rate 0.185", f"{gyre:.2f}", "0.10"))
    for width, want in ((9, "-6.7"), (576, "-1.6")):
        even = max(1 - (1 - 2 * (j + 1) / size) ** c["n1"] - c["n1"] * (j + 1) * (j + 2) / width / (size + 1 - width)
                   for j in range(width))
        rows.append((f"log2 of the least distance for a mask of {width} values, passes spread evenly", f"{math.log2(even):.1f}", want))
    # The step behind the bound in a small model: V uniform, the mask uniform on W neighbours, the value V - m, edge 40.
    holds = True
    for width, first, j, safe in itertools.product((2, 3, 8, 9), (-4, 0, -8), (0, 1, 5, 12), (True, False)):
        masks, mass = range(first, first + width), Fraction(1, 121 * width)
        kept = [v for v in range(-60, 61) if not safe or all(abs(v - m) <= 40 for m in masks)]
        band = sum(mass for v in kept for m in masks if 40 - j <= abs(v - m) <= 40)
        outside = sum(mass for v in kept for m in masks if abs(v - m) > 40)
        holds &= c["claim"] * band <= (j + 1) * (j + 2) * mass + (j + 1) * outside
    return rows + [("the step on one coefficient holds in 96 small cases", str(holds), "True")]


# 8. The guess of the answered request
def tokens(c):
    offers = c["log_offers"]
    challenges = lg(math.comb(256, c["tau"]) * 2 ** c["tau"])
    one = math.log2(2.0 ** -challenges + 15 * 2.0 ** -384)
    worst = max(offers * (nu + 1) - 256 * (nu - m) + 2 for m in range(2, 200) for nu in [c["slope"] * m + 10])
    short = (c["n1"] + c["n2"]) * math.log2(4 * 1100 + 1) - c["n2"] * math.log2(c["q"])
    return [
        ("log2 of the number of challenges", f"{challenges:.2f}", "225.35"),
        ("log2 of the chance that 16 of 2^198 points share a challenge", f"{16 * offers - lg(math.factorial(16)) + 15 * one:.1f}", "-256.4"),
        ("largest exponent 256 m + 200 - 58 nu0 over 2 <= m < 200", f"{worst}", "-448"),
        ("2^n / n! is at most 2, and b 2^(1 - b) at most 1",
         str(all(2 ** n <= 2 * math.factorial(n) and n * 2 <= 2 ** n for n in range(1, 200))), "True"),
        ("log2 of the volume count of kernel vectors with coefficients up to 2,200", f"{short:.0f}", "-1242"),
    ]


GROUPS = [
    ("Rounding", rounding, [("q = 32 gamma2 with no extra residue", dict(wrap=0)), ("1,280 coefficients", dict(n2=1280))]),
    ("The mass of w1", fresh_point, [("cells of the width of ML-DSA-44", dict(gamma2=95232)), ("16-byte messages", dict(log_message=128)),
                                     ("a square matrix", dict(rows=5))]),
    ("The chance of a hint", hint_formula, [("edge 196 on both sides", dict(hint_edge=196))]),
    ("Too many hints", hint_share, [("a limit of 60 hints", dict(omega=60)), ("challenges of weight 39", dict(tau=39))]),
    ("Narrow responses", narrow, [("deviation 200,000", dict(sigma=200000)), ("256 outer coefficients", dict(outer=256))]),
    ("Locks at ML-DSA-65", lock_sizes, [("a window of 8 beta", dict(window1=1568)), ("values of 32 bits", dict(bits=32))]),
    ("Locks on small fields", lock_toys, [("the claim times 9/8", dict(claim=Fraction(9, 8))), ("no slack", dict(mean_slack=0))]),
    ("An open w", open_commitment, [("beta = 150", dict(beta=150)), ("eta = 2", dict(eta=2))]),
    ("Near the stock distribution", distance, [("a mask of 32 values", dict(mask=32)), ("the step times 2", dict(claim=Fraction(2)))]),
    ("The guess of the request", tokens, [("nu0 = 4 m + 10", dict(slope=4)), ("2^220 offers", dict(log_offers=220))]),
]


def main():
    wrong = []
    for title, figures, controls in GROUPS:
        print(f"{title}")
        for name, value, want in figures(BASE):
            print(f"  {name}: {value}")
            wrong += [(name, value, want)] * (value != want)
        if "--controls" in sys.argv:
            for name, change in controls:
                failed = [n for n, value, want in figures(dict(BASE, **change)) if value != want]
                print(f"  control, {name}: {len(failed)} figures fail")
                wrong += [("control", name, "no figure failed")] * (not failed)
    assert not wrong, wrong


if __name__ == "__main__":
    main()
