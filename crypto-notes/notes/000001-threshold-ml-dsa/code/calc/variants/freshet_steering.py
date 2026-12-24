# Freshet: the chance that a view needs more than 55 hints, on the 8,192 real shifts, with real keys and real challenges.
# It serves the last column of Table 1 in proofs/freshet.md and the rates under wider noise in its section 6.
# A draw is a matrix A, a key t = A s1 + s2, a commitment w on the grid of a body, and the shift that the rule of code/freshet/src/steer.rs picks.
# Given a challenge c, the term c (t0 - s2) is exact and the chance of more than 55 hints is an exact sum. The mean over c is sampled by
# annealed importance sampling, whose mean is the true one. Parts 4 and 5 hold it against played views and plain means.
# Ideal: w is uniform, key lots are rounded normal values, the rest of the hidden noise (second parts of f + 1 nonce lots and f + 1 roundings)
# is normal and independent over places, and places over five deviations from an edge need no hint. Widths come from freshet.out.
# Run: python3 code/calc/run.py variants/freshet_steering.py
import hashlib, io, json, os, re
from math import erfc, exp, log, log2, sqrt
from multiprocessing import Pool
import numpy as np
from numba import njit
from scipy.optimize import brentq
from scipy.special import ndtr
from _mldsa_plain import Q, GAMMA2, OMEGA, TAU, ExpandA, LowBits, Power2Round, matvec, rej_q

HERE = os.path.dirname(os.path.abspath(__file__))
S1, S2 = 90.5, 40.5                      # widths of a key lot (Table 1)
SAFE = 32768 - 5900                      # steer.rs
REACH, STEPS, MOVES, GRID = 5.0, 100, 30, 64
DRAWS, RUNS = 4000, 4                    # draws for a row, and annealed runs for a draw


@njit(cache=True)
def phase(x):
    return ((x << 20) // (Q - 1)) & 0xFFFF


@njit(cache=True)
def turn(p, g):
    """X^g p modulo q, for g below 512."""
    out = np.empty_like(p)
    for i in range(p.shape[0]):
        for j in range(256):
            e = (j + g) % 512
            out[i, e % 256] = p[i, j] if e < 256 else (Q - p[i, j]) % Q
    return out


@njit(cache=True)
def steer(w, first, second):
    """The exponents a and b that Steer::entry picks among 512 times 16 shifts."""
    turned = np.empty((6, 768), np.int32)
    for i in range(6):
        for j in range(256):
            x = phase(first[i, j])
            turned[i, j], turned[i, 256 + j], turned[i, 512 + j] = x, (65536 - x) & 0xFFFF, x
    least, found = 1 << 62, (0, 0)
    at = np.empty((6, 256), np.int32)
    for b in range(16):
        moved = (w + turn(second, b)) % Q
        for i in range(6):
            for j in range(256):
                at[i, j] = phase(moved[i, j])
        for a in range(512):
            score = 0
            for i in range(6):
                for j in range(256):
                    s = (at[i, j] + turned[i, 512 - a + j]) & 0xFFFF
                    over = max(min(s, 65536 - s) - SAFE, 0) >> 3
                    score += over * over
            if score < least:
                least, found = score, (a, b)
    return found


@njit(cache=True)
def challenge(places, signs):
    for i in range(256):
        places[i] = i
    for i in range(TAU):
        j = i + np.random.randint(256 - i)
        places[i], places[j] = places[j], places[i]
        signs[i] = 1.0 - 2.0 * np.random.randint(2)


@njit(cache=True)
def product(rows, places, signs, gap, x):
    """x = the push of c (t0 - s2) toward the near edge, less the distance to it."""
    x[:] = -gap
    for i in range(TAU):
        row = rows[places[i]]
        for n in range(len(x)):
            x[n] += signs[i] * row[n]


@njit(cache=True)
def tail(x, sigma, m):
    """The exact chance that more than m places cross, where place j crosses with the chance that the noise exceeds -x[j]."""
    d = np.zeros(m + 2)
    d[0] = 1.0
    for u in x:
        p = 0.5 * erfc(-u / sigma / sqrt(2.0))
        if p > 1e-18:
            d[m + 1] += d[m] * p
            for k in range(m, 0, -1):
                d[k] = d[k] * (1 - p) + d[k - 1] * p
            d[0] *= 1 - p
    return d[m + 1]


@njit(cache=True)
def tilt(x, scale, table):
    """An upper bound on the logarithm of the mean of exp(lam * hints) given c, read from a table."""
    g, top = 0.0, len(table) - 1
    for u in x:
        g += table[min(max(int(u * scale + top / 2), 0), top)]
    return g


@njit(cache=True)
def annealed(rows, gap, sigma, m, table, runs, seed):
    """Each run starts at a uniform challenge and moves it toward many hints. Gives the estimates, and the same with no weights."""
    np.random.seed(seed)
    places, signs = np.empty(256, np.int64), np.empty(TAU)
    x, y = np.empty(len(gap)), np.empty(len(gap))
    out, bare = np.empty(runs), np.empty(runs)
    for r in range(runs):
        challenge(places, signs)
        product(rows, places, signs, gap, x)
        g, weight = tilt(x, GRID / sigma, table), 0.0
        for k in range(1, STEPS + 1):
            weight += g / STEPS
            for _ in range(MOVES):
                i, j = np.random.randint(TAU), TAU - 1 + np.random.randint(257 - TAU)
                j = i if j < TAU else j                  # the same place, or one of the 207 empty ones
                s = 1.0 - 2.0 * np.random.randint(2)
                old, new = rows[places[i]], rows[places[j]]
                for n in range(len(x)):
                    y[n] = x[n] - signs[i] * old[n] + s * new[n]
                h = tilt(y, GRID / sigma, table)
                if log(1.0 - np.random.random()) < (h - g) * k / STEPS:
                    x, y, g, signs[i] = y, x, h, s
                    places[i], places[j] = places[j], places[i]
        bare[r] = tail(x, sigma, m)
        out[r] = bare[r] * exp(weight - g)
    return out, bare


@njit(cache=True)
def plain(rows, gap, sigma, m, table, lam, count, seed):
    """The plain mean over uniform challenges, and its standard error. A challenge whose bound lies under 2^-38 counts as 0."""
    np.random.seed(seed)
    places, signs, x = np.empty(256, np.int64), np.empty(TAU), np.empty(len(gap))
    one = two = 0.0
    for _ in range(count):
        challenge(places, signs)
        product(rows, places, signs, gap, x)
        if tilt(x, GRID / sigma, table) - lam * (m + 1) > -38 * log(2.0):
            t = tail(x, sigma, m)
            one, two = one + t, two + t * t
    return one / count, sqrt((two / count - (one / count) ** 2) / count)


@njit(cache=True)
def high(r):
    r1 = (r % Q + GAMMA2 - 1) // (2 * GAMMA2)
    return r1 % 16


@njit(cache=True)
def played(v, key, lots, width, step, m, count, seed):
    """Views played on all 1,536 places, in integers, with uniform roundings. Gives the number of views with more than m hints."""
    np.random.seed(seed)
    places, signs, over = np.empty(256, np.int64), np.empty(TAU), 0
    for _ in range(count):
        challenge(places, signs)
        hints = 0
        for i in range(6):
            for j in range(256):
                e = np.random.normal() * width * sqrt(lots)
                for _ in range(lots):
                    e += (np.random.random() - 0.5) * step
                x = v[i, j] - int(round(e))
                for n in range(TAU):
                    k = j - places[n]
                    x += int(signs[n]) * (key[i, k] if k >= 0 else -key[i, k + 256])
                hints += high(x) != high(v[i, j])
        over += hints > m
    return over


def table_of(lam):
    """log(1 + p (exp(lam) - 1)) on a grid of 1/64 deviation, each entry at the upper end of its step."""
    return np.log1p(ndtr((np.arange(16 * GRID + 1) + 1) / GRID - 8) * (exp(lam) - 1))


class Draw:
    def __init__(self, n, number, wider=1.0, steered=True):
        self.lots, y2, hidden = ROWS[n]
        self.width, self.step = y2, Q / 2 ** (13 if self.lots <= 9 else 14)
        assert abs(sqrt(self.lots * (y2**2 + TAU * S2**2 + self.step**2 / 12)) - hidden) < 1
        rng = np.random.default_rng([n, number])
        a = ExpandA.__wrapped__(rng.bytes(32))
        s1, s2 = (np.rint(rng.normal(0, s * sqrt(self.lots), (k, 256))).astype(np.int64) for s, k in ((S1, 5), (S2 * wider, 6)))
        self.key = Power2Round(matvec(a, s1) + s2)[1] - s2
        w = np.floor(rng.integers(0, round(Q / self.step), (6, 256)) * self.step + 0.5).astype(np.int64)
        first, second = np.ascontiguousarray(a[:, 0]), np.ascontiguousarray(a[:, 1])
        g = steer(w, first, second) if steered else (0, 0)
        self.v = (w + turn(first, g[0]) + turn(second, g[1])) % Q
        low = LowBits(self.v).reshape(-1)
        self.sigma = wider * sqrt(self.lots * (y2**2 + self.step**2 / 12))
        self.total = sqrt(self.sigma**2 + TAU * np.mean(self.key.astype(float) ** 2))
        near = np.flatnonzero(GAMMA2 - np.abs(low) < REACH * self.total)
        self.gap = (GAMMA2 - np.abs(low[near])).astype(float)
        both = np.concatenate([-self.key, self.key], 1)     # coefficient j of X^g k stands at 256 + j - g
        self.rows = np.array([both[near // 256, 256 + near % 256 - g] for g in range(256)]) * np.where(low[near] < 0, -1.0, 1.0)
        self.seed = int(rng.integers(2**31))

    def aim(self, m):
        """The table for the tilt at which independent places would give m + 1 hints in the mean."""
        p = ndtr(-self.gap / self.total)
        lam = brentq(lambda t: (p / (p + (1 - p) * exp(-t))).sum() - (m + 1), 0, 9)
        return table_of(lam)

    def hints(self):
        """The mean number of hints, with c (t0 - s2) taken as normal."""
        return ndtr(-self.gap / self.total).sum()


def one(job):
    d = Draw(*job)
    out, bare = annealed(d.rows, d.gap, d.sigma, OMEGA, d.aim(OMEGA), RUNS, d.seed)
    return out.mean(), bare.mean(), d.hints()


def versus_play(job):
    n, number, m = job
    d = Draw(n, number)
    return annealed(d.rows, d.gap, d.sigma, m, d.aim(m), 200, d.seed)[0].mean(), played(d.v, d.key, d.lots, d.width, d.step, m, 5000, d.seed + 1)


def versus_plain(job):
    n, number, count = job
    d = Draw(n, number)
    out = annealed(d.rows, d.gap, d.sigma, OMEGA, d.aim(OMEGA), 1000, d.seed)[0]
    return out.mean(), out.std() / sqrt(len(out)), *plain(d.rows, d.gap, d.sigma, OMEGA, table_of(2.5), 2.5, count, d.seed + 1)


def same_picks():
    """How many of the shifts in the report of the crate this rule picks too, and how many with the two columns exchanged."""
    report = read("../../freshet/runs/shifts.txt")
    a = ExpandA(bytes.fromhex(re.search(r"rho (\w+)", report)[1]))
    first, second, same, wrong = np.ascontiguousarray(a[:, 0]), np.ascontiguousarray(a[:, 1]), 0, 0
    picks = [tuple(map(int, x)) for x in re.findall(r"seed (\d+) shift (\d+)", report)]
    for k, shift in picks:
        w = np.array([rej_q(io.BytesIO(hashlib.shake_128(bytes([k] * 32 + [0, i])).digest(1680))) for i in range(6)])
        same += steer(w, first, second) == (shift % 512, shift // 512)
        wrong += steer(w, second, first) == (shift % 512, shift // 512)
    return same, len(picks), wrong


def read(name):
    return open(os.path.join(HERE, name)).read()


ROWS = {}
for line in read("freshet.out").splitlines():
    if found := re.fullmatch(r"(\d+) (\d+) \d+ \d+ \d+ \| \d+ \d+ (\d+) (\d+) .*", line):
        n, f, y2, hidden = map(int, found.groups())
        ROWS.setdefault(n, (f + 1, y2, hidden))            # the first row of an N has the span of the specification
rows = map(json.loads, read("../../../benchmarks/rows/freshet.jsonl").splitlines())
MEASURED = {r["setting"]["n"]: (r["value"], r["runs"]) for r in rows if r["what"] == "hints"}
bits = lambda x: (log2(np.mean(x)), np.std(x) / sqrt(len(x)) / np.mean(x) / log(2))

if __name__ == "__main__":
    picks = same_picks()
    print("0. The rule picks %d of the %d shifts in code/freshet/runs/shifts.txt | control, columns exchanged: %d" % picks)
    assert picks[0] == picks[1] > picks[2]
    with Pool() as pool:
        print(f"1. {DRAWS} draws for a row, {RUNS} annealed runs for a draw; errors are standard errors over draws")
        print("N | hidden | mean hints; measured on the code (views) | log2 failure | largest share of a draw | control, no weights")
        for n in ROWS:
            out = np.array(pool.map(one, [(n, k) for k in range(DRAWS)]))
            seen = "%.1f (%d)" % MEASURED[n] if n in MEASURED else "none"
            print(n, "|", ROWS[n][2], "| %.1f;" % out[:, 2].mean(), seen, "| %.2f +- %.2f" % bits(out[:, 0]),
                  "| %.2f | %.1f" % (out[:, 0].max() / out[:, 0].sum(), log2(out[:, 1].mean())))
            assert n not in MEASURED or abs(out[:, 2].mean() - MEASURED[n][0]) < 2     # a measured row has one key and 256 views
        print("2. Hidden noise 1.25 times wider: N | log2 failure")
        for n in (25, 37, 100):
            print(n, "| %.2f +- %.2f" % bits(np.array(pool.map(one, [(n, k, 1.25) for k in range(DRAWS)]))[:, 0]))
        flat = np.array(pool.map(one, [(25, k, 1.0, False) for k in range(100)]))
        print("3. Control, no steering at N = 25: mean hints %.1f, log2 failure %.1f +- %.1f" % (flat[:, 2].mean(), *bits(flat[:, 0])))
        assert abs(flat[:, 2].mean() - MEASURED[25][0]) > 5
        print("4. Against views played in integers, 16 draws of 5,000 views: N, bound on hints | annealed | played")
        for n, m in ((4, 38), (25, 40), (128, 44)):
            out = np.array(pool.map(versus_play, [(n, k, m) for k in range(16)]))
            rate, error = out[:, 1].sum() / 80000, sqrt(out[:, 1].sum()) / 80000
            print(n, m, "| %.5f | %.5f +- %.5f" % (out[:, 0].mean(), rate, error))
            assert abs(out[:, 0].mean() - rate) < 4 * error
        print("5. Against the plain mean over uniform challenges at 55 hints, in units of 2^-24: N, draw, challenges | annealed, 1,000 runs | plain")
        jobs = [(n, k, 4000000) for n in (25, 37) for k in range(4)]
        for job, out in zip(jobs, pool.map(versus_plain, jobs, 1)):
            print(*job, "| %.2f +- %.2f | %.2f +- %.2f" % tuple(x * 2**24 for x in out))
            assert abs(out[0] - out[2]) < 4 * sqrt(out[1] ** 2 + out[3] ** 2)
