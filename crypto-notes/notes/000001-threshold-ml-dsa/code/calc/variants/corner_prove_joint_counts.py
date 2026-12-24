#!/usr/bin/env python3
"""Counts behind the bounds on rounds for a joint test on proved scores (proofs/lower-bounds/joint-rounds.md, sections 1, 2 and 4).
Run: python3 corner_prove_joint_counts.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute)
"""
import itertools
import random
import sys
from fractions import Fraction
from math import ceil, e as EULER, floor, lcm, prod

from _corner_prove_joint import *
from _sized_samples import SALT, ZED, counts, levered, often, smp

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)


def rank(m, p):
    m, r = [list(x) for x in m], 0
    for c in range(len(m[0])):
        k = next((i for i in range(r, len(m)) if m[i][c] % p), None)
        if k is None:
            continue
        m[r], m[k] = m[k], m[r]
        inv = pow(m[r][c], -1, p)
        for i in range(len(m)):
            if i != r and m[i][c] % p:
                f = m[i][c] * inv
                m[i] = [(a - f * b) % p for a, b in zip(m[i], m[r])]
        r += 1
    return r


print("1. A linear lock on the window")
p, bad = 101, list(range(20, 27))
chain = lambda x, zs: [[(x - z) * (j == i) + (j == i + 1) for j in range(len(zs))] for i, z in enumerate(zs)]
gap = lambda m: rank(m + [[1] + [0] * (len(m[0]) - 1)], p) - rank(m, p)
part = [[a - b for a, b in zip(u, v)] for u, v in zip(chain(1, bad), chain(0, bad))]
check("a chain over 101 elements hides on 7 points, and the part that reads the sum has rank 7", [x for x in range(p) if gap(chain(x, bad))] == bad and rank(part, p) == 7)
check("a chain with six rows hides on six points only (control)", sum(gap(chain(x, bad[:6])) for x in range(p)) == 6)
r = ROWS[68]
tau, bound, big, n, h, b = shape(r)
level, sd, unit = r.level / 1000, big * sqrt(r.signers), log(2) / (3 * 2 ** 37)
low = level + 3 * sd  # sums from three deviations under zero up to the level fail
for name, step, window in (("Glaze's unit", unit, W), ("2^25 steps on Glaze's circle of 27.7 nats", 27.7 / 2 ** 25, W), ("the deviation of one entry of a latent", big / sqrt(tau), 1.0)):
    pts = int(min(low, window) / step)
    print("   step %s (%.2g nat), window %.1f: %.3g points; rows %.3g in all, %.3g at a signer (%.3g kB); prepared values %.3g" % (name, step, window, pts, 85 * pts, 5 * pts, 5 * pts * 5.5e-3, 256 * 85 * pts))
least = int(1.0 / (big / sqrt(tau)))
rnd, rows_ = np.random.default_rng(1), []
while len(rows_) < 300:
    c = np.zeros(N, int); c[rnd.choice(N, tau, replace=False)] = rnd.choice([-1, 1], tau)
    if admissible(c[None, :].astype(float), tau, bound)[0][0]:
        rows_.append([int(x) for x in c])
check("differences of admissible challenges have rank 256 modulo a prime", rank([[a - b for a, b in zip(x, rows_[0])] for x in rows_[1:]], 2 ** 31 - 1) == 256)
check("the last grid has 122 points at a window of 1.0", least == 122)
print("   for each pass, at any window on the last grid: %.2g prepared values or more" % (256 * 85 * exp(level) / (big / sqrt(tau))))

print("2. Eager proofs against rounds. row | chance a that an attempt passes and signs | eager attempts, at least, for means of 3.1, 3.2, 3.5, 3.8 rounds | B for an attempt, a proof, an answer | least kB sent at these prices (attempts; proofs) for means of 3.1, 3.2, 3.5, 4, 4.3, 5, 6.4")
def hull(a, price):
    att, prf, ans = price
    top, pts = int(12 / a) + 2, []
    grid = sorted({int(round(x)) for x in np.concatenate([np.arange(0, 40), np.geomspace(40, max(top, 41), 160)])})
    for ne, nl in itertools.product(grid, grid):
        if 0 < ne + nl <= top:
            he, hh = 1 - (1 - a) ** ne, 1 - (1 - a) ** (ne + nl)
            pts.append(((2 + he + 2 * (hh - he)) / hh, (att * (ne + nl) + prf * (ne + hh - he)) / hh + ans, (ne + nl) / hh, (ne + hh - he) / hh))
    pts.sort()
    low_ = []
    for x in pts:
        while len(low_) > 1 and (low_[-1][1] - low_[-2][1]) * (x[0] - low_[-2][0]) >= (x[1] - low_[-2][1]) * (low_[-1][0] - low_[-2][0]):
            low_.pop()
        if not low_ or x[1] < low_[-1][1]:
            low_.append(x)
    return lambda m: [float(np.interp(m, [y[0] for y in low_], [y[i] for y in low_])) for i in (1, 2, 3)]
got = {}
for no in (68, 65, 49, 57, 58, 50):
    r = ROWS[no]
    a = float(sized.batch(r, 1, 1)[0])
    blocks = max(x for x in range(1, 1500) if levered(r, r.k, x, 1, False, 1))
    pool_, each = levered(r, r.k, blocks, 1, False, 1)[:2]
    listed, handed = smp.proof(sum(counts(r)[:3]), 4)
    price = (pool_[0] / (blocks * r.k) + 352 * r.fmt.k + 5.5, listed + ZED + SALT + (r.t - 1) * handed, 640 * r.fmt.l)
    f = hull(a, price)
    got[no] = (a, price, f)
    print("%d %s | %.4f | %s | %.0f, %.0f, %.0f | %s" % (no, r.name, a, ", ".join("%.1f" % (floor(10 * log(1 / (m - 3)) / -log(1 - a)) / 10) for m in (3.1, 3.2, 3.5, 3.8)), *price,
          ", ".join("%d (%.0f; %.1f)" % (f(m)[0] // 1e3, *f(m)[1:]) for m in (3.1, 3.2, 3.5, 4, 4.3, 5, 6.4))), flush=True)
y = often(ROWS[68], 7.5, js=range(1, 6), lever=True)
check("the model of prices returns 60; 100 in 6.4 rounds on row 68, and the hull lies under it a round earlier", "%.0f; %.0f (%.1f)" % (y["cost"][0] / 1e3, y["cost"][1] / 1e3, y["rounds"]) == "60; 100 (6.4)" and got[68][2](5.4)[0] < y["cost"][0])


def play(a, price, plan, runs, rng):
    """A schedule by lot. plan gives, for each round of a Reveal, the eager and lazy attempts, and then the rounds from one block to the next. A hit ends the run with its block, so a hit of round 2 spares the next Reveal one round before it shows, which only lowers the cost."""
    out = np.zeros(2)
    for _ in range(runs):
        t0, cost, done = 0, 0.0, None
        while done is None:
            ends = []
            for at, ne, nl in plan[0]:
                if any(shown <= at for shown, _ in ends):
                    continue
                cost += price[0] * (ne + nl)
                if any(shown <= at + 1 for shown, _ in ends):  # a pass has shown before these are scored
                    continue
                cost += price[1] * ne
                he, hl = rng.random() > (1 - a) ** ne, rng.random() > (1 - a) ** nl
                if he or hl:
                    ends.append((at + 2, (at + 2 + (not he), not he)))
            if ends:
                end, lazy = min(x for _, x in ends)
                done, cost = t0 + end, cost + price[1] * lazy + price[2]
            t0 += plan[1]
        out += done, cost
    return out / runs
a, price, f = got[68]
rng = np.random.default_rng(5)
block = play(a, price, ([(1, 10, 8)], 2), 40000, rng)
he, hh = 1 - (1 - a) ** 10, 1 - (1 - a) ** 18
check("a play by lot meets the formula for blocks of ten eager and eight lazy attempts", abs(block[0] / ((2 + he + 2 * (hh - he)) / hh) - 1) < 0.01)
others = [play(a, price, ([(1, e1, l1), (2, e2, l2)], 2), 8000, rng) for e1, l1, e2, l2 in ((8, 0, 8, 0), (8, 4, 0, 6), (0, 10, 5, 0), (12, 0, 0, 8), (4, 4, 4, 4), (0, 6, 0, 6))]
check("six schedules that also reveal in round 2 lie over the hull", all(c > 0.99 * f(m)[0] for m, c in others))
check("with proofs at no price a schedule lies under it (control)", play(a, (price[0], 0, price[2]), ([(1, 14, 0)], 2), 8000, rng)[1] < 0.7 * f(3.3)[0])
ent = 257 * log2(2 ** 12 / sqrt(257) * sqrt(2 * pi * EULER)) - log2(2 ** 12 / sqrt(2 * 257) * sqrt(2 * pi * EULER))
eager = log(5) / -log(1 - a)
print("   strings for 16 verifiers at 2^-100: %d B; a direction holds %.0f bits, %.0f B; at 3.2 rounds on row 68 %.1f kB with one string for all, %.1f with one for each, against %.0f" % (16 * 100 / 8, ent, ent / 8,
      0.2 + eager * ent / 8e3, eager * (0.2 + ent / 8e3), price[1] / 1e3 * eager))
r = ROWS[68]
listed, handed = smp.proof(sum(counts(r)[:3]), 4)
listed, count_ = listed + ZED + SALT, smp.counters("P", sum(counts(r)[:3]) + 20, smp.C)
best_ = min(((price[0] * (e_ + l_) + (listed + 16 * count_) * e_ + 16 * (handed - count_) + price[1] * (hh - he)) / hh + price[2], 16 * ((listed + count_) * e_ + handed - count_) * he / hh)
            for e_ in range(1, 40) for l_ in range(40) for he, hh in [(1 - (1 - a) ** e_, 1 - (1 - a) ** (e_ + l_))] if (2 + 2 * hh - he) / hh <= 3.2)
print("   one handed part for all eager attempts of a block (%.0f B listed and %.0f B of counters for each): %.0f kB sent within 3.2 rounds, and %.1f MB of proofs received" % (listed, count_, best_[0] / 1e3, best_[1] / 1e6))
for no in (68, 49):
    r = ROWS[no]
    top = (1 - exp(-W)) / exp(r.level / 1000) * (1 - sized.shares(r.fmt.name, sized.RULE, r.dev2, r.dev0)[0]) * prod(sized.boxes(r.fmt, r.dev1))
    print("   row %d: eager attempts from the best quarter by the steering score, at 3.2 rounds: %.1f" % (no, log(5) / -log(1 - top)))

print("3. Carry bits before the early test, at the constants of the late form")
Q, P, L = 2 ** 132 - 10239, sized.P, 60
rnd = random.Random(3)
MASK = 13.2 * 190 * 2.0 ** 114  # the deviation of the mask on a product
def read(scales, tries=3000):
    worst = 0
    for _ in range(tries):
        ph = round(rnd.gauss(0, 11.03 * P * L))
        lo, hi = -2 ** 57, 2 ** 57
        for s in scales:  # the cheaters know k and see five bits of k + d ph + pm
            d, k, pm = Q >> s, rnd.randrange(Q), round(rnd.gauss(0, MASK))
            top = 32 * ((k + d * ph + pm) % Q) // Q
            mid = ((2 * top + 1) * Q // 64 - k) % Q
            wrap = round(((lo + hi) // 2 * d - mid) / Q)
            room = Q // 64 + int(5 * MASK)
            lo, hi = (mid + wrap * Q - room) // d, (mid + wrap * Q + room) // d
        if not lo <= ph <= hi:
            return None
        worst = max(worst, hi - lo)
    return log2(worst)
one_, three = read([58]), read([58, 55, 52])
print("   the noise has deviation 2^%.1f, and P L is 2^%.1f; one product leaves a range of 2^%.1f, three leave 2^%.1f" % (log2(11.03 * P * L), log2(P * L), one_, three))
check("three crosses on one sample leave a range under P L", three < log2(P * L) < one_)
check("a short shift shows nothing: the range stays (control)", read([70]) > 57)

print("4. A coin with no round after the squares")
def walsh(n, far, p):
    """The number of monomials in the signs that the chain reads, modulo p."""
    v = [(sum(itertools.takewhile(bool, ((x >> i) & 1 for i in range(n)))) * 3 * 2 ** 37 if x < 2 ** n - 1 else far) % p for x in range(2 ** n)]
    for i in range(n):
        v = [(v[x ^ 1 << i] - y if x >> i & 1 else y + v[x ^ 1 << i]) % p for x, y in enumerate(v)]
    return sum(y != 0 for y in v[1:])
prime = sized.P
seen = {k: walsh(ROWS[k].chain, round((ROWS[k].level / 1000 + W / 2) / unit) + prime // 2, prime) for k in (68, 65, 58)}
print("   row, chain, monomials: " + "; ".join("%d, %d, %d" % (k, ROWS[k].chain, x) for k, x in seen.items()))
check("all 2^n - 1 monomials occur", all(x == 2 ** ROWS[k].chain - 1 for k, x in seen.items()))
check("the degree stays under the share of points: 2^11 values of degree 2^20 against P / 2^12", (2 ** 11 + 1) * 2 ** 20 + 11 < prime / 2 ** 12)
mass = {k: prod(x) for k in range(8) for x in [(Fraction((3, 1)[k & 1], 4), Fraction((27, 3)[k >> 1 & 1], 32), Fraction((243, 3)[k >> 2], 256))]}
check("parts on 2, 5 and 8 signs give masses in proportion to 3^-k on 0 to 7, of total 0.90, on at most 3 + 31 + 255 monomials", all(mass[k] * 3 ** k == mass[0] for k in mass) and 0.90 < sum(mass.values()) < 0.905)
p, rr = 10007, random.Random(9)
def chained():
    """Three signs in one round: open the squares, x1 x2 - r12, x1 x3 - r13, x2 x3 - r23 and r12 x3 - r123."""
    x, m = [rr.randrange(1, p) for _ in range(3)], [rr.randrange(p) for _ in range(4)]
    o = [(x[0] * x[1] - m[0]) % p, (x[0] * x[2] - m[1]) % p, (x[1] * x[2] - m[2]) % p, (m[0] * x[2] - m[3]) % p]
    t = [pow(pow(y * y, (p + 1) // 4, p), -1, p) for y in x]
    mono = 1 + sum(a * b for a, b in zip(t, x)) + t[0] * t[1] * (m[0] + o[0]) + t[0] * t[2] * (m[1] + o[1]) + t[1] * t[2] * (m[2] + o[2]) + prod(t) * (m[3] + o[3] + o[0] * x[2])
    return mono * pow(8, -1, p) % p == all(a * b % p == 1 for a, b in zip(t, x))
check("chained crosses give the product of three bits in the round of the squares, on seven values", all(chained() for _ in range(500)))

print("5. Whole weights for samples that are sent before the set is named")
def bits(s):
    w = [prod(Fraction(j, j - i) for j in s if j != i) for i in s]
    d = lcm(*[x.denominator for x in w])
    return log2(max(abs(x * d) for x in w))
sizes = sorted(bits(sorted(rnd.sample(range(1, 26), 17))) for _ in range(4000))
centred = lambda s: bits([x - 13 if x < 13 else x - 12 for x in s])
sizes2 = sorted(centred(sorted(rnd.sample(range(1, 26), 17))) for _ in range(4000))
print("   bits of the largest weight times the least common denominator, on 4,000 sets of 17, least, median and most: points 1 to 25: %.0f, %.0f, %.0f; points -12 to 13: %.0f, %.0f, %.0f" % (sizes[0], sizes[2000], sizes[-1], sizes2[0], sizes2[2000], sizes2[-1]))
def steps():
    """The noises of the nine holders are known up to a multiple of one whole vector. Bits of its largest entry, over all coalitions."""
    primes, out = (2, 3, 5, 7, 11, 13, 17, 19, 23), []
    val = np.array([[[0 if x == y else next(k for k in range(9) if abs(x - y) % p_ ** (k + 1)) for p_ in primes] for y in range(25)] for x in range(25)], np.int8)
    every, sets = val.sum(1), itertools.combinations(range(25), 9)
    while len(hs := np.array(list(itertools.islice(sets, 100000)))):
        e_ = every[hs] - val[hs[:, :, None], hs[:, None, :]].sum(2)
        out.append(((e_ - e_.min(1, keepdims=True)) @ np.log2(primes)).max(1))
    return np.sort(np.concatenate(out))
step_ = steps()
print("   bits of the step that nine samples on one vector leave, over all %d coalitions: least %.0f, median %.0f, most %.0f, of a noise of 53" % (len(step_), step_[0], step_[len(step_) // 2], step_[-1]))
def whole(ss, primes=(2, 3, 5, 7, 11, 13, 17, 19, 23)):
    """The value of bits for each row of ss, a set of points among 1 to 25, from the power of each prime in each weight."""
    val = np.array([[[0 if x == y else next(k for k in range(9) if abs(x - y) % p_ ** (k + 1)) for p_ in primes] for y in range(26)] for x in range(26)], np.int8)
    e_ = val[0][ss].sum(1, keepdims=True) - val[0][ss] - val[ss[:, :, None], ss[:, None, :]].sum(2)
    return ((e_ + np.maximum(0, -e_.min(1, keepdims=True))) @ np.log2(primes)).max(1)
sets_ = np.fromiter(itertools.chain.from_iterable(itertools.combinations(range(1, 26), 17)), np.int8).reshape(-1, 17)
all_ = np.concatenate([whole(sets_[i : i + 50000]) for i in range(0, len(sets_), 50000)])
print("   bits of the largest weight times the least common denominator, over all %d sets of 17 among the points 1 to 25: least %.1f, median %.1f, most %.1f" % (len(all_), all_.min(), np.median(all_), all_.max()))
some_ = [*range(0, len(sets_), 541), all_.argmin(), all_.argmax()]
exact_ = np.array([bits([int(x) for x in sets_[i]]) for i in some_])
check("fractions give the same bits on each 541st set and on both ends, and a count that leaves out any one prime does not (control)", np.abs(exact_ - all_[some_]).max() < 1e-9
      and all(np.abs(exact_ - whole(sets_[some_], tuple(p_ for p_ in (2, 3, 5, 7, 11, 13, 17, 19, 23) if p_ != x))).max() > 1 for x in (2, 3, 5, 7, 11, 13, 17, 19, 23)))
def relation(c, pad):
    """Two holders send samples on one vector. The coalition reads the first noise modulo a whole number, unless a hidden pad is added."""
    hs, sk, coef = [x for x in range(1, 26) if x not in c][:2], rnd.randrange(Q), [rnd.randrange(Q) for _ in range(16)]
    f = lambda x: (sk + sum(k * pow(x, i + 1, Q) for i, k in enumerate(coef))) % Q
    e = [round(rnd.gauss(0, 2.0 ** 53)) for _ in hs]
    sa = [(f(x) + y + pad * rnd.randrange(Q)) % Q for x, y in zip(hs, e)]
    at = lambda x, y: prod(Fraction(x - z, y - z) for z in [0, *c] if z != y)
    mod = lambda w: w.numerator * pow(w.denominator, -1, Q) % Q
    rest = [(s - sum(mod(at(x, y)) * f(y) for y in c)) % Q for x, s in zip(hs, sa)]
    ratio = at(hs[0], 0) / at(hs[1], 0)
    v = (ratio.denominator * rest[0] - ratio.numerator * rest[1]) % Q
    v, m = v - Q * (v > Q // 2), abs(ratio.numerator)
    return m > 1 and v * pow(ratio.denominator, -1, m) % m == e[0] % m
cs = [c for c in (rnd.sample(range(1, 26), 16) for _ in range(300))]
check("two such samples show a noise modulo the numerator of a ratio of weights, and none under a hidden pad (control)", sum(relation(c, 0) for c in cs) > 270 and sum(relation(c, 1) for c in cs) < 60)
check("17 consecutive points take binomial weights of 15 bits (control)", 14.5 < bits(range(1, 18)) < 14.7)
print("all controls hold" if all(checks) else "A CONTROL FAILS")
sys.exit(0 if all(checks) else 1)
