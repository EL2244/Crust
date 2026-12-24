"""Pingo under copies and falls: the constants of the theorem, and the tilted draw when several tosses are open at a fall.

Run: python3 resets-lift-glaze-pingo-falls.py   (about two minutes)
Part 1 recomputes the constants and factors. Part 2 lists all histories of one attempt on small distributions: copies open several
tosses, a signer falls before, between or after these openings, the adversary picks the toss that serves, and then the challenge, the
total and a release show. On each history the real mass must be at most Z to the number of tosses times the simulated mass, and the
simulated masses must sum to 1 at most for each adversary.
Part 3 prices the quantum bound, with the factors and powers of the core at 1.
"""
from functools import lru_cache
from itertools import product
from math import ceil, comb, cosh, floor, log, log2, sinh, sqrt

from mpmath import mp, mpf

mp.prec = 120
two = lambda e: mpf(2)**e
lg = lambda x: float(mp.log(x, 2))
rt = mp.sqrt

print("1. Constants")
units = {"folding and view": 8, "toss": 4, "key of a keeper": 4, "gate": 1, "salt": 1, "seal": 1, "test of step 7": 1, "tags of the echo": 1}
plain = sum(list(units.values())[:5])
print("   terms in Q_h of eps_chk, log2: plain", round(log2(plain) - 256, 2), "; joined", round(log2(sum(units.values())) - 256, 2))
assert log2(plain) - 256 <= -251.8 and log2(sum(units.values()) + 1e-9) - 256 <= -251.5
print("   control, two more guesses of 32 bytes must pass 2^-251.5:", log2(sum(units.values()) + 2) - 256 > -251.5)
assert log2(sum(units.values()) + 2) - 256 > -251.5
nonce = (two(-81.8) + two(-87.8) + two(-97.9) + two(-99) + two(-108.9)) / (1 - two(-12))
fix = lambda radii: two(-86.8) + radii * two(-93) + nonce + two(-86.7)
print("   price of exact draws for one latent, log2: one radius", round(lg(fix(1)), 3), "; sixteen", round(lg(fix(16)), 3), "; control, 256 radii", round(lg(fix(256)), 3))
assert lg(fix(16)) <= -81.6 < lg(fix(256))
short = 257 * log2(16401 * 0.15 / 2**52) + 72 + log2(17)
print("   a foreign leaf under an unread mask is short, over all triples and places, log2:", round(short))
assert short < -9000
print("   due scores at falls, f Q_a 2^-159 at f = 8, log2:", 3 + 72 - 159)
moved = log2(2 * 11 * (8 * 2**72 + 17 * 2**64)) - 512
print("   aborts on digests at the calls under fold that move to falls and completions, for each call, log2:", round(moved, 1))
assert moved < -431 and 21 * two(-256) + two(-429) + two(-431) + 2 * two(-384) < two(-251.5)
sets = lambda n, f: sum(comb(n, k) for k in range(f + 1))
print("   T of N, f | bits of the guess | bits of n_E at e_K = 1, f, N - f - 1, N - 1 | bytes of listed parcels: sent; received")
for t, n, f in ((5, 5, 2), (5, 7, 2), (7, 10, 3), (9, 13, 4), (13, 19, 6), (17, 25, 8)):
    depth = (n - 2).bit_length()
    print(f"   {t} of {n}, {f} | {log2(sets(n, f)):.1f} | " + ", ".join(f"{log2(sets(e, f)):.1f}" for e in (1, f, n - f - 1, n - 1)) + f" | 64; {64 * (n + (n - 1) * depth)}")

print("2. One attempt, several tosses")
PI, PHI, S = {-1: 2 / 6, 0: 3 / 6, 1: 1 / 6}, [5 / 13, 4 / 13, 4 / 13], [-1, -1, 0, 0, 0, 1]
GIVEN = {(s, y, n): PI[n] * (1 + (PHI[(y + s) % 3] / PHI[y] - 1) * 4 * (2.0**n - 1)) for s in range(3) for y in range(3) for n in PI}
MOVE, FAR = 1, 1000
score = lambda a, o, c: S[(c * a + o) % 6]


class Toy:
    """Signer i never falls and has the rest x. Signer j may fall, and shows its direction a. One cheater has the direction 0."""

    def __init__(self, tosses, x, v0, v1, chain, rule="ours"):
        self.__dict__.update(tosses=tosses, x=x, v0=v0, v1=v1, chain=chain, rule=rule, worst=0.0, count=0)
        self.coin = {**{e: 2.0**-(e + 1) for e in range(chain)}, FAR: 2.0**-chain}
        lack = lambda early: sum(sum(self.heavy(o, c, early).values()) for o in product(range(6), repeat=2) for c in (1, -1)) / 72
        self.Z = 1 + max(lack(None), max(lack(a) for a in range(6)))

    @lru_cache(None)
    def window(self, o, c, early):
        """The totals that can still pass. The value early is the direction of j if it fell before this toss opened."""
        m = score(0, o[1], c) + (0 if early is None else score(early, o[0], c))
        return range(self.v0 - m - 2 * MOVE, self.v1 - m + 2 * MOVE)

    @lru_cache(None)
    def heavy(self, o, c, early):
        """Tuples (score of j, score of i, e) that the coin lacks, with their masses."""
        out = {}
        for nj, ni in product(PI if early is None else (0,), PI):
            for v in self.window(o, c, early):
                e = v - nj - ni
                if not 0 <= e < self.chain:
                    out[nj, ni, e] = (PI[nj] if early is None else 1) * PI[ni] * 2.0**-(e + 1)
        return out

    @lru_cache(None)
    def real(self, c, v, z):
        return sum(PHI[y] * GIVEN[c * self.x % 3, y, n] * self.coin.get(v - n, 0) for y in range(3) for n in PI if z is None or z == (y + c * self.x) % 3)

    @lru_cache(None)
    def served(self, o, c, a, early, kind, nj, v, z):
        """The mass of (total, release) on the toss that serves, for a plain triple or for the part of a heavy one with the score nj."""
        win = self.window(o, c, a if early else None)
        if kind == "heavy":
            hot = sum(w for (n, ni, e), w in self.heavy(o, c, a if early else None).items() if n == nj and ni + e == v)
            return hot * (1 if z is None else PHI[z])
        hot = sum(PI[ni] * self.coin.get(v - ni, 0) for ni in PI if v - ni != FAR and v + nj in win)
        return hot * PHI[z] if z is not None else sum(PI[ni] * self.coin.get(v - ni, 0) for ni in PI)

    @lru_cache(None)
    def mean(self, o, early):
        return sum(sum(self.heavy(o, d, early).values()) for d in (1, -1)) / 2

    @lru_cache(None)
    def fit(self, o, a):
        """The mass of a heavy triple whose score the direction a fits, over the uniform mass of a."""
        return sum(w / PI[n] for d in (1, -1) for (n, _, _), w in self.heavy(o, d, None).items() if n == score(a, o[0], d)) / 2

    def sim(self, strings, a, when, pick, c, v, z):
        """Z to the number of tosses times the simulated mass, over the uniform mass of strings, direction and challenge."""
        o, early = strings[pick], pick >= when
        mean, fit = lambda l: self.mean(strings[l], a if l >= when else None), lambda l: self.fit(strings[l], a)
        due, total = 0 if early else score(a, o[0], c), 0.0
        for kinds in product(("plain", "heavy"), repeat=self.tosses):
            first = next((l for l in range(when) if kinds[l] == "heavy"), None)
            w = 1.0
            for l in range(self.tosses):
                if l != pick and kinds[l] == "heavy":
                    w *= fit(l) if l == first and self.rule != "forward" else mean(l)
            if kinds[pick] == "plain":
                if self.rule == "pools" and not early and pick > 0:  # the toss keeps the score of its own pool, which the direction does not fit
                    w *= sum(PI[n] * self.served(o, c, a, early, "plain", n, v, z) for n in PI)
                else:
                    w *= self.served(o, c, a, early, "plain", due, v, z)
            elif early:
                w *= self.served(o, c, a, True, "heavy", 0, v, z)
            elif self.rule == "forward":  # the direction is drawn with no regard to the heavy tuple
                w *= sum(self.served(o, c, a, False, "heavy", n, v, z) for n in PI)
            elif pick == first:
                w *= self.served(o, c, a, False, "heavy", due, v, z) / PI[due]
            else:
                w = 0.0
            total += w
        return total

    def run(self):
        for strings in product(product(range(6), repeat=2), repeat=self.tosses):
            for a, when, pick, c in product(range(6), range(self.tosses + 1), range(self.tosses), (1, -1)):
                o = strings[pick]
                mid = score(a, o[0], c) + score(0, o[1], c)
                for v in [*range(-1, self.chain + 1), FAR - 1, FAR, FAR + 1]:
                    can = v + mid + 2 * MOVE >= self.v0 and v + mid - 2 * MOVE < self.v1
                    for z in (None, *(range(3) if can else ())):
                        real = self.real(c, v, z)
                        if real > 0:
                            self.count += 1
                            sim = self.sim(strings, a, when, pick, c, v, z)
                            self.worst = max(self.worst, real * self.Z**self.tosses / sim if sim > 0 else float("inf"))
        return self

    def whole(self):
        """The sum of the simulated masses for two tosses, at the best time of the fall and the best pick, and the largest share of a total that its releases take, on 64 pairs of strings."""
        pairs, totals, share = list(product(range(6), repeat=2)), [*range(-8, self.chain + 8), FAR - 1, FAR, FAR + 1], 0.0
        best = lambda o, when: sum(max(sum(self.sim(o, a, when, pick, c, v, None) for c in (1, -1) for v in totals) / 2 for pick in (0, 1)) for a in range(6)) / 6
        first = sum(best(o, 0) for o in product(pairs, repeat=2)) / 36**2
        later = sum(max(sum(best((o, p), when) for p in pairs) for when in (1, 2)) for o in pairs) / 36**2
        for o, a, when, pick, c, v in product(product(pairs[::5], repeat=2), range(6), range(3), (0, 1), (1, -1), totals):
            mass = self.sim(o, a, when, pick, c, v, None)
            share = max(share, sum(self.sim(o, a, when, pick, c, v, z) for z in range(3)) / mass if mass else 0)
        return max(first, later) / self.Z**2, share


print("   tosses, rest | histories | Z | Z to the number of tosses | the largest ratio of real to simulated mass")
for tosses, x in ((1, 1), (2, 1), (2, 2)):
    g = Toy(tosses, x, 3, 4, 6).run()
    print(f"   {tosses}, {x} | {g.count} | {g.Z:.4f} | {g.Z**tosses:.4f} | {g.worst:.4f}", flush=True)
    assert g.worst <= g.Z**tosses * (1 + 1e-9) and g.Z > 1
mass, share = g.whole()
print(f"   the simulated masses sum to {mass:.6f} at most, and releases take {share:.6f} of a total at most, on 64 pairs of strings")
assert mass <= 1 + 1e-9 and share <= 1 + 1e-9
print(f"   control: one factor Z for two tosses does not cover the ratio: {g.worst > g.Z * 1.001}")
assert g.worst > g.Z * 1.001
for rule, what in (("pools", "each toss keeps a pool of its own"), ("forward", "a fall ignores the heavy tuple")):
    g = Toy(2, 1, 3, 4, 6, rule).run()
    print(f"   control: {what}: ratio {g.worst:.4f}, bound {g.Z**2:.4f}")
    assert g.worst > g.Z**2 * 1.01

print("3. Quantum queries under copies and falls, 17 of 25, Q = 2^128, n = 2^104, one run string of each party")
DELTA, PRIME = two(-512), two(255) - 19
up = lambda x: ceil(10 * x - 1e-6) / 10
down = lambda x: floor(10 * x + 1e-6) / 10


def weak(d):
    ln = d * log(2)
    return 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 60))


def chain(q, d, n, eps, w):
    s = q + n
    a = 2 * rt(d * q) * (rt(eps) + rt((w + 2) * s * DELTA)) + n * rt(2 * s * DELTA)
    return (a + rt(n * eps + 2 * a * rt(n * eps)))**2


def bound(q, d, r=1, m=1, split=1, kem=0, falls=True, n=two(104), parties=25, f=8, active=17, qa=two(72), qs=two(64)):
    """All terms in queries, with the advantages of the core and the terms that read no call at zero."""
    s, u, ell = q + n, d * q * two(-256), 4 * f * qa + 2 * f
    x1 = 2 * rt(2 * u) + 2 * rt(d * q * n * DELTA) + 2 * rt(r * u)
    x2, pad, ext = 2 * rt(m * d * q / PRIME), 2 * mp.pi * rt(3 * s * DELTA) * (rt(d * q) + n), 8 * s * rt(ell * DELTA)
    fresh = rt(s * two(-256)) + rt(2 * s * DELTA) + rt(s * qa * DELTA) + (rt(s * DELTA) + rt(f * s * two(-256)) if falls else 0)
    col, bind = 4 * (2 * rt(2 * d * q) + rt(n))**2 * s * DELTA, (mp.pi * rt(2 * d * q) + 2 * rt(2) * n)**2 * (s + ell) * DELTA
    seed = 2 * (2 * rt(d * q * parties * DELTA) + rt((n + parties) * parties * DELTA))**2
    e1 = (4 + 2 * r + 3 * m) * n * two(-256) + max(m, two(80)) * (rt(n) + 2 * rt(d * q))**2 * DELTA + n * n * two(-509) + n * two(-247) + r * two(160 - 385)
    v = chain(q, d, n, 14 * two(-256), 47) + chain(q, d, n, two(-254), 5) + n * two(-256) + 2 * rt(9 * s * qs * active * two(-508)) + ext**2
    y = (rt(v + bind + fresh**2) + ext + fresh)**2
    if not falls:
        return seed + col + (parties - f) * (parties - f - 1) * kem + (rt(e1 + r * y) + x1 + x2 + pad)**2
    big, mu = parties * (parties - 1) * kem, 1 / (two(256) - n)
    a = 2 * q * mu * (1 + big) / (1 - 8 * d * q * mu)
    xk, stop = weak(lg(d)) * rt(big) + 4 * rt(d * a), (2 * rt(d * a) + rt(2 * n * mu * (1 + big + 4 * d * a)))**2
    e1 += r * qa * two(-236) + r * qs * two(-227)
    omega = col + big + stop + (rt(e1 + r * mpf("1.05") * split * y) + xk + x1 + x2 + pad)**2
    return (rt(omega) + rt(6 * seed))**2


def void(d, **k):
    lo, hi = 60.0, 256.0 - d - 4.01
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(two(mid), two(d), **k) < 1 else (lo, mid)
    return lo


found = [up(lg(bound(two(128), two(d)))) for d in (32, 64, 96)], up(lg(bound(two(128), two(64), kem=4 * two(-64))))
print("   control: with no copy the quantum file prints -87.0, -55.0, -23.0 and -43.8; found", found, "; with two keys it must move:", up(lg(bound(two(128), two(64), r=2))))
assert found == ([-87.0, -55.0, -23.0], -43.8) and up(lg(bound(two(128), two(64), r=2))) != -55.0
print("   R; m; e_K | D | all terms in queries | void from | with ML-KEM priced by a search | the guess on the static bound | R n_E times the search among challenges")
for r, lm, e in ((1, 0, 0), (25, 0, 0), (25, 1, 1), (25, 16, 8), (25, 16, 16), (25, 32, 16)):
    for d in (32, 64):
        k = dict(r=r, m=two(lm), split=sets(e, 8))
        guess = lg(sum(comb(25, c) * bound(two(128), two(d), r=min(r, 25 - c), m=two(lm), falls=False) for c in range(9)))
        print(f"   {r}; 2^{lm}; {e} | 2^{d} | {up(lg(bound(two(128), two(d), **k)))} | 2^{down(void(d, **k))} | {up(lg(bound(two(128), two(d), kem=4 * two(d - 128), **k)))} | {up(guess)} | {d - 97 + log2(r * sets(e, 8)):.1f}")
