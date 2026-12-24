"""Two other ways to short masks (proofs/pingo-wider-check.md, section 7): integer Shamir shares, and a direction under an LWE sample.

Run: python3 wider_check_short_masks.py   (about a minute)
1. Integer Shamir shares among T = 2f + 1 signers on consecutive points, at degree f, with the secret at 0 or in the leading coefficient. For f cheaters C let phi_C vanish on C and hold the secret 1.
The owner sends Delta x less the secret of a mask, where Delta makes each shift x Delta phi_C whole at all receivers. A mask hides as the integer masks of proofs/pingo.md do, with the deviation
2.86 * 2^(m + 43) for a shift of 2^m, so receiver j has a deviation s_j of at least this times Delta max |phi_C(j)|. A cheating owner picks the points of the f + 1 honest signers H within the local test.
With the weights l_j that give the secret from H and their common denominator D, the value D Delta x is an integer of size up to D sum |l_j| s_j. The step to the rationals in Lemma W4 (b) asks that
257 such squares, those of (R1), stay under p. Each form needs at least the printed bits: the test stands at one deviation, only (R1) is read, and owner and H come from a search. Other points may need less.
2. The listed values that go if the 257 entries of the direction take no deal: by the rate (f - a) / a of section 3.1, and in whole deals, for a call of section 3.4 and at the wider scales.
The masked entries stay. The deal of the lasting secret and its instance are not priced.
Controls at f = 4: Delta and the longest shifts against all sets, a Delta with one prime less, and D and the size by divided differences. Also the search against all sets up to f = 8, and the listed values of section 5."""
import random
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, log2, prod

from _dealt_costs import BASE, WIDER
from _wider_check import LEAF, P_BYTES, listed

M, DIRECTION, failed = 9, LEAF - 2, []      # the size of an entry of the direction (proofs/pingo.md, Table 2); the leaf also holds two limbs
SIGMA = log2(2.86) + M + 43
# name: the points, and the factor u(c) in phi_C(j) = prod (c - j) / u(c) and in l_j = prod u(k) / (k - j), up to signs
FORMS = {"leading coefficient, -f to f": (lambda f: list(range(-f, f + 1)), lambda c: 1),
         "at 0, -f to f + 1": (lambda f: [x for x in range(-f, f + 2) if x], lambda c: c), "at 0, 1 to T": (lambda f: list(range(1, 2 * f + 2)), lambda c: c)}


def check(text, ok):
    print("ok  " if ok else "FAIL", text)
    failed.extend([] if ok else [text])


def val(x, p):
    n = 0
    while x % p == 0:
        x, n = x // p, n + 1
    return n


phi = lambda C, j, u: prod(Fraction(c - j, u(c)) for c in C)
best = lambda pts, f, j, gain: sorted((c for c in pts if c != j), key=gain)[-f:]      # the f cheaters among the receivers, apart from j, with the largest sum of gains
shifts = lambda pts, f, u: {j: abs(phi(best(pts, f, j, lambda c: abs(Fraction(c - j, u(c)))), j, u)) for j in pts}


def delta(pts, f, u):
    primes = [p for p in range(2, 2 * f + 2) if all(p % d for d in range(2, p))]
    return prod(p ** max(0, *(sum(g(c) for c in best(pts, f, j, g)) for j in pts for g in [lambda c: val(u(c), p) - val(c - j, p)])) for p in primes)


def size(H, reach, u):
    """log2 of D sum |l_j| reach_j, and D."""
    pairs = [(abs(prod(u(k) for k in H if k != j)), abs(prod(k - j for k in H if k != j))) for j in H]
    D = lcm(*(b // gcd(a, b) for a, b in pairs))
    return log2(sum(D * a // b * reach[j] for (a, b), j in zip(pairs, H))), D


def search(pts, f, reach, u, starts=6):
    rng, top = random.Random(f), (0, 0, [])
    for _ in range(starts):
        H = rng.sample(pts, f + 1); now = size(H, reach, u)
        while True:
            step = max((size(G, reach, u), G) for i in range(f + 1) for x in pts if x not in H for G in [H[:i] + [x] + H[i + 1:]])
            if step[0] <= now:
                break
            now, H = step
        top = max(top, (*now, sorted(H)))
    return top


def secret(H, y, lead):
    """The leading coefficient, or the value at 0, of the polynomial through the values y on H, by divided differences."""
    y, c = list(map(Fraction, y)), []
    for n in range(len(H)):
        c.append(y[0]); y = [(y[i + 1] - y[i]) / (H[i + n + 1] - H[i]) for i in range(len(y) - 1)]
    return c[-1] if lead else sum(x * prod(-h for h in H[:n]) for n, x in enumerate(c))


print("1. Integer Shamir shares: T, place of the secret and points | the point of the owner | bits of Delta, of the longest shift over Delta, of the widest deviation, of D | bits of the largest value | bits of p")
for f in (4, 8, 10, 12, 16):
    for name, (make, u) in FORMS.items():
        found = []
        for pts in sorted(([x for x in make(f) if x != owner] for owner in make(f)), key=lambda pts: (-delta(pts, f, u), -prod(shifts(pts, f, u).values())))[:3]:      # the receivers of three owners
            d, reach = delta(pts, f, u), shifts(pts, f, u)
            top, D, H = search(pts, f, {j: float(x) for j, x in reach.items()}, u); found.append((SIGMA + log2(d) + top, top, D, H, d, pts, reach))
        value, top, D, H, d, pts, reach = max(found, key=lambda x: x[0])
        print(f"   {2 * f + 1}, {name} | {sum(make(f)) - sum(pts)} | {log2(d):.1f}, {log2(max(reach.values())):.1f}, {SIGMA + log2(d * max(reach.values())):.0f}, {log2(D):.1f} | {value:.1f} | {log2(257) + 2 * value:.1f}", flush=True)
        if f == 4:
            sets, lead = list(combinations(pts, f)), u(2) == 1
            broken = [p for p in (2, 3, 5, 7) if d % p == 0 and any((d // p * phi(C, j, u)).denominator > 1 for C in sets for j in pts)]
            check(f"over all sets Delta is {d}, the longest shifts agree, and without one factor {broken} some shift is not whole",
                  lcm(*(phi(C, j, u).denominator for C in sets for j in pts)) == d and all(max(abs(phi(C, j, u)) for C in sets) == reach[j] for j in pts) and broken == [p for p in (2, 3, 5, 7) if d % p == 0]
                  and all(abs(secret(H, [phi(C, j, u) for j in H], lead)) == 1 for C in sets))
            unit = [secret(H, [int(i == j) for i in H], lead) for j in H]; far = D * secret(H, [reach[j] * d * (1 if x > 0 else -1) for j, x in zip(H, unit)], lead)
            check(f"whole values on H give secrets with the common denominator {D}, and the largest is 2^{log2(far):.1f} after it",
                  lcm(*(x.denominator for x in unit)) == D and far.denominator == 1 and abs(log2(far) - log2(d) - top) < 1e-9)
        if f <= 8:
            check("the search finds the largest value over all honest sets", abs(max(size(G, reach, u)[0] for G in combinations(pts, f + 1)) - top) < 1e-9)

call, wide = (LEAF + c["late"] + 3 * c["fold"] for c in (BASE, WIDER))
check(f"a call takes {call} sharings, or {wide} at the wider scales, and at T = 25 a prover that is no keeper lists {[listed(call, 11, a) for a in (1, 2, 4, 6)]} values, as dealt_programs_costs.out prints",
      (call, wide) == (462, 469) and [listed(call, 11, a) for a in (1, 2, 4, 6)] == [5082, 2310, 990, 462] and listed(call + 1, 11, 1) != 5082)
print("2. The direction with no deal: row | f, a | kB by the rate | kB in whole deals, for a keeper and another prover | at the wider scales, with three sharings for a blind")
for row, f, a in (("any 17 of 25", 8, 4), ("11 of 21", 10, 4), ("13 of 25 and 13 of 40", 12, 4), ("17 of 33", 16, 4), ("17 of 50", 16, 3), ("13 of 25", 12, 1), ("13 of 25", 12, 2), ("13 of 25", 12, 6)):
    gone = [(listed(x, f - 1, a) - listed(x - DIRECTION, f - 1, a)) * P_BYTES / 1000 for x in (call + 3, call, wide + 3)]
    print(f"   {row} | {f}, {a} | {DIRECTION * (f - a) / a * P_BYTES / 1000:.1f} | {gone[0]:.1f}, {gone[1]:.1f} | {gone[2]:.1f}")
raise SystemExit(bool(failed))
