"""Constants and terms of proofs/stateless-four-adaptive-quantum.md.

Run: python3 four_quantum_terms.py
"""
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, getcontext
from math import asin, lgamma, log, log2, sin, sqrt

Q_ML = 8380417

# Plans of Table 4 of specs/nunatak-stateless.md: digits, nodes, top bits, coordinates of an item in a lane, most items, dealt values.
PLANS = {
    (0, "nonce"): ([2, 3, 3, 3, 3, 3], [(0, 1), (6, 2), (7, 3), (8, 4), (9, 5)], 3, 80, 8, 48),
    (0, "commitment"): ([3, 3, 3, 3, 3], [(0, 1), (5, 2), (6, 3), (7, 4)], 4, 96, 64, 47),
    (1, "nonce"): ([2, 3, 3, 3, 3, 3], [(0, 1), (2, 3), (4, 5), (6, 7, 8)], 3, 80, 8, 53),
    (1, "commitment"): ([3, 3, 3, 3, 3], [(0, 1, 2), (5, 3, 4)], 4, 96, 64, 53),
}


def opened(digits, nodes, top):
    """Products of each relation of an evaluator's proof, for one coordinate (sections 7.3 to 7.5)."""
    nd = len(digits)
    need = {nd + len(nodes) - 1: False}
    for k in range(len(nodes) - 1, -1, -1):
        for i, c in enumerate(nodes[k]):
            need[c] = i > 0 or need[nd + k]

    def g(c):
        if c < nd:
            return 2 ** digits[c] - 1
        kids = nodes[c - nd]
        return g(kids[-1]) + sum(2 ** (len(kids) - i) - 1 for i in range(len(kids) - 1))

    def p(c):
        return 2 ** digits[c] - 1 if c < nd else 2 ** len(nodes[c - nd]) - 1

    out = []
    for k, kids in enumerate(nodes):
        out += [g(c) for c in kids[:-1]] + [p(c) for i, c in enumerate(kids) if i > 0 or need[nd + k]]
    return out + [g(nd + len(nodes) - 1), 2] + [3] * (top - 1)


def sizes(ns):
    """Algorithm C1 of the three-party specification."""
    m, out = max(ns, 1), []
    for i in (2, 3, 4, 5):
        l = 1
        while l ** (6 - i) < m:
            l += 1
        out.append(l)
        m = -(-m // l)
    return out


def values(ns):
    l = sizes(ns)
    return [15] + [2 * x - 2 for x in l[:3]] + [2 * l[3]]


print("Proofs, over all plans and numbers of items")
worst, most_rel, odd = 30, 0, set()
for (plan, side), (digits, nodes, top, per, items, dealt) in PLANS.items():
    rel = opened(digits, nodes, top)
    for who, prods, nrel in (("dealer", 2 * dealt, dealt), ("evaluator", sum(rel), len(rel))):
        deg = max(max([30] + values(prods * per * k)[1:]) for k in range(1, items + 1))
        odd |= {i for k in range(1, items + 1) for i, v in enumerate(values(prods * per * k)) if v == 15}
        worst, most_rel = max(worst, deg), max(most_rel, nrel * per * items)
        print(f"  plan {plan}, {side}, {who}: {nrel} relations and {prods} products a coordinate, largest degree {deg}")
d1, n1, t1, per1, _, dl1 = PLANS[(1, "nonce")]
d2, n2, t2, per2, _, dl2 = PLANS[(1, "commitment")]
shown = [32 * sum(values(x)) for x in (2 * dl1 * per1, sum(opened(d1, n1, t1)) * per1, 2 * dl2 * per2 * 2, sum(opened(d2, n2, t2)) * per2 * 2)]
print(f"  bytes of levels on plan 1, one nonce and two attempts: {shown} (the specification prints 2784, 2784, 3360, 3296)")
assert shown == [2784, 2784, 3360, 3296]
print(f"  control, one product less for each relation of an evaluator must change its bytes: {32 * sum(values((sum(opened(d2, n2, t2)) - 13) * per2 * 2))}")
print(f"  largest degree {worst}; most relations of a lane {most_rel} = 2^{log2(most_rel):.2f}; levels with 15 values: {sorted(i + 1 for i in odd)}")
assert worst <= 64 and most_rel < 2 ** 19 and odd == {0}

print("Loads")
nats = 2.0 ** 56 / 3 - (2 ** 19 + 1 + 512) * log(2) - 256 * log(2)
print(f"  coins and weights: Chernoff's exponent less the union leaves 2^{log2(nats):.2f} nats")
beta = 8 * (2 ** 19 + 64) + 1 + 32 + 512 + 512
lo, hi = 1, 2 ** 30
while lo < hi:
    mid = (lo + hi) // 2
    lo, hi = (lo, mid) if lgamma(mid + 1) / log(2) >= beta + 256 else (mid + 1, hi)
print(f"  slots: tests of {beta} bits, at most L = 2^{log2(lo):.2f} MACs pass; a request pays 2^{log2(lo) - 256:.2f}, beside q^-9 = 2^{-9 * log2(Q_ML):.2f}")
assert nats > 2 ** 54 and lo <= 2 ** 18
W, NU = 5 + 1 + 1 + 7 + 1 + 7 + 1, 7
print(f"  a witness has at most {W} entries, a point names at most {NU} heads, w nu + 2 = {W * NU + 2}")


# The terms take 150 digits, so that a value just above a tenth of a bit is rounded up, and 355/113 > pi.
getcontext().prec = 150
TWO, PI = Decimal(2), Decimal(355) / 113
DELTA, EPS0 = TWO ** -512, TWO ** -256
EPS_P = (1 + TWO ** -100) * 64 / (TWO ** 256 - TWO ** 16)


def terms(q, d, n, qs, core=Decimal(0)):
    s, s2, dq, rt = q + n, 2 * q + n, d * q, Decimal.sqrt
    a = 2 * rt(dq) * (rt(EPS_P) + rt((W * NU + 2) * s * DELTA)) + n * rt((NU + 1) * s * DELTA)
    hc = (a + rt(n * EPS_P + 2 * a * rt(n * EPS_P))) ** 2
    luck = (rt(hc + 2 * s * DELTA) + rt(s * DELTA)) ** 2
    xb = rt(5 * s * n * DELTA) + 2 * rt(dq * n * DELTA)
    phi = (rt((4 * q + 2 * n) * EPS0 + 3 * s * n * DELTA) + xb) ** 2
    xr = 2 * PI * rt(3 * s2 * qs * DELTA) * (2 * rt(dq) + n)
    xd = xb + 4 * rt(s * n * DELTA) + 6 * xr
    x = 2 * rt(d * phi) + xd
    err = phi + 9 * s * n * DELTA + PI ** 2 * s2 ** 3 * DELTA
    req = qs * Decimal(Q_ML) ** -9
    theta = (2 * rt(dq) + rt(n)) ** 2
    outer = luck + qs * TWO ** -238 + TWO ** -255
    bound = outer + (x + rt(err + req + core)) ** 2
    keys = 8 * theta * EPS0
    dealer = keys + theta * DELTA + TWO ** -253
    return dict(luck=luck, x2=x * x, xd2=xd * xd, e=err, req=req, bound=bound, keys=keys, dealt=bound + dealer,
                beside=outer + 17 * x * x + 17 * (err + req) / 16 + dealer, union=qs * theta * EPS0)


def bits(v, how=ROUND_CEILING):
    return (v.ln() / TWO.ln()).quantize(Decimal("0.1"), rounding=how)


print("Terms, log2, rounded up, at n = 2^80 and Q_s = 2^64, with core put to zero; beside: what stands beside 17/16 core on dealt keys")
for q, d in ((96, 64), (128, 40), (128, 64), (128, 96)):
    r = terms(TWO ** q, TWO ** d, TWO ** 80, TWO ** 64)
    search = TWO ** (d + q - 225)
    full = terms(TWO ** q, TWO ** d, TWO ** 80, TWO ** 64, search)["dealt"]
    assert full <= 17 * search / 16 + r["beside"]
    print(f"  Q 2^{q}, D 2^{d}: " + ", ".join(f"{k} {bits(v)}" for k, v in r.items()))
    print(f"    search in SelfTargetMSIS {d + q - 225}: above dealt by {bits(search / r['dealt'], ROUND_FLOOR)} bits and above beside by"
          f" {bits(search / r['beside'], ROUND_FLOOR)}; with core at this value the bound passes core by a share {bits(full / search - 1)}")
near = terms(TWO ** 128, TWO ** 64, TWO ** 80, TWO ** 64, TWO ** -52)["dealt"]
print(f"  control, 17/16 core beside the terms at core = 0 must fail at core 2^-52: {near > 17 * TWO ** -52 / 16 + terms(TWO ** 128, TWO ** 64, TWO ** 80, TWO ** 64)['dealt']}")
for qs in (64, 80, 90, 100, 116):
    r = terms(TWO ** 128, TWO ** 64, TWO ** max(80, qs + 7), TWO ** qs)
    print(f"  Q 2^128, D 2^64, Q_s 2^{qs}, n 2^{max(80, qs + 7)}: x2 {bits(r['x2'])}, bound {bits(r['bound'])}, beside {bits(r['beside'])}")
r = terms(Decimal(0), Decimal(0), TWO ** 80, TWO ** 64)
print(f"  with no query in superposition: bound {bits(r['bound'])}, against the classical terms {bits(r['req'] + 65 * TWO ** 80 * EPS0 + 3 * TWO ** 160 * DELTA)}")

print("A search for one hidden salt among N, by t steps of Grover's algorithm (counted as one layer each, in its favour) and one classical check")
for big, t in ((2 ** 16, 50), (2 ** 20, 100)):
    p = sin((2 * t + 1) * asin(1 / sqrt(big))) ** 2
    phi = (4 * t + 2) / big
    ours, classical = (2 * sqrt(t * phi) + sqrt(phi)) ** 2, (t + 1) / big
    assert p <= ours
    print(f"  N = {big}, t = {t}: success {p:.4f}, bound {ours:.4f}; control, the classical term {classical:.4f} must fail: {p > classical}")
