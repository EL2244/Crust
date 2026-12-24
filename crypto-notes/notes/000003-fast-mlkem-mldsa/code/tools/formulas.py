"""Checks the formulas and counts of writeup/arithmetic.md and the README: python3 tools/formulas.py."""
import random
from fractions import Fraction

rev = lambda i, n: int(f'{i:0{n}b}'[::-1], 2)
nearest = lambda a, b: (2 * a + b) // (2 * b)


def cyclic_inverse(values, root, q):
    """Inverse NTT by butterflies x + w y, x - w y on bit-reversed values, for a root of order 2n; then divides by n root^j."""
    x, n, step = list(values), len(values), 1
    while step < n:
        for i in (i for i in range(n) if not i & step):
            t = x[i + step] * pow(root, -(i % step) * n // step, q)
            x[i], x[i + step] = (x[i] + t) % q, (x[i] - t) % q
        step *= 2
    return [v * pow(n * pow(root, j, q), -1, q) % q for j, v in enumerate(x)]


for q, root, n in (3329, 17, 128), (8380417, 1753, 256):
    f = [random.randrange(q) for _ in range(n)]
    bits = n.bit_length() - 1
    values = [sum(c * pow(root, (2 * rev(k, bits) + 1) * j, q) for j, c in enumerate(f)) % q for k in range(n)]
    assert cyclic_inverse(values, root, q) == f

q = 3329
assert pow(17, 64, q) == q - 1600 and q % 256 == 1 and pow(q, -1, 2 ** 16) == (1 - 13 * 2 ** 8) % 2 ** 16
for d in 1, 4, 5, 10, 11:
    for x in range(q):
        for y in range((x << d) % q - 4 * q, 4 * q, q):
            assert (nearest(y, q) - y * pow(q, -1, 2 ** d)) % 2 ** d == nearest(x << d, q) % 2 ** d
    assert (q + 1) // 2 * 2 ** d % q == 2 ** (d - 1)
    assert all(nearest(q * (y - 2 ** d), 2 ** d) == nearest(q * y, 2 ** d) - q for y in range(2 ** d))
assert all((833 <= abs(x) <= 2496) == nearest(2 * (x % q), q) % 2 for x in range(-q - 832, q + 833))
for d in 1, 4, 5, 10, 11:  # Neon rounds down, from z = 2^d x + (q - 1) / 2 modulo q
    for x in range(q):
        for z in range(((x << d) + q // 2) % q, 7 * q, q):
            assert (z // q + (q // 2 - z) * pow(q, -1, 2 ** d)) % 2 ** d == nearest(x << d, q) % 2 ** d
assert (2 ** 15 * (q // 2) + 2 ** 15 * q) >> 16 < q  # a Montgomery product of a word by a centred root

q = 8380417
assert q == 2 ** 23 - 2 ** 13 + 1 and 256 * q < 2 ** 31 and round(2 ** 23 / (2 ** 23 - q)) == 1024

# The inverse by butterflies x + y, w (x - y): a factor merged into the first root that an entry meets reaches all but entry 0.
x, factor = [random.randrange(q) for _ in range(256)], 2 ** 32 * pow(256, -1, q) % q
plain, merged = list(x), list(x)
for step in (1 << b for b in range(8)):
    for i in (i for i in range(256) if not i & step):
        w = pow(1753, -rev(128 // step + i // (2 * step), 8), q)
        for y, c in (plain, 1), (merged, factor if i % step == 0 else 1):
            y[i], y[i + step] = (y[i] + y[i + step]) % q, (y[i] - y[i + step]) * w * c % q
assert [v * factor % q for v in plain] == [merged[0] * factor % q] + merged[1:]


def decompose(r, gamma):
    r0 = r % (2 * gamma)
    r0 -= 2 * gamma * (r0 > gamma)
    return (0, r0 - 1) if r - r0 == q - 1 else ((r - r0) // (2 * gamma), r0)


for m in 16, 44:
    gamma = (q - 1) // (2 * m)
    for r in {(k * gamma + e) % q for k in range(2 * m + 2) for e in range(-3, 4)} | set(random.sample(range(q), 10 ** 5)):
        r1, r0 = decompose(r, gamma)
        b = (r + gamma) % q
        assert r1 == max(b - 1, 0) // (2 * gamma) and r0 + gamma == b - 2 * gamma * r1
        u = (r - 1) // gamma % (2 * m)
        assert ((u ^ 0) + 1 >> 1) % m == r1 and ((u ^ 1) + 1 >> 1) % m == (r1 + (1 if r0 > 0 else -1)) % m
        assert r1 == b * (2 ** 47 // (2 * gamma)) >> 47 and u == 2 * m - 1 - (-r % q * (2 ** 47 // gamma) >> 47)
        n = (q - 1 - gamma - r) % q
        g = min(n // (2 * gamma), m - 1)
        assert r1 == m - 1 - g and gamma - r0 == n - 2 * gamma * g
        assert 2 * r1 + (r0 > 0) == max(2 * m - 1 - n // gamma, 0)

for name, k, l, tau, eta, gamma1, m in (44, 4, 4, 39, 2, 2 ** 17, 44), (65, 6, 5, 49, 4, 2 ** 19, 16), (87, 8, 7, 60, 2, 2 ** 19, 16):
    s = [random.randint(-eta, eta) for _ in range(256)]
    terms = [(i, random.choice((1, -1))) for i in random.sample(range(256), tau)]
    product = [sum(sign * (s[j - i] if j >= i else -s[256 + j - i]) for i, sign in terms) for j in range(256)]
    ring, offsets = [-x for x in s] + s + [-x for x in s], [(256 if sign > 0 else 512) - i for i, sign in terms]
    assert product == [sum(ring[o + j] for o in offsets) for j in range(256)]
    window, got = [ring[j] + eta + 16 * (ring[j + 128] + eta) for j in range(640)], [0] * 256
    for part in ([offsets] if eta == 2 else [offsets[:25], offsets[25:]]):
        group = 15 // (2 * eta)
        for j in range(128):
            gs = [sum(window[o + j] for o in part[n:n + group]) for n in range(0, len(part), group)]
            whole, upper = sum(gs) % 256, sum(g >> 4 for g in gs) % 256
            hs = [sum(window[o + (j ^ 1)] for o in part[n:n + group]) for n in range(0, len(part), group)]
            assert upper == (sum((g + 256 * h) >> 4 for g, h in zip(gs, hs)) - 16 * (sum(hs) % 16)) % 256  # shifts of 16 bits
            got[j] += (whole - 16 * upper) % 256 - eta * len(part)
            got[j + 128] += upper - eta * len(part)
    assert got == product
    for _ in range(1000):  # c t0 from sums of seven terms
        t = random.choice(([4096] * tau, [-4096] * tau, [random.randint(-4096, 4096) for _ in range(tau)]))
        gs = [sum(t[n:n + 7]) for n in range(0, tau, 7)]
        upper = sum(g >> 4 for g in gs)
        assert max(map(abs, gs + [upper])) < 2 ** 15 and (sum(gs) - 16 * upper) % 2 ** 16 + 16 * upper == sum(t)
    gamma2, beta = (q - 1) // (2 * m), tau * eta
    pz, pr = (float(Fraction(2 * (g - beta) - 1, 2 * g) ** 256) for g in (gamma1, gamma2))
    made = sum(pz ** j for j in range(l)) + pz ** l * sum(pr ** i for i in range(k))
    print(f'ML-DSA-{name}: {1 / (pz ** l * pr ** k):.2f} attempts, {made:.1f} of {k + l} products an attempt; '
          f'4096 tau = {4096 * tau}, gamma2 = {gamma2}')
