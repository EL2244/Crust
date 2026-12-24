# Evaluates the lower bounds on storage, batches and several messages (Section E), and spot-tests their inequalities.
# Assumed inputs: entries per epoch ns, total value V in base units, ratio R of V to the least note value v0.
from math import log2 as L, log, e, ceil, comb, lgamma, exp, sqrt
import random, itertools

# entries (and outputs) per epoch at 100 and at 50,000 transactions per second
ns = (6.14e7, 3.07e10)
blocks = (1.5e4, 7.5e6)  # entries per block of 75 s
V, R = 2**50, 1e11
YEAR, EPOCHS, STEPS = 102.7, 3080, 1540  # epochs per year; epochs and two-epoch steps in thirty years
c = lambda t: (t * log(t) - t + 1) / log(2)

print(
    "== E.1 storage over thirty years, in bits per output (advantage = steps/2^128, 2^16 steps per output or key trial)"
)
for n in ns:
    # 30 epochs' worth of outputs are live; h is the value entropy per transaction; y is M delta in Theorem 4
    U, N = 30 * n, EPOCHS * n
    lN, h = L(N), L(2 * V / U + 1)
    y = 2 ** (2 * lN + 17 - 128)
    sc, lk = 111 - lN + h / 2, 111 + h / 2
    gb = lambda bits: bits / 8 * YEAR * n / 1e9
    print('n %.3g: log N %.1f, value entropy per transaction %.2f, share of outputs spent %.3f' % (n, lN, h, 1 - U / N))
    print('  Theorem 1, scan: %.2f (%.2f bytes, %.1f GB per year)' % (sc, sc / 8, gb(sc)))
    print('  Theorem 1, position named or one lookup: %.2f (%.2f bytes, %.1f GB per year)' % (lk, lk / 8, gb(lk)))
    print('  Theorem 1, scan, no joint spends: %.2f' % ((111 - lN + L(V // U + 1)) / 2))
    print('  Theorem 1, eta 2^-40 and 2^-64: %.2f and %.2f' % (39 + h / 2, 63 + h / 2))
    print('  Theorem 1 without the values: scan %.2f, position named 111' % (111 - lN))
    print('  Theorem 1, reader tries every value: scan %.2f, position named %.2f' % (sc - h, lk - h))
    print(
        '  Theorem 2 at eta 2^-40: all payments %.2f, half change %.2f, without the values 39'
        % (39 + h / 2, (39 + h) / 2)
    )
    print(
        '  Theorem 3(a):',
        'scan %.2f, one lookup %.2f' % ((111 - lN) / 2, 111 / 2) if U <= R else 'vacuous, as U v0 > V',
    )
    print('  Theorem 4(a), scan: %.2f' % ((1 - y) * L(1 / (y + 2 ** (lN - 112))) - 1))
    print(
        '  log of the transfer loss: %.1f; at delta_K = 2^-40: %.1f; under the square-root rule: %.1f'
        % (2 * lN + 16 - 128, lN - 40, lN + (lN + 16 - 128) / 2)
    )
print(
    'idle notes for Theorem 2, one of each value: total value 2^%.1f and 2^%.1f'
    % tuple(L((2 * V / (30 * n)) ** 2 / 2) for n in ns)
)
print(
    'relays at the lower rate last %.1f years with no fee and %.1f with a fee of 2 v0'
    % (2 * R / (YEAR * ns[0]), 2 * R / 3 / (YEAR * ns[0]))
)

print("== E.2 batches: omega 512, slots two epochs apart, q1 = 16T rounded up to a power of two")
q_run = lambda T: 2 ** ceil(L(16 * T))
# assumed allowance: per year, 2^11 queries per entry plus 2^47
q_builder = lambda n, T: (2**47 + 2**11 * n * 102) * T / 51


def batch(n, T, u, xi, kap=256, om=512):
    "The largest x that Theorem 5 forces, over tau, with xi/4 for the term in f."
    q1, best = q_run(T), 0
    for tau in [i / 400 for i in range(1, 400)]:
        rho = 1 - xi - xi / tau
        if rho <= 0:
            continue
        lo, hi = 0, T
        for _ in range(80):
            x = (lo + hi) / 2
            f = ceil(L(3 * max(u * x, 1) * q1 * 4 / xi))
            if kap + x * (om + 3) >= T * (rho * L(c(tau) * rho * n * T / (3 * x * (f + 1) + 2)) - 1):
                hi = x
            else:
                lo = x
        best = max(best, hi)
    return best


def healing(n, T, u, x, xi):
    "log2 of delta, q2, t0, q0 for the split of xi given on the page."
    q1, Q, qB = q_run(T), max(u * x, 1), q_builder(n, T)
    r = ceil(L(16 * (2 * u + 1) / xi))
    t = min((xi / 4) ** 2 / ((u + 1) ** 2 * Q * q1), xi / 16 / (u * (2 * qB + Q)))
    q2 = 4 * r * ceil(q1 / t)
    t0 = xi / 16 / (2 * u * u * (q1 + q2))
    return L(xi / 4 / (2 * u)), L(q2), L(t0), L(2 * r * ceil(2 * q1 / t0))


def row(rate, T, size, lx):
    n, u = ns[rate], (blocks[rate] if size == 'block' else ns[rate])
    x = batch(n, T, u, 2**lx)
    d, q2, t0, q0 = healing(n, T, u, x, 2**lx)
    ok = lambda q, s: 'yes' if q - s <= d else 'no'
    print(
        '  T %d, xi 2^%d, rate %s, %s: %.4f queries per note per epoch, %.1f bits per version; log delta %.1f, q2 %.1f, t0 %.1f, q0 %.1f'
        % (T, lx, ('100', '50,000')[rate], size, x / T / 2, (256 + 515 * x) / T, d, q2, t0, q0)
    )
    print(
        '      holds if q queries give q/2^256: key-separated %s, otherwise %s; q/2^128: key-separated %s, otherwise %s'
        % (ok(q2, 256), ok(q0, 256), ok(q2, 128), ok(q0, 128))
    )


for rate in (0, 1):
    for size in ('block', 'epoch'):
        row(rate, 514, size, -10)
for rate in (0, 1):
    row(rate, 51, 'epoch', -7)
print(
    '  T 51, xi 2^-7, epoch, 1,024-bit state: %.4f and %.4f' % tuple(batch(n, 51, n, 2**-7, kap=1024) / 102 for n in ns)
)
row(0, 514, 'block', -7)


# advantage q/2^128 with key separation, higher rate, one block: the terms of xi in t, r and delta, at the least over t
# and r
def least_xi(n, T, u, x):
    q1, Q, qB = q_run(T), u * x, q_builder(n, T)
    return min(
        u * ((2 * qB + Q) * t + 2 ** (1 - r) + 2 * 4 * r * q1 / t / 2**128) + 2**-r + (u + 1) * sqrt(Q * q1 * t)
        for r in range(1, 80)
        for t in (2 ** (-i / 20) for i in range(1000, 2400))
    )


print(
    '  T 514, rate 50,000, block, advantage q/2^128: least xi',
    ', '.join('%.2f at x = %g' % (least_xi(ns[1], 514, blocks[1], x), x) for x in (0, 0.01, 1)),
)

print("== E.3 r messages, %d steps; 96-byte cells, addresses of 36 and 45 bits" % STEPS)


def weighted(r, T):
    "The largest k that Theorem 6(b) allows with Gamma^k = 2^19, over D, with theta just below (1+D)^-r."
    best = 0
    for k in range(1, 200):
        G = 2 ** (19 / k)
        if any(
            d * (G - 1) > 1 and T * L(1 + (d * (G - 1) - 1) * (1 + d) ** -r * (1 - 1e-12) / 2) > 19
            for d in (1.005**i - 1 for i in range(1, 3000))
        ):
            best = k
    return best


def tail(T, p, k):
    return sum(
        exp(lgamma(T + 1) - lgamma(i + 1) - lgamma(T - i + 1) + i * log(p) + (T - i) * log(1 - p))
        for i in range(k + 1, T + 1)
    )


def ladder(r, T):
    "The fewest names k1 + k2 with each term of delta at most 2^-22, over D."
    best = (10**9,)
    for i in range(1, 200):
        d = 1.02**i - 0.9
        p, k2 = (1 + d) ** (1 - r), ceil(22 * log(2) / log(1 + 1 / d))
        lo, hi = int(T * p), T
        while lo < hi:
            m = (lo + hi) // 2
            if tail(T, p, m) <= 2**-22:
                hi = m
            else:
                lo = m + 1
        best = min(best, (lo + k2, lo, k2, round(d, 2)))
    return best


for r in (2, 3, 5):
    T = STEPS // r
    k, out = weighted(r, T), []
    for P in (0, 4e7):  # bits of a fixed table
        for n, ab in zip(ns, (36, 45)):
            cls, t = 2 * n / comb(r + 1, 2), 0  # certificate form, tau 1/2, s 21, E at least 2^-22
            while t * ab + 22 < k * L(k * c(0.5) * cls / (e * T * (t * (768 + ab) + P + 21 + T))):
                t += 1
            out.append(t)
    print(
        '  r %d, T %d: k %d, reads %d and %d, with a 5 MB table %d and %d; ladder names %d (k1 %d, k2 %d, D %.2f)'
        % ((r, T, k, *out) + ladder(r, STEPS))
    )
# Theorem 6(a) for a protocol, r = 2, eta = 2^-128: tau = 2^(-s1/T) with T 2^s1 eta = 1/16, s = 4, all errors together
# at most 1/4
T = STEPS // 2
s1, kmax, out = 124 - L(T), max(k for k in range(400) if (4 * k + 1) ** 2 < T), []
for n, ab in zip(ns, (36, 45)):
    t = 0
    while any(
        t * ab + 2 < k * L(k * c(2 ** (-s1 / T)) * (2 * n / 3) / (e * T * (t * 768 + 4 + s1)))
        for k in range(1, kmax + 1)
    ):
        t += 1
    out.append(t)
print('  Theorem 6(a), r 2, eta 2^-128: tau %.2f, k at most %d, reads %d and %d' % (2 ** (-s1 / T), kmax, *out))


def reads(r, k, tau, s, lE, rate):
    "The least number of reads for a protocol (a = t addresses, b = t cells) with E at least 2^-lE."
    T, n, ab, t = STEPS // r, ns[rate], (36, 45)[rate], 0
    while t * ab + lE < k * L(k * c(tau) * 2 * n / comb(r + 1, 2) / (e * T * (t * 768 + s - T * L(tau)))):
        t += 1
    return t


def with_errors(r, k, lg, tau, p0, le):
    "log2 zeta if part (b) with errors applies at Gamma^k = 2^lg and eta = 2^le, with the best D, or None."
    T, G = STEPS // r, 2 ** (lg / k)
    d = (G - 1 + r) / ((r - 1) * (G - 1))
    g = (d * (G - 1) - 1) * (1 + d) ** -r * (1 - 1e-12) / 2
    lz = L(2 + 1 / g) + lg - T * L(tau) + le
    return lz if lz < L(p0) and T * L(1 + g) + L(1 - 2**lz / p0) > lg else None


for r, tau in ((2, 0.92), (3, 0.88), (5, 0.81)):
    k = weighted(r, STEPS // r)
    print(
        '  Theorem 6(b) with errors, r %d, eta 2^-128: tau %.2f, k %d, log zeta %.1f, reads %d and %d'
        % (r, tau, k, with_errors(r, k, 19, tau, 0.8 - 2**-21, -128), *(reads(r, k, tau, 21, 22, i) for i in (0, 1)))
    )


def part_a(r, le, rate):
    "Reads from Theorem 6(a) with T tau^-T eta = 1/16 and s = 4."
    T = STEPS // r
    ks = [k for k in range(1, 400) if (4 * k + 1) ** r < T]
    return max((reads(r, k, 2 ** ((le + 4 + L(T)) / T), 4, 2, rate) for k in ks), default=None), len(ks)


for r in (3, 5):
    (x, k), (y, _) = part_a(r, -128, 0), part_a(r, -128, 1)
    print('  Theorem 6(a), r %d, eta 2^-128: k at most %d, reads %s and %s' % (r, k, x, y))
# seeds: N advantages for a test of 2^16 N steps
print('  term for seeds at w/2^256: 2^%.1f and 2^%.1f' % tuple(2 * L(EPOCHS * n) + 16 - 256 for n in ns))
for rate in (0, 1):
    le = 2 * L(EPOCHS * ns[rate]) + 16 - 128
    best = max(
        reads(2, k, tau, s, -L((0.8 - 2**-s) * 2**-lg / 2 - 2**-21), rate)
        for lg in (i / 2 for i in range(1, 39))
        for k in range(1, 36)
        for s in (2, 4, 8, 21)
        for tau in (2 ** (-j / 770) for j in range(1, 38))
        if (0.8 - 2**-s) * 2**-lg / 2 > 2**-21 and with_errors(2, k, lg, tau, 0.8 - 2**-s, le) is not None
    )
    print(
        '  at w/2^128, eta 2^%.1f, r 2: reads %d from (a), at most %d from (b) over Gamma, k, s and tau'
        % (le, part_a(2, le, rate)[0], best)
    )

print("== spot tests")
random.seed(1)
bad = 0
for _ in range(200000):
    u = random.randint(2, 7)
    w = [random.random() ** random.choice((1, 4, 9)) for _ in range(u)]
    top, k = sorted(range(u), key=lambda j: -w[j])[:2], random.randrange(-1, u)
    J = [j for j in range(u) if j != k]
    bad += sum(w[j] for j in J if j not in top) ** 2 > sum(w[i] * w[j] for i in J for j in J if i != j) + 1e-12
print('routing inequality (two largest asked, one note planted): violations', bad)
bad = 0
for _ in range(3000):
    n = a = 3
    nu = [random.random() + 0.05 for _ in range(a)]
    nu = [x / sum(nu) for x in nu]
    B = [m for m in itertools.product(range(a), repeat=n) if random.random() < 0.4]
    if not B:
        continue
    mu = lambda m: nu[m[0]] * nu[m[1]] * nu[m[2]]
    P, tau = sum(map(mu, B)), random.random() * 0.98 + 0.01
    z = sum(nu[y] for i in range(n) for y in range(a) if sum(mu(m) for m in B if m[i] == y) / nu[y] / P < tau) / n
    bad += z > -L(P) / (c(tau) * n) + 1e-12
print('Lemma 6(c): violations', bad)
bad = 0
for _ in range(100000):
    r = random.randint(1, 6)
    p, d = [random.random() ** 5 for _ in range(r)], random.random() * 9
    th = sum(p) / (1 + d) ** r * random.random()
    bad += not any(p[j] >= d * max(sum(p[:j]), th) for j in range(r))
print('Lemma 7: violations', bad)
# the best censor against the ladder's second list, exactly, then reused names with both counters and with either one
# frozen
for r, d, k2, T in ((2, 5, 40, 300), (3, 3, 25, 300)):
    P, val = [(1 + d) ** (j - r) for j in range(r + 1)], [0] * k2 + [1]
    for _ in range(T):
        val = [
            max([val[b]] + [d * P[j - 1] * val[b + 1] + (1 - P[j]) * val[b] for j in range(2, r + 1)])
            for b in range(k2)
        ] + [1]
    print(
        'ladder, r %d: best censor reaches k2 burns with probability %.3g, bound %.3g' % (r, val[0], (1 + 1 / d) ** -k2)
    )


def reused(frozen):
    r, d, n = 3, 2, 0
    P = [(1 + d) ** (j - r) for j in range(1, r + 1)]
    for _ in range(4000):
        c1, c2, seen = 0, 1, set()
        for t in range(60):
            x = random.random()
            J, j, sent = 1 + sum(x > p for p in P), random.randint(1, r), random.random() < 0.8
            if J == 1 and frozen != 1:
                c1 += 1
            if not sent:
                continue
            if j >= J:
                name = (1, c1) if J == 1 else (2, c2)
                n += name in seen
                seen.add(name)
            if j > J:
                break
            if J >= 2 and j == J and frozen != 2:
                c2 += 1
    return n


print(
    'ladder, names shown twice: %d; with the first counter frozen %d; with the second frozen %d'
    % (reused(0), reused(1), reused(2))
)
