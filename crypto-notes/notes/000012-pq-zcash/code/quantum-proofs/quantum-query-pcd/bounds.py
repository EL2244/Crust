# The page's bounds at the prototype's parameters: bits, errors under honest load, degrees.
from math import sqrt, log2, ceil, exp

P = lambda x: 2.0**x
L = lambda x: round(log2(x), 1)

m, a, iota = 1312, 8, 2  # variables, outputs, weight of a point off the cube
u = 2802 * 2674  # probes (Theorem 27 of notes/recursion/low-degree-oracle-pcd.md)
ub = iota * u + 1
lam = 149  # rounds plus the height of the tallest hidden tree (prototype/types.out)
# Calls of a prover, those of them off the cube, calls and programmed cells of a simulation, calls of a verifier
# (recursion/low-degree-oracle-pcd/costs/queries.out).
qp, qo, qs, qv = P(23.5), P(22.45), P(21.1), P(10.4)
# name, weight, off the cube?
KINDS = (('cube point', 1, 0), ('off-cube point', 2, 1), ('all planes', 256, 1))


def solve(f, target):
    "largest lg t with f(t) <= target, or None"
    lo, hi = 0.0, 200.0
    if f(1.0) > target:
        return None
    for _ in range(60):
        mid = (lo + hi) / 2
        if f(P(mid)) > target:
            hi = mid
        else:
            lo = mid
    return round(lo, 1)


def kq(Tq, n, N, k0, eps, eta):
    "kappa_q of Theorem 13"
    e1, e2 = (n + 2) * eta, (3 * n + u) * eta
    A = Tq * sqrt(eps) + 2.1 * n * sqrt(n * eta) + 2.1 * ub * sqrt(n * e1) + N * sqrt(n * ub * eta)
    return 4 * A * A + 8 * n * (n * e2) + (18 * k0 * k0 + 2 * n + 2) * e1


def Tq14(t, k, off, T, n):
    "what takes the place of T_q in Theorem 14, for t queries of weight k and T points called"
    return t * sqrt(k) + sqrt(t * t * k * off) / 2 + sqrt(T) / 2 + sqrt(n)


def kr(t, k, off, T, T1, N, eps, eta):
    "kappa_r of Theorem 20, with its additions for N simulated proofs"
    nt = t * k
    n, nb, n1, Tq = nt + T, nt + 1, nt * off, t * sqrt(k)
    nx, e1 = sqrt(iota * a * T1 * n1), (n + 2) * eta
    A = (
        (2 * Tq + sqrt(t * n1) + sqrt(T)) * sqrt(eps + u * eta)
        + 4.2 * (nt + nx) * sqrt(n * eta)
        + 4 * sqrt(nb * T * n * eta)
        + 4.2 * ub * sqrt(n * e1)
        + N * (2 * sqrt(n * ub * eta) + sqrt(2 * lam * n * eta))
    )
    B = 12 * n * eta * (4 * nt + 2 * nx + 3 * sqrt(nb * T) + N * sqrt(lam)) ** 2
    return (sqrt(A * A + B + 2 * nb * e1) + sqrt(N * nt * eta) + N * n * eta) ** 2 + N * n * eta


print('bits with no honest proofs: Theorem 13 at 2^-20, 1/2, 1; Theorem 14 at 1/2, 1; Theorem 20 at 1')
for e, s in ((128, 256), (256, 384)):
    eps, eta = P(-e), P(-s)
    for name, k, off in KINDS + ((('all planes, 256-bit field', 512, 1),) if e == 256 else ()):
        t13 = [solve(lambda t: kq(t * sqrt(k) + sqrt(qv), t * k + qv, 0, qv, eps, eta), g) for g in (P(-20), 0.5, 1)]
        t14 = [solve(lambda t: kq(Tq14(t, k, off, qv, t * k + qv), t * k + qv, 0, qv, eps, eta), g) for g in (0.5, 1)]
        print(
            ' eps 2^-%d, sigma %d, %s:' % (e, s, name), t13, t14, solve(lambda t: kr(t, k, off, qv, 1, 0, eps, eta), 1)
        )

eps, eta = P(-128), P(-256)
COLS = (
    'Theorem 14, provers in the attacker',
    'Theorem 20, the same',
    'Theorem 14, proofs simulated',
    'Theorem 16',
    'Theorem 21',
    'Corollary 17',
    'Corollary 22',
)


def row(N, t, k, off):
    "the bounds after t queries of weight k, beside N proofs that are each verified once"
    nt, Tq, k0 = t * k, t * sqrt(k), N * qv
    n1 = nt * off
    T = N * (qp + qv)  # points called in the honest world
    n = nt + T + N * qo  # a point off the cube has weight 2
    c14 = kq(Tq14(t, k, off, T, n), n, 0, k0, eps, eta)
    c20 = kr(t, k, off, T, N * qo, 0, eps, eta)
    Ts = N * (qs + 2 * qv)  # simulated world, with a second verification at the end
    ns = nt + Ts
    ks = kq(Tq14(t, k, off, Ts, ns), ns, N, k0, eps, eta)
    s14 = (N * sqrt(ns * eta) + sqrt(ks)) ** 2
    # The calls of one layer of a proof are one step, so a proof adds at most sqrt(lam * weight) to T_q.
    z16 = N * ((4 * lam + 4) * sqrt(n * eta) + n * eta) + 4 * (Tq + N * sqrt(lam * (2 * qo + qs))) * sqrt(N * eta)
    n2, T1 = nt + T, N * qo
    z21 = (4 * Tq + (4 * lam + 4) * sqrt(nt) + 2 * sqrt(T1 * n1)) * sqrt(N * eta) + (4 * lam * lam + 8) * N * n2 * eta
    k1 = 4.2 * ns * sqrt((ns + 2) * eta + N * eta)
    g17 = (
        z16
        + 4 * (Tq + N * sqrt(lam * (qp + qo))) * sqrt(N * eta)
        + N * (10 * sqrt(n * eta) + 4 * n * eta)
        + k1
        + (3 * N * sqrt(ns * eta) + k1 + sqrt(ks)) ** 2
    )
    T3 = N * (qs + qv)
    n3, nx = nt + T3, sqrt(iota * a * 2 * N * n1)
    k2 = 2 * sqrt((n3 + N) * eta) * (6 * nt + 3 * nx + 5 * sqrt((nt + 1) * T3) + 2 * sqrt(N * lam))
    g22 = (
        z21
        + (4 * Tq + 2 * sqrt(T1 * n1) + 12 * sqrt(nt)) * sqrt(N * eta)
        + 16 * N * n2 * eta
        + k2
        + (k2 + sqrt(kr(t, k, off, T3, 2 * N, N, eps, eta))) ** 2
    )
    return c14, c20, s14, z16, z21, g17, g22


print('columns:', '; '.join(COLS))
print('lg of the bound after one query')
for N in (30, 40, 46, 56):
    for name, k, off in KINDS:
        print(' 2^%d proofs, %s:' % (N, name), [L(x) for x in row(P(N), 1.0, k, off)])
for target, word in ((0.5, '1/2'), (1, '1')):
    print('bits at', word)
    for N in (30, 46, 56):
        for name, k, off in KINDS:
            print(' 2^%d proofs, %s:' % (N, name), [solve(lambda t: row(P(N), t, k, off)[i], target) for i in range(7)])
print('Theorem 16 with every call a step of its own: lg of the bound after one query')
for N in (30, 46):
    n, Tq = P(N) * (qp + qo), P(N) * (qp - qo + sqrt(2) * qo)
    print(' 2^%d proofs:' % N, L(P(N) * ((4 * lam + 4) * sqrt(n * eta) + n * eta) + 4 * Tq * sqrt(P(N) * eta)))
print('a point hidden at 2^-127, 2^40 proofs: lg of the bound after one cube query, bits at 1')
N = P(40)
f = lambda t: row(N, t, 1, 0)[5] + (2 * (t + 2 * iota * 2 * N) + sqrt(t + 2800 * (t + N * (qs + 2 * qv)))) ** 2 * P(
    -127
)
print(' Corollary 17:', L(f(1.0)), solve(f, 1))
f = lambda t: row(N, t, 1, 0)[6] + (2 * t + sqrt(N * (qs + qv))) ** 2 * P(-127)
print(' Corollary 22 and Lemma 23:', L(f(1.0)), solve(f, 1))
for name, k, off in KINDS[1:]:
    # A point off the cube costs 2 * iota quantum queries on App, and k / iota points are asked.
    f17 = lambda t: row(N, t, k, off)[5] + (
        2 * (2 * k * t + 2 * iota * 2 * N) + sqrt(2800 * (k * t + N * (qs + 2 * qv)))
    ) ** 2 * P(-127)
    f22 = lambda t: row(N, t, k, off)[6] + (2 * t * sqrt(k) + t * sqrt(k) + sqrt(t * k) + sqrt(N * (qs + qv))) ** 2 * P(
        -127
    )
    print(' bits at 1, %s: Corollary 17' % name, solve(f17, 1), '; Corollary 22 and Lemma 23', solve(f22, 1))


def fixed(N, t, c):
    """Theorems 14 and 16 as Lean states them, after t cube queries. Weights are fixed in advance, so a proof that pays for its own
    tries counts c times their mean in each of 26 rounds. Simulated tries pass that cap with probability at most 26 e^-c. In the
    first two bounds the provers stop at their caps."""
    grind, test = P(20.86), 2800 + 2 * iota
    extra, tail = (c - 1) * grind, N * 26 * exp(-c)

    def b14(T, n, sims):
        e1, e2, k0 = (n + ub) * eta, (3 * n + u) * eta, N * qv
        A = Tq14(t, 1, 0, T, n) * sqrt(eps) + 2.1 * n * sqrt(n * eta) + 2.1 * ub * sqrt(n * e1) + sims * sqrt(n * ub * eta)
        return (sims * sqrt(n * eta) + sqrt(4 * A * A + 8 * n * n * e2 + (18 * k0 * k0 + 2 * n + 2) * e1)) ** 2

    w = N * (qp + qv + qo)  # pooled tries: calls in steps of weight 2, each charged two points
    T = N * (qp + extra + qv)
    Ts = N * (qs - grind + 2 * qv)  # a simulator's calls, without the cells that it programs
    pos = qp - qo + extra  # positions of a proof
    n = t + N * (2 * iota * qo + pos + test)
    z16 = N * (4 * lam + 4) * sqrt(n * eta) + 4 * (t + N * (sqrt(iota * qo) + sqrt(pos) + sqrt(test))) * sqrt(N * eta)
    return (
        b14(w, t + w, 0),
        b14(T, t + T + N * qo, 0),
        b14(Ts, t + Ts + N * grind, N),
        b14(Ts, t + Ts + N * (grind + extra), N) + tail,
        z16 + tail,
    )


print('the Lean forms at a cap of 75 times the mean. Columns: Theorem 14 with the provers in the attacker, tries pooled; the same, capped;')
print(' Theorem 14 with proofs simulated, tries averaged; the same, every try up to the cap programmed; Theorem 16, capped')
for N in (30, 46, 56):
    print(
        ' 2^%d proofs: lg of the bound after one cube query' % N,
        [L(x) for x in fixed(P(N), 1.0, 75)],
        '; bits at 1/2',
        [solve(lambda t: fixed(P(N), t, 75)[i], 0.5) for i in range(5)],
        '; at 1',
        [solve(lambda t: fixed(P(N), t, 75)[i], 1) for i in range(5)],
    )
print(' the best cap for each of the last two columns, and lg of its bound')
for N in (30, 46, 56):
    print(' 2^%d proofs:' % N, [min((L(fixed(P(N), 1.0, c)[i]), c) for c in range(2, 199))[::-1] for i in (3, 4)])
print('Theorem 13 with the provers in the attacker and no queries: lg of the number of proofs at which it reaches 1')
n = lambda N: N * (qp + qv + qo)
single = lambda N: kq(N * (qp - qo + sqrt(2) * qo + qv), n(N), 0, N * qv, eps, eta)
layers = lambda N: kq(N * sqrt(lam * (qp + qv + qo)), n(N), 0, N * qv, eps, eta)
print(' every call a step:', solve(single, 1), '; parallel calls one step:', solve(layers, 1))

print("degrees, with delta' = 23")
print(" Theorem 14, m + 2 delta + delta' + lg(T + 1) at delta 87 and T < 2^85:", m + 2 * 87 + 23 + 85)
print(' the same with delta doubled (Lemma 26):', m + 4 * 87 + 23 + 85)
print(' Theorem 13 at n < 2^127 (P2):', m + 2 * 129 + 23, '; Theorem 14 there, with T < 2^85:', m + 2 * 129 + 23 + 85)
for N, bits in ((30, 111), (46, 103)):
    print(' Theorem 21 at its bits beside 2^%d proofs:' % N, m + 2 * (bits + 2) + 23 + ceil(N + log2(qp)))
slots = lambda sigma: 32 + 5 * sigma  # variables of a tree point with five slots
assert slots(256) == m
print(' five 384-bit slots: m =', slots(384), '; Theorem 14 at P2:', slots(384) + 2 * 129 + 23 + 85)

print('the register of Lemmas 25 and 26 beside j = 2^40 proofs, lg')
j = P(40)
print(' field elements m j^2:', L(m * j**2))
print(' elimination at each step, m j^4 / 4:', L(m * j**4 / 4), '; rewriting at each step, m j^3 / 3:', L(m * j**3 / 3))

qp, qs, qv, lam = P(24.9), P(23.2), P(11.0), 130
print('with the counts of a final proof: lg of the bound after one cube query')
for N in (30, 46):
    print(' 2^%d proofs:' % N, [L(x) for x in row(P(N), 1.0, 1, 0)])
