# Sampler overflow, hint exceptions, interface sizes, wrap-link parameters, side A's errors, side costs, and the theft
# and link bounds.
from math import comb, log2, pi, sqrt
from fractions import Fraction as Fr

ball = lambda m, d: sum(comb(m, i) for i in range(d + 1))


def lg(x):
    return log2(x.numerator) - log2(x.denominator)


tail = lambda m, p, d: lg(sum(comb(m, i) * p**i * (1 - p) ** (m - i) for i in range(d + 1, m + 1)))
q = 8380417
print("# sampler overflow")
for tau in (49, 60):
    for nb in (128, 264):
        st = [Fr(0)] * (tau + 1)
        st[0] = Fr(1)
        for _ in range(nb):
            nx = [Fr(0)] * (tau + 1)
            nx[tau] = st[tau]
            for a in range(tau):
                p = Fr(256 - tau + a + 1, 256)
                nx[a + 1] += st[a] * p
                nx[a] += st[a] * (1 - p)
            st = nx
        print(tau, nb + 8, round(lg(1 - st[tau]), 2))
# Estimate for the two-flag relation: a hint of full weight, and independently a coordinate with E = -16 gamma.
# That is one residue, at the edge of a bucket, with its hint unset, which there happens half the time.
# A coefficient of c*t0 is taken as Gaussian (tau terms, each uniform on 2^13 values), and sets its hint with
# probability E|c*t0|/(2 gamma).
print("# hint exceptions: k, mean hint weight, log probability")
for k, tau, om in ((6, 49, 55), (8, 60, 75)):
    n = 256 * k
    p = sqrt(2 / pi * tau / 12) * 2**13 / ((q - 1) / 16)
    print(k, round(n * p, 1), round(log2(comb(n, om)) + om * log2(p) + (n - om) * log2(1 - p) + log2(n / (2 * q)), 1))
print("# interface sizes")
for k, l in ((6, 5), (8, 7)):
    n = 256 * (14 * k + 2)
    print(
        k,
        l,
        n,
        'whole',
        n + 256 * 20 * l,
        'with matrix',
        n + 23 * 256 * k * l,
        'whole+matrix',
        n + 256 * 20 * l + 23 * 256 * k * l,
    )
print("# linear: f rows keys n d logM bits restart bytes")


def row(f, m, keys, n, d, lm):
    b = -(-n // f)
    print(
        f,
        m,
        keys,
        n,
        d,
        lm,
        round(m - log2(ball(m, d)) - keys * log2(b), 1),
        round(tail(m, Fr(n, 2**lm), d), 1),
        -(-m * lm // 8),
    )


for a in [
    (192, 192, 1, 256, 12, 14), (192, 192, 1, 16384, 10, 21), (192, 192, 1, 22016, 10, 21),
    (192, 192, 1, 29184, 10, 21), (192, 192, 1, 47616, 10, 22), (192, 192, 1, 65024, 10, 22),
    (384, 384, 1, 256, 24, 14), (384, 384, 1, 16384, 23, 20), (192, 576, 3, 256, 35, 13), (192, 576, 3, 16384, 31, 20),
]:
    row(*a)
print("# quadratic: f lam n rows logM bits bytes")
for f, lam in ((192, 128), (384, 256)):
    for n in (256, 16384, 22016, 29184, 198656, 358912, 224256, 394752):
        b = -(-n // f)
        m = lam
        while m - log2(b) < lam:
            m += 1
        lm = (n - 1).bit_length()
        assert 2 * 2**lm + n <= q
        print(
            f,
            lam,
            n,
            m,
            lm,
            round(m - log2(b), 1),
            -(-m * lm // 8),
            '| 136/264 rows',
            round((136 if lam == 128 else 264) - log2(b), 1),
            (136 if lam == 128 else 264) * lm // 8,
        )
print("# side A (Lemma 12): bits of the proximity, equation and column errors")
N, T, e = 8192, 155, 3584
err = [(N / q) ** 13, q**-6.0, comb(N - e, T) / comb(N, T), comb(e + 1023, T) / comb(N, T)]
print([round(-log2(x), 1) for x in err])
eA = max(err)
print("# side costs")
# A compression makes 7*8*6 = 336 additions of words. A key's weights take 24 table entries for each bit and each of 6
# combinations, and tables of 256.
print(
    'calls for the weights of one key inside a circuit',
    [round((6 * 24 * n + 6 * 24 * 256) / 336) for n in (256, 16384, 29184)],
)
r = T * 23 / 8
print(
    'bytes of one more row of side A', r, '; of bit rows for 2 kB and for the shared ML-DSA-87 split', 64 * r, 114 * r
)
print(
    'link bytes: hash adapter',
    336 + 32 + int(r),
    504 + 32 + int(r),
    'list adapter',
    936 + 32 + int(3 * r),
    1440 + 2048 + int(3 * r),
)
# expected Merkle path nodes for T of N leaves, a salt for each, and the root
nodes = sum(
    2**l * (comb(N - N // 2**l, T) - (comb(N - 2 * N // 2**l, T) if l > 1 else 0)) / comb(N, T) for l in range(1, 14)
)
print('second tree: path nodes', round(nodes), 'bytes', round((nodes + T + 1) * 32))
print("# log queries at which the bounds reach 1/2")
for e, dg in ((132, 256), (128, 256), (256, 384)):
    lo, hi = 0, 400
    for _ in range(60):
        x = (lo + hi) / 2
        Q = 2.0**x
        if Q * 2.0**-e + 2 * Q * Q / 2.0 ** (dg + 1) < 0.5:
            lo = x
        else:
            hi = x
    l2, h2 = 0, 200
    for _ in range(60):
        x = (l2 + h2) / 2
        Q = 2.0**x
        if 10 * Q * Q * (2.0**-e + Q / 2.0**dg) < 0.5:
            l2 = x
        else:
            h2 = x
    print(
        'log queries at success 1/2 (round error, digest bits, classical, quantum)', e, dg, round(lo, 1), round(l2, 1)
    )
# Theorem 3(a) for link/ with the list adapter: side A, side B's kappa (round error 2^-128.1, link.out), a collision in
# the digest of its statement, and the key
for n, bits in ((256, 386.4), (16384, 386.2)):
    lo, hi = 0, 200
    for _ in range(60):
        x = (lo + hi) / 2
        Q = 2.0**x
        if Q * eA + 3 * Q * Q / 2.0**257 + Q * 2.0**-128.1 + 2 * Q * Q / 2.0**257 + Q * 2.0 ** (256 - bits) < 0.5:
            lo = x
        else:
            hi = x
    print('list adapter, n, log queries at success 1/2', n, round(lo, 1))


def reach(g):
    # log of the Q at which g(Q) reaches 1/2
    lo, hi = 0.0, 300.0
    for _ in range(60):
        x = (lo + hi) / 2
        if g(2.0**x) < 0.5:
            lo = x
        else:
            hi = x
    return lo


# Theorem 3(b) with L_A = 1 and the list adapter
for n, bits in ((256, 386.4), (16384, 386.2)):
    print(
        'list adapter, n, quantum key term at 1/2', n, round(reach(lambda Q: 8 * (Q + 1) ** 2 * 2.0 ** (256 - bits)), 1)
    )
print("# the theft bound with CR, TD and PRF for ideal functions: [classical, quantum] for 0, 1 and 2^30 seeds")
for e, dg in ((132, 256), (128, 256), (256, 384)):
    cl = lambda Q, s: Q * 2.0**-e + 2 * Q * Q / 2.0 ** (dg + 1) + Q / 2.0**dg + s * Q / 2.0**256
    qu = lambda Q, s: (
        10 * Q * Q * (2.0**-e + Q / 2.0**dg)
        + 8 / 3 * Q * Q * (Q / 2.0**dg)
        + (2 * Q + 1) ** 2 / 2.0**dg
        + s * 4 * Q * Q / 2.0**256
    )
    print(e, dg, *[[round(reach(lambda Q: g(Q, s)), 1) for g in (cl, qu)] for s in (0, 1, 2.0**30)])
print("# the devices' calls to H: quantum entries with CR and TD at Q + C, for C = 2^83 and 2^83.5")
for e, dg in ((132, 256), (128, 256), (256, 384)):
    qu = lambda Q, C: (
        10 * Q * Q * (2.0**-e + Q / 2.0**dg)
        + 8 / 3 * (Q + C) ** 2 * ((Q + C) / 2.0**dg)
        + (2 * (Q + C) + 1) ** 2 / 2.0**dg
    )
    print(e, dg, [round(reach(lambda Q: qu(Q, C)), 1) for C in (2.0**83, 2.0**83.5)])
print('quantum CR at 1/2, 256-bit digests', round(reach(lambda Q: 8 / 3 * Q * Q * (Q / 2.0**256)), 1))
C, Q = 2.0**94, 2.0**63.8
print('log of (C^2 + C Q^2 + Q^3)/2^256 at C = 2^94, Q = 2^63.8', round(log2(C * C + C * Q * Q + Q**3) - 256, 1))
# A search for a hash that gives a fixed challenge back: pi/8 sqrt(challenges) iterations reach 1/2, and each computes
# and uncomputes the hash and SampleInBall.
for name, tau in (('ML-DSA-65', 49), ('ML-DSA-87', 60)):
    ch = log2(comb(256, tau)) + tau
    print(name, 'log challenges', round(ch, 1), '| Grover search for one', round(log2(pi / 2) + ch / 2, 1))
print('Grover search for the seed of key generation, 2^30 keys', round(reach(lambda Q: 2.0**30 * Q * Q / 2.0**256), 1))
# The lattice part of EUF, modeled as time over the core-SVP cost. The quantum reduction takes Q^2 steps.
Q1, Q2 = (reach(lambda Q: 10 * Q * Q * (2.0**-e + Q / 2.0**dg)) for e, dg in ((132, 256), (256, 384)))
print('log steps of the quantum reduction, first and last row', round(2 * Q1, 1), round(2 * Q2, 1))
for name, b in (('ML-DSA-65', 624), ('ML-DSA-87', 863)):
    c, u = 0.292 * b, 0.265 * b
    print(
        name,
        'core-SVP classical, quantum',
        round(c, 1),
        round(u, 1),
        '| classical term at 1/2, one key and 2^30',
        round(c - 1, 1),
        round(c - 31, 1),
        '| quantum term for 2^30 keys, first row',
        round(2 * Q1 + 30 - u, 1),
    )
print("# hiding at J = 2^40, Q = 2^64 (log): list adapter classical, quantum; side A quantum")
J, Q = 2.0**40, 2.0**64
print(log2(J * Q / 2.0**256), log2(4 * J * Q * Q / 2.0**256), log2(2 * Q * sqrt(J) / 2.0**128))
print("# side A at P2: least numbers of sums and points for 2^-256, and bits with 256 points")
col = lambda T: -lg(Fr(comb(4608, T), comb(N, T)))
least = lambda g: next(i for i in range(1, N) if g(i) >= 256)
print(least(lambda i: i * log2(q / N)), least(lambda i: i * log2(q)), least(col), round(col(256), 1))
