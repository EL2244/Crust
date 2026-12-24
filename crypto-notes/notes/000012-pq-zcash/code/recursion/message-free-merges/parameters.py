#!/usr/bin/env python3
"""Evaluates the formulas behind the figures in Sections C and F to H of "Merging lattice proofs without a message"."""
import sys
from math import ceil, comb, e, exp, log2, pi, sqrt
from pathlib import Path
from types import SimpleNamespace

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'shared'))
from lattice_size import ANCHOR, delta, sis_rows

D, P, B_E, SIGMA_E, DEPTH, NU = 256, 3, 1, 8, 20, 3
N0, ALPHA0 = 7681, 0.7
THETAS = [i / 1000 for i in range(150, 951)]
ETA = [log2(1 + 512 * ALPHA0 * 4.0 ** (i - 1)) for i in range(1, 501)]
# log2 of the factors that the places contribute to Z_1 and Z_2 (Lemma 6).
PLACES1 = {t: D / 2 * log2(1 + exp(ALPHA0) * sum(2 ** (2 * i * t - h) for i, h in enumerate(ETA, 1))) for t in THETAS}
PLACES2 = {t: D / 2 * log2(1 + exp(ALPHA0) * sum(2 ** (-(1 - t) * h) for h in ETA)) for t in THETAS}


def least(ok, lo, hi):
    """The least integer in [lo, hi] that meets a monotone condition."""
    assert ok(hi)
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if ok(mid) else (mid + 1, hi)
    return lo


def kappa_term(H, k, high):
    """log2 of the first term of kappa(H, k), or of the second at k_* = k."""
    n_H = H / log2(N0) + 1
    places = PLACES2 if high else PLACES1
    front = log2(1.02 * (1 + n_H / 1024 if high else 1))
    return front + min(-t * k + n_H * log2(1 + N0 ** (t - 1)) - log2(1 - 2 ** (t - 1)) + places[t] for t in THETAS)


def lwe_block(r, lq):
    """Least b with sigma_e sqrt(b) <= delta_b^(2b - l - 1) q^(1 - rD/l) for some dimension l."""
    def ok(b):
        ld = log2(delta(b))
        best = int(sqrt(r * D * lq / ld))
        return any(log2(SIGMA_E * sqrt(b)) <= (2 * b - l - 1) * ld + (1 - r * D / l) * lq for l in (best, best + 1))
    return least(ok, 50, 5000)


def modulus(N, order, n=4096, depth=DEPTH):
    """The heights, challenges and modulus for N gates, under the caps on right turns, leaves and depth."""
    s = SimpleNamespace(n=n, m=2 * N, C=4 * N - 1, M=2 * N - 1)
    s.err = ceil(128 + log2(2 * s.C * s.M * n * depth))                     # -log2 kappa_0
    s.weight = least(lambda w: comb(128, w) * 2 ** w >= s.M ** 2 * 2 ** 128, 1, 64)
    H, s.k = [17], []
    for _ in range(depth):
        s.k.append(least(lambda k: kappa_term(H[-1] + k, k, False) <= -s.err - 1, 1, 2000))
        H.append(H[-1] + s.k[-1])
    s.H = H[-1]
    s.k_star = least(lambda k: kappa_term(s.H, k, True) <= -s.err - 1, 1, 2000)
    s.sigma = ceil(10 * 7.2 * 2 ** ((s.k_star + 10) / D) / sqrt(2 * pi)) / 10
    s.K0 = D * log2(s.sigma * sqrt(2 * pi) / 7.2)
    tau, wide = 16 * s.sigma, s.C - NU
    x = 2 * tau ** 2
    beta0 = (P - 1) / 2 * sqrt(D * (s.m + (1 + s.weight ** 2) * wide))
    s.lbeta = log2(beta0) + min(log2(n) + order * log2(x), log2(n) * log2(1 + x)) / 2
    lS = 1 + 4 * depth + log2(D * sqrt(wide) * (P * B_E + (P - 1) / 2)) + s.lbeta
    s.conditions = (log2(1 + sqrt(s.weight)) + lS + s.H / D,                # Lemma 7
                    log2(5.2 * sqrt(1.3) * tau) + lS - 4 + 3 * H[-2] / D,
                    lS + 2 * s.H / D + 28.7)
    s.lq = ceil(max(s.conditions))
    return s


def ring(N, order, n=4096):
    """The ring instance at depth 20, with its rank, sizes and counts of operations."""
    s = modulus(N, order, n)
    wide = s.C - NU
    s.r = least(lambda r: lwe_block(r, s.lq) >= ANCHOR['lwe']['ML-DSA-65'], 20, 100)
    s.lwe = lwe_block(s.r, s.lq)
    s.sis = least(lambda b: sis_rows(2 ** s.lq, 2 ** (s.lbeta + 1), b) >= (s.r + 2) * D, 50, 10 ** 6)
    s.commitment = (s.r + 2) * D * s.lq / 8
    s.witness = s.m * D * log2(P) / 8
    dim = (s.m + 2 * wide) * D
    s.body = dim * (s.lbeta + log2(2 * pi * e / dim) / 2) / 8               # volume of the ball of radius beta
    s.keys = (s.m + wide) * s.commitment
    s.products = ((s.r + 2) * (s.m + wide), s.m + 2 * wide, (s.r + 2) * (s.m + 2 * wide), 3 * (s.r + 2) * n)
    s.K = ceil(log2(8 * P * sqrt(D) / 2) + s.lq - s.lbeta)                  # Theorem 3
    return s


def integer(lam=128, N=256, order=12, n=4096):
    """k and log2 q in the integer instance (Lemma 5), with p < 2^(k+1)."""
    primes = [x for x in range(2, 40000) if all(x % y for y in range(2, int(sqrt(x)) + 1))]

    def E(H):
        total = 0
        for x in primes:
            H -= log2(x)
            if H < 0:
                return total
            total -= log2(1 - x ** -0.5)
    d = DEPTH
    k = next(k for k in range(lam, 1200) if 4 * d * 2 ** (1 - k / 2) + 2 ** (1 - k / 4 + E(2 * d * k)) <= 2 ** -lam)
    ltheta = log2((4 * N - 1 - NU) * (B_E + 0.5)) + (k + 1) + log2(n) + k * order + 2 * k
    return k, 3 * d * k + k + 2 + (k + 2) * d + ltheta


for lN in 8, 11, 16:
    s = ring(2 ** lN, 4)
    print(f'N = 2^{lN}: kappa_0 = 2^-{s.err}, sigma {s.sigma}, H_20 {s.H}, weight of rho {s.weight}, k_* {s.k_star}, K_0 {s.K0:.1f}')
    print('  k_i:', *s.k)
    for order in 4, 12:
        s = ring(2 ** lN, order)
        print(f'  order {order}: log2 beta {s.lbeta:.1f}, conditions of Lemma 7', *(f'{c:.2f}' for c in s.conditions), f'so log2 q {s.lq}')
        print(f'    rank {s.r}, block size {s.lwe} for LWE and {s.sis} for SIS')
        print(f'    witness {s.witness / 1e3:.0f} kB, commitment {s.commitment / 1e3:.0f} kB, all commitments '
              f'{2 * s.n * s.commitment / 1e9:.2f} GB, body {s.body / 1e6:.2f} MB, keys {s.keys / 1e9:.2f} GB')
        print('    ring products: leaf %.3g, one try of Merge %d, Check on the body %.3g, root syndrome %.3g' % s.products)
        print(f'    64-byte blocks hashed per leaf {2 * s.commitment / 64:.0f}')
        if lN == 8:
            print(f'    unhashed: a merge query {6 * s.commitment / 1e6:.2f} MB, all queries of a full tree '
                  f'{(6 * (s.n - 1) + s.n) * s.commitment / 1e9:.2f} GB')
            floor = s.lbeta - log2(96 * 16 * s.sigma) - 1 + 128 * (DEPTH - 1) / D
            print(f'    a chain from a cut item, g 128: log2 q must exceed {floor:.1f}')
    lwe = [(182 - log2(8 * s.C * s.M * f)) / 2 - 1 for f in (1, s.n + 1)]
    one, every = s.M * sqrt(DEPTH + 1), s.M * (s.n * sqrt(DEPTH) + sqrt(s.n))

    def collision(f, size):
        return (8 * size - 1 - 2 * log2(f)) / 3
    print('  bits from LWE: unhashed %.1f, hashed and all leaves %.1f' % tuple(lwe))
    print(f'  bits from 32-byte digests: one leaf {collision(one, 32):.1f}, all leaves {collision(every, 32):.1f}; '
          f'all leaves at 48 bytes {collision(every, 48):.1f}; bytes for 128 bits {least(lambda b: collision(every, b) >= 128, 32, 99)}')
    if lN == 8:
        leaves = 4096 * s.n
        epoch = collision(s.M * (leaves * sqrt(DEPTH) + sqrt(leaves)), 32)
        print(f'  4096 full proofs, all leaves: bits from 32-byte digests {epoch:.1f}, '
              f'from LWE {(182 - log2(8 * s.C * s.M * (leaves + 1))) / 2 - 1:.1f}')
        # The least value of eps + a / eps^2 is 1 at a = 4/27, where a = (T^2 M)^2 / 2^257.
        print(f'  extractor at work 2^70: 2^{2 * 70 + log2(s.M):.1f} steps; bits if it must not find a collision of '
              f'32-byte digests {(257 - 2 * log2(s.M) + log2(4 / 27)) / 4:.1f}')
    K = ring(2 ** lN, 16, 2 ** 16).K
    print(f'  Theorem 3, with parameters for 2^16 leaves and order 16: K {K}, helpers {K * (D + ceil(log2(K)) + 2)}')

for order in 4, 12:
    sizes = {lN: ring(2 ** lN, order) for lN in range(8, 17)}
    for name, share in ('witnesses', 1), ('wires alone', 1 / 2):
        lN = next(l for l, s in sizes.items() if 2 * s.n * s.commitment + s.body < share * s.n * s.witness)
        print(f'Order {order}: the proof is smaller than the {name} from 2^{lN} gates on')
for d in 20, 24, 25, 30, 100, 1000:
    s = modulus(2 ** 8, 4, depth=d)
    largest = s.conditions.index(max(s.conditions))
    last = 4 + (s.k[-1], 3 * s.k[-2], 2 * s.k[-1])[largest] / D
    print(f'Depth {d} at N = 2^8, order 4: k_d {s.k[-1]}, log2 q {s.lq} by condition {largest + 1} of Lemma 7, '
          f'of which the last level costs {last:.1f}')
print('Integer instance: k %d, log2 q %.0f' % integer())
lq = ring(2 ** 8, 4).lq
for g in 16, 116:
    h = ceil(D * lq / g)
    print(f'Theorem 2(b) at log2 q {lq}, t 1, g {g}: {h} helpers, 2^{g + log2(h / 0.99):.1f} queries')
bits = min(4095 * sqrt(2 * 116 * 10 * 2 ** 17), 116 * 10 * 2 ** 17)
print(f'Corollary 3: {bits / 8 / 4096:.0f} bytes per record')
total = comb(256, 25) * 2 ** 25
print(f'Ternary challenges of weight 25: 2^{log2(total):.1f} in all, a class of mass at least 2^{log2(comb(63, 8) * 8 ** 8 / total):.1f}')
