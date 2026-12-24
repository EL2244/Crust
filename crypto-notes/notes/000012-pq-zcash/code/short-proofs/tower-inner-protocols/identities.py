'''Sanity checks for the algebra and the toy protocols of 'Six moves prove the inner protocols of a proof tower sound'.

(a) Identities in GF(2^128) with the constants of the protocols: the Cantor basis and the
    subfields B and K (Section 2), the skip round's coefficient of X_127 (Section 2, the
    moves), and the Gram matrix of the dual basis used in step 5 of the wallet proofs
    (Section 4).
(b) Bad coins over GF(16): for each kind of interpolation move, one factor (P) and the ring
    switch (Lemma 2), the largest number of challenges that erase a nonzero defect, over ALL
    prover messages; then the multiset test of the block proof (Section 6, step 2) on a random
    1% sample of pairs of distinct lists.
(c) BLAKE3 in planes (Lemma 4) on 8-bit words: only the true output satisfies the closing
    constraints, and dropping any one closing constraint lets a false output through.
'''

import functools
import itertools
import random

# ---------------------------------------------------------------------------
# GF(2^128) = F_2(x), reduced modulo x^128 + x^7 + x^2 + x + 1
# ---------------------------------------------------------------------------
GF128_MODULUS = (1 << 128) | 0x87


def gf128_mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        b >>= 1
        if a >> 128:
            a ^= GF128_MODULUS
    return result


def frobenius(a, n):
    '''Square a, n times: a^(2^n).'''
    for _ in range(n):
        a = gf128_mul(a, a)
    return a


def xor_all(values):
    return functools.reduce(int.__xor__, values, 0)


def reduce_against(rows, x, tag=0):
    '''Reduce x by an echelon basis over F_2, tracking the combination in tag.'''
    for y, u in rows:
        if (x ^ y) < x:
            x ^= y
            tag ^= u
    return x, tag


def echelon_basis(pairs):
    rows = []
    for x, tag in pairs:
        x, tag = reduce_against(rows, x, tag)
        if x:
            rows.append((x, tag))
            rows.sort(reverse=True)
    return rows


def rank(values):
    return len(echelon_basis([(x, 0) for x in values]))


def cantor_basis():
    '''beta_0 = 1 and beta_i^2 + beta_i = beta_{i-1}, for 32 elements (Section 2).'''
    # The map y -> y^2 + y is F_2-linear; we invert it on each beta by linear algebra.
    kernel = echelon_basis([(gf128_mul(1 << i, 1 << i) ^ (1 << i), 1 << i) for i in range(128)])
    beta = [1]
    for _ in range(31):
        x, t = reduce_against(kernel, beta[-1])
        assert x == 0
        beta.append(t)
    return beta


def omega(beta, a):
    '''Point number a: omega(a) = sum of a_i beta_i.'''
    return xor_all(beta[i] for i in range(32) if a >> i & 1)


def check_bases(beta):
    # Symbol basis of GF(2^32) used in the batch and block proofs.
    tower_basis = [
        gf128_mul(gf128_mul(beta[i & 7], beta[8] if i & 8 else 1), beta[16] if i & 16 else 1) for i in range(32)
    ]
    # theta generates K = GF(2^64); words are read as sums of w_z theta^z.
    theta = 0xDA7B3EA2B391B4698187D87B4F75EFF8
    theta_powers = [1]
    for _ in range(64):
        theta_powers.append(gf128_mul(theta_powers[-1], theta))
    print(
        'bases: rank',
        rank(beta[:16]),
        rank(tower_basis),
        rank(theta_powers[:64]),
        'in subfields',
        all(frobenius(x, 16) == x for x in beta[:16]),
        all(frobenius(x, 32) == x for x in tower_basis),
        frobenius(theta, 64) == theta,
        'theta min poly',
        theta_powers[64] == theta_powers[4] ^ theta_powers[3] ^ theta_powers[1] ^ 1,
        'x outside K',
        frobenius(2, 64) != 2,
        'a_d sums',
        omega(beta, 2) ^ omega(beta, 3),
    )


def basis_poly_at_point(beta, i, d):
    '''X_i(omega(d)), using sigma_j(omega(d)) = omega(d >> j).'''
    return functools.reduce(gf128_mul, [omega(beta, d >> j) for j in range(9) if i >> j & 1], 1)


def check_skip_round(beta):
    # Skip round: over the 128 points only X_127 has a nonzero sum (for degrees below 382).
    nonzero = [(i, s) for i in range(382) for s in [xor_all(basis_poly_at_point(beta, i, d) for d in range(128))] if s]
    print('skip: i<382 with nonzero sum on 128 nodes:', nonzero)


# ---------------------------------------------------------------------------
# Polynomials over F_2 (no reduction): sigma_j and X_i for the dual basis of Section 4
# ---------------------------------------------------------------------------
def clmul(a, b):
    return xor_all(a << i for i in range(b.bit_length()) if b >> i & 1)


def sigma_polynomials():
    '''sigma_0 = X, sigma_{j+1} = sigma_j^2 + sigma_j, for j up to 4.'''
    sigma = [2]
    for _ in range(4):
        sigma.append(clmul(sigma[-1], sigma[-1]) ^ sigma[-1])
    return sigma


def basis_poly(sigma, i):
    '''X_i for i < 16: the product of sigma_j over the set bits of i.'''
    return functools.reduce(clmul, [sigma[j] for j in range(4) if i >> j & 1], 1)


def psi(sigma, f):
    '''Psi(f) = f_(15)(zeta) for deg f <= 30: coefficient of X^15 of f modulo sigma_4.'''
    for i in range(30, 15, -1):
        if f >> i & 1:
            f ^= sigma[4] << (i - 16)
    return f >> 15 & 1


def check_gram_matrix():
    sigma = sigma_polynomials()
    gram_ok = all(
        psi(sigma, clmul(basis_poly(sigma, i), basis_poly(sigma, j))) == ((i | j) == 15)
        for i in range(16)
        for j in range(16)
    )
    print('sigma_4 =', hex(sigma[4]), 'Gram = [i or j = 15]:', gram_ok)


# ---------------------------------------------------------------------------
# GF(16) = F_2[x]/(x^4 + x + 1), for counting bad challenges exhaustively
# ---------------------------------------------------------------------------
def build_gf16_exp():
    exp = [1]
    for _ in range(14):
        exp.append((exp[-1] << 1) ^ (19 if exp[-1] & 8 else 0))
    return exp


GF16_EXP = build_gf16_exp()
GF16_LOG = {x: i for i, x in enumerate(GF16_EXP)}


def gf16_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF16_EXP[(GF16_LOG[a] + GF16_LOG[b]) % 15]


def gf16_pow(a, n):
    result = 1
    for _ in range(n):
        result = gf16_mul(a, result)
    return result


GF16_POWERS = [[gf16_pow(y, i) for i in range(5)] for y in range(16)]


def most_bad_challenges(functional):
    '''For the linear map L(h) = sum functional_i h_i on polynomials h of degree < len(functional):
    over all h with L(h) != 0 (a nonzero defect), the most challenges y with h(y) = 0.'''
    return max(
        sum(xor_all(gf16_mul(c, GF16_POWERS[y][i]) for i, c in enumerate(h)) == 0 for y in range(16))
        for h in itertools.product(range(16), repeat=len(functional))
        if xor_all(map(gf16_mul, h, functional))
    )


def check_moves():
    # w satisfies w^2 + w = 1, so 0, 1, w, w+1 are the first four Cantor points.
    w = 6
    # Radix round (4,1): weights a_j = (1, 1, w, w+1), which sum to 1, at the points above.
    radix4_functional = [
        xor_all(gf16_mul(a, gf16_pow(d, i)) for a, d in zip((1, 1, w, w ^ 1), (0, 1, w, w ^ 1))) for i in range(4)
    ]
    # (P): defect e + d (B + y) with e != 0 vanishes for at most one y.
    one_factor = max(
        sum(e ^ gf16_mul(d, B ^ c) == 0 for c in range(16)) for e in range(1, 16) for d in range(16) for B in range(16)
    )
    # Lemma 2 with n = 2 and basis (1, w): only zero defects give zero switched defects.
    ring_kernel = sum(
        all(gf16_pow(a, n) ^ gf16_mul(w, gf16_pow(b, n)) == 0 for n in (1, 2)) for a in range(16) for b in range(16)
    )
    print(
        'most bad coins of 16: sum2',
        most_bad_challenges([0, 1, 1]),
        'sum3',
        most_bad_challenges([0, 1, 1, 1]),
        'eq',
        max(most_bad_challenges([1, r, r]) for r in range(16)),
        'cross',
        most_bad_challenges([0, 1, 0]),
        'b',
        most_bad_challenges([0, 1, 0, 0]),
        'radix(2,2)',
        most_bad_challenges([1, w ^ 1, w ^ 1]),
        'radix(4,1)',
        most_bad_challenges(radix4_functional),
        'one factor',
        one_factor,
        'ring kernel',
        ring_kernel,
    )


# ---------------------------------------------------------------------------
# Multiset test of the block proof, step 2: product of gamma_{i mod 2} + s_0 + delta s_1
# ---------------------------------------------------------------------------
def list_product(items, gammas, delta):
    def leaf(gamma, item):
        return gamma ^ item[0] ^ gf16_mul(delta, item[1])

    even = gf16_mul(leaf(gammas[0], items[0]), leaf(gammas[0], items[2]))
    odd = gf16_mul(leaf(gammas[1], items[1]), leaf(gammas[1], items[3]))
    return gf16_mul(even, odd)


def is_canonical(items):
    '''Items of each parity in sorted order, so that each multiset appears once.'''
    return items[0] <= items[2] and items[1] <= items[3]


def check_multiset_test():
    pairs = [(a, b) for a in range(3) for b in range(2)]
    most_bad = 0
    for u in itertools.product(pairs, repeat=4):
        for v in itertools.product(pairs, repeat=4):
            # The random draw happens only for canonical, ordered pairs of distinct lists.
            if is_canonical(u) and is_canonical(v) and u < v and random.random() < 0.01:
                bad = sum(
                    list_product(u, gammas, delta) == list_product(v, gammas, delta)
                    for gammas in itertools.product(range(16), repeat=2)
                    for delta in range(16)
                )
                most_bad = max(most_bad, bad)
    print('list: most bad coins', most_bad, 'of 4096, bound', 4 * 256)


# ---------------------------------------------------------------------------
# Lemma 4 on 8-bit words: a = a+b; c = rot4(c^a); b = rot3(b^(c+a)).
# Plane l holds bits l and l+4. Committed wires: the two carries into bit 4, and bits 0, 4 of b.
# ---------------------------------------------------------------------------
def plane_bits(x, plane):
    return [x >> plane & 1, x >> (4 + plane) & 1]


def closing_solutions(a, b, c, dropped_row):
    '''Outputs b of all committed-wire choices that pass the closing constraints,
    except closing constraint number dropped_row (-1 drops none).'''
    outputs = set()
    for wires in itertools.product((0, 1), repeat=4):
        carry_ab = [0, wires[0]]  # carries of a+b into bits l and 4+l
        carry_ca = [0, wires[1]]  # carries of c+a into bits l and 4+l
        new_b = [wires[2], wires[3]]
        out = 0
        for plane in range(4):
            A, B, C = plane_bits(a, plane), plane_bits(b, plane), plane_bits(c, plane)
            s = [A[j] ^ B[j] ^ carry_ab[j] for j in (0, 1)]  # new a
            d = [C[1 - j] ^ s[1 - j] for j in (0, 1)]  # rot4(c ^ a)
            u = [d[j] ^ s[j] ^ carry_ca[j] ^ B[j] for j in (0, 1)]  # b ^ (c + a)
            out |= (new_b[0] << plane) | (new_b[1] << (4 + plane))
            # Gates: the wires of the next plane.
            carry_ab = [((A[j] ^ carry_ab[j]) & (B[j] ^ carry_ab[j])) ^ carry_ab[j] for j in (0, 1)]
            carry_ca = [((d[j] ^ carry_ca[j]) & (s[j] ^ carry_ca[j])) ^ carry_ca[j] for j in (0, 1)]
            new_b = [u[1], u[0]]
        # Closing constraints: what leaves plane 3 equals the committed wires of plane 0.
        gates = (carry_ab[0], carry_ca[0], new_b[1], new_b[0])
        if all(x == y or i == dropped_row for i, (x, y) in enumerate(zip(wires, gates))):
            outputs.add(out)
    return outputs


def rotate_right(x, n):
    return ((x >> n) | (x << (8 - n))) & 255


def true_output(a, b, c):
    new_a = (a + b) & 255
    new_c = rotate_right(c ^ new_a, 4)
    return rotate_right(b ^ ((new_c + a + b) & 255), 3)


def check_planes():
    inputs = [(a, b, random.randrange(256)) for a in range(256) for b in range(0, 256, 3)]
    only_true = all(closing_solutions(*x, -1) == {true_output(*x)} for x in inputs)
    false_passes = [sum(len(closing_solutions(*x, i)) > 1 for x in inputs[:2000]) for i in range(4)]
    print(
        'planes: inputs',
        len(inputs),
        'only the true output passes:',
        only_true,
        '; a false output passes with closing row i dropped:',
        false_passes,
        'of 2000',
    )


def main():
    random.seed(2)
    beta = cantor_basis()
    check_bases(beta)
    check_skip_round(beta)
    check_gram_matrix()
    check_moves()
    check_multiset_test()
    check_planes()


if __name__ == '__main__':
    main()
