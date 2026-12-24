"""Check of the dual-basis step in the opening of the wallet proofs.

Page: 'Six moves prove the inner protocols of a proof tower sound',
Section 4, step 5 (the opening), and the remark after Theorem 1.

Work in F = GF(2^128) (modulus x^128 + x^7 + x^2 + x + 1), with the Cantor
basis beta_i, the subfield B = GF(2^16) spanned by beta_0..beta_15, and the
novel basis X_j (products of sigma_k over the set bits of j) for j < 16.
For random zeta, the script checks that:
  * the Gram matrix Psi(X_i X_j) is [i | j == 15];
  * its inverse, acting on each index bit as (y0, y1) -> (y0 + y1, y0),
    gives the dual basis X_j^*;
  * M_i = sum_j X_j^* . [y'_i y''_j](sigma_4) has degree <= 127 and
    satisfies Psi(M_i X_u) = y'_i y''_u;
  * at points x of B, S(x) = [sum_j y''_j X_j^*(x) . sum_i y'_i U_i(x)](sigma_4(x))
    equals sum_i M_i(x) U_i(x) when the U_i(x) lie in B (and generally
    not when they lie outside B);
  * the element x is not in K, and B is closed under Frobenius;
  * if zeta lies in K, the products zeta^t beta_i no longer span F.
"""

import functools
import random

FIELD_MODULUS = (1 << 128) | 0x87
SEED = 1
NUM_RUNS = 6
POINTS_PER_RUN = 10
DOMAIN_SIZE = 51200  # n_0 points of B
NUM_POLYS = 3  # number of weights y'_i


def gf_mul(a, b):
    """Multiply two elements of F = GF(2^128)."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a >> 128:
            a ^= FIELD_MODULUS
    return result


def make_solver(vectors):
    """Gaussian elimination over F_2.

    Returns (coords, rank), where coords(x) gives the bitmask of the input
    vectors whose XOR is x (x must lie in their span).
    """
    pivots = {}
    for index, vec in enumerate(vectors):
        combo = 1 << index
        while vec and vec.bit_length() in pivots:
            pivot_vec, pivot_combo = pivots[vec.bit_length()]
            vec ^= pivot_vec
            combo ^= pivot_combo
        if vec:
            pivots[vec.bit_length()] = (vec, combo)

    def coords(x):
        combo = 0
        while x:
            pivot_vec, pivot_combo = pivots[x.bit_length()]
            x ^= pivot_vec
            combo ^= pivot_combo
        return combo

    return coords, len(pivots)


def cantor_basis():
    """beta_0 = 1 and beta_i^2 + beta_i = beta_{i-1}, for i < 64."""
    # Preimage solver for the map a -> a^2 + a, in the monomial basis.
    artin_schreier_preimage, _ = make_solver([gf_mul(1 << i, 1 << i) ^ (1 << i) for i in range(128)])
    basis = [1]
    for _ in range(63):
        basis.append(artin_schreier_preimage(basis[-1]))
    return basis


def cantor_point(a, basis):
    """Point number a: omega(a) = sum of beta_i over the set bits of a."""
    return functools.reduce(int.__xor__, [basis[i] for i in range(64) if a >> i & 1], 0)


def frobenius(a, n):
    """a^(2^n)."""
    for _ in range(n):
        a = gf_mul(a, a)
    return a


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] ^= gf_mul(x, y)
    return out


def poly_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) ^ (b[i] if i < len(b) else 0) for i in range(n)]


def poly_eval(coeffs, x):
    result = 0
    for c in coeffs[::-1]:
        result = gf_mul(result, x) ^ c
    return result


def subspace_polys():
    """sigma_0 = X and sigma_{j+1} = sigma_j^2 + sigma_j, for j < 4."""
    sigma = [[0, 1]]
    for _ in range(4):
        sigma.append(poly_add(poly_mul(sigma[-1], sigma[-1]), sigma[-1]))
    return sigma


def novel_basis(sigma):
    """X_i for i < 16: the product of sigma_j over the set bits of i."""
    basis = [[1]]
    for j in range(4):
        basis += [poly_mul(x, sigma[j]) for x in basis]
    return basis


def psi(f, zeta, sigma4):
    """Psi(f) = f_(15)(zeta), where f = sum_j X_j . f_(j)(sigma_4).

    Writes f in base sigma_4 and takes the X^15 coefficient of each digit.
    """
    f = f[:]
    digit_coeffs = []
    while f:
        quotient = [0] * max(len(f) - 16, 0)
        for i in range(len(f) - 1, 15, -1):
            c = f[i]
            quotient[i - 16] = c
            for j, s in enumerate(sigma4):
                if s:
                    f[i - 16 + j] ^= c
        digit_coeffs.append(f[15] if len(f) > 15 else 0)
        f = quotient
    return poly_eval(digit_coeffs, zeta)


def powers(base, count):
    result = [1]
    for _ in range(count - 1):
        result.append(gf_mul(result[-1], base))
    return result


def bracket(t, coords, basis):
    """[t]: the polynomial in B[Y]_{<8} whose value at zeta is t."""
    return [cantor_point(coords(t) >> 16 * j & 65535, basis) for j in range(8)]


def dual_basis(novel):
    """X_u^*, from the inverse Gram matrix acting bitwise on the index."""
    duals = []
    for u in range(16):
        y = [int(i == u) for i in range(16)]
        for j in (1, 2, 4, 8):
            y = [y[i ^ j] if i & j else y[i] ^ y[i ^ j] for i in range(16)]
        d = [0]
        for i in range(16):
            if y[i]:
                d = poly_add(d, novel[i])
        duals.append(d)
    return duals


def run_trial(basis, sigma, novel):
    """One random zeta: check the identities, and count the point tests.

    Returns (passes with U in B, passes with U outside B).
    """
    sigma4 = sigma[4]
    zeta = random.getrandbits(128)
    zeta_powers = powers(zeta, 8)
    coords, rank = make_solver([gf_mul(t, basis[i]) for t in zeta_powers for i in range(16)])
    assert rank == 128  # zeta not in K, so B(zeta) = F

    # Gram matrix Psi(X_i X_j) = [i | j == 15].
    assert all(psi(poly_mul(novel[i], novel[j]), zeta, sigma4) == (i | j == 15) for i in range(16) for j in range(16))

    duals = dual_basis(novel)
    assert all(psi(poly_mul(duals[i], novel[j]), zeta, sigma4) == (i == j) for i in range(16) for j in range(16))

    y_prime = [random.getrandbits(128) for _ in range(NUM_POLYS)]
    y_second = [random.getrandbits(128) for _ in range(16)]
    sigma4_powers = [[1]]
    for _ in range(7):
        sigma4_powers.append(poly_mul(sigma4_powers[-1], sigma4))

    # M_i = sum_j X_j^* . [y'_i y''_j](sigma_4).
    multipliers = []
    for a in y_prime:
        m = [0]
        for j in range(16):
            t = bracket(gf_mul(a, y_second[j]), coords, basis)
            q = [0]
            for i in range(8):
                q = poly_add(q, [t[i] if c else 0 for c in sigma4_powers[i]])
            m = poly_add(m, poly_mul(duals[j], q))
        assert len(m) <= 128 and all(
            psi(poly_mul(m, novel[u]), zeta, sigma4) == gf_mul(a, y_second[u]) for u in range(16)
        )
        multipliers.append(m)

    passes_in_b = passes_outside_b = 0
    for _ in range(POINTS_PER_RUN):
        x = cantor_point(random.randrange(DOMAIN_SIZE), basis)
        for bits in (16, 32):
            columns = [cantor_point(random.getrandbits(bits), basis) for _ in y_prime]
            dual_sum = weighted_u = expected = 0
            for j in range(16):
                dual_sum ^= gf_mul(y_second[j], poly_eval(duals[j], x))
            for i in range(NUM_POLYS):
                weighted_u ^= gf_mul(y_prime[i], columns[i])
                expected ^= gf_mul(poly_eval(multipliers[i], x), columns[i])
            # S(x) computed by the verifier, compared with sum_i M_i(x) U_i(x).
            s_value = poly_eval(bracket(gf_mul(dual_sum, weighted_u), coords, basis), poly_eval(sigma4, x))
            matches = s_value == expected
            if bits == 16:
                passes_in_b += matches
            else:
                passes_outside_b += matches
    return passes_in_b, passes_outside_b


def main():
    random.seed(SEED)
    basis = cantor_basis()
    print('x in K', frobenius(2, 64) == 2, 'B closed', all(frobenius(b, 16) == b for b in basis[:16]))

    sigma = subspace_polys()
    novel = novel_basis(sigma)

    passes_in_b = passes_outside_b = 0
    for _ in range(NUM_RUNS):
        in_b, outside_b = run_trial(basis, sigma, novel)
        passes_in_b += in_b
        passes_outside_b += outside_b

    # With zeta in K, the products zeta^t beta_i fail to span F.
    zeta_in_k = cantor_point(random.getrandbits(64), basis)
    zeta_powers = powers(zeta_in_k, 8)
    rank_in_k = make_solver([gf_mul(t, basis[i]) for t in zeta_powers for i in range(16)])[1]
    print('identity', passes_in_b, 'of 60; with U outside B', passes_outside_b, 'of 60; rank at zeta in K', rank_in_k)


if __name__ == '__main__':
    main()
