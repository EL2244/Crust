#!/usr/bin/env python3
"""Parameters of fixed-size merging to a capped depth: the conditions of Lemma W, the noise budget,
the norm test, the fingerprint, the moduli, the sizes of digests and keys, and the losses of Theorem 1."""

import os
import sys
from functools import lru_cache
from itertools import product as choices
from math import ceil, exp, lgamma, log, log2, pi, sqrt

sys.dont_write_bytecode = True
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
import tails
from lattice_size import core_svp, lwe_block

N, NJ, DEG, T = 2**14, 2**12, 64, 2  # degrees of R, R_J and R'; rows of a group
QJ_BITS, Q_MAX = 75, 299  # 192-bit rows of Table 5.2 of Bossuat et al.
S0, EPS_KEYS = 8, 2.0**-130  # width of Ring-LWE secrets and noise; its smoothing error
THETA2, N0 = 73, 257  # norm tail; least norm of an odd prime ideal at degree 64
ITEMS, SLOTS, NU_V, NU_F = 1024, 16, 300, 10
UNIT, WINDOW = 256, 3  # coefficients of a unit; units of a window
E_N, C_Q, LAMBDA = 147, 2**16, 128  # bits of e_N; bound on c_Q; statistical parameter of the mask
LEAVES = (259_000, 142_000)  # value and spend proofs of a group of four actions, in bytes
# bytes of a merge proof and of J, only to weigh objects against keys
PROOF, J_KEY = 185_000, 3e8


def eta(n, eps):
    """An upper bound on the smoothing parameter of Z^n."""
    return sqrt(log(2 * n * (1 + 1 / eps)) / pi)


def least_eps(u):
    """The least epsilon that Lemma W and the tail clause allow, for up to 2^14 key columns."""
    tail = T * N * (sqrt(THETA2) * exp(1 - sqrt(THETA2))) ** (2 * u)
    return max(2 * 0.621**DEG, 4 * tail + 4 * (u + T) * 2**14 * EPS_KEYS)


def walk(D, u, delta, delta3):
    """tau, o, and the ratios R1/B, R2/B and q/(p B) that Lemma W asks for."""
    eps = least_eps(u)
    mu, mu3 = (delta / 2) ** (1 / u), delta3 ** (1 / u)
    assert min(mu, mu3) > (1 + eps) / N0 and eps <= delta / (8 * u)
    c0 = (1 + eps) ** u * (1 + 1 / (2**u - 2))
    o = ceil(((D + 1) * log2(c0) + log2(4 / (delta * mu))) / DEG)
    tau = ceil(
        max(
            eta(u * DEG, eps) * max(sqrt(3 / mu), sqrt(3 / mu3), (2 ** (u + 1) / delta) ** (1 / (2 * u))),
            2**o * 0.7 * sqrt(DEG),
        )
    )
    r1 = 1.2 * (D + 1) * 2**o * sqrt(u)
    R1 = r1 * sqrt((2**u / delta) ** (1 / (u - 1)) - 1)
    alpha = lambda m: sqrt(18 / (m * DEG)) / tau
    R2 = R1 * alpha(mu) + 2**o
    far = 8 * r1 * sqrt((2 ** (u - 1) / eps) ** (1 / (u - 1)) - 1)  # Gr is below eps at q/8
    return dict(
        eps=eps,
        tau=tau,
        o=o,
        R1=R1,
        R2=R2,
        per_p=8 * R2 * alpha(mu3),
        other=max(far, 16 * u * tau * sqrt(DEG) * max(R1, R2)),
    )


@lru_cache(None)
def norm_test(D, u, tau, faces, halves):
    """The least spreads that keep each part of e_N within its share, and the logs of the parts."""
    inc, V, share = D + 1, tau**2 / (2 * pi), -(E_N + 4) * log(2)
    # omega and omega'; conjugate pairs of roots
    union = log(2 * u * DEG / 2)
    extra = tails.common_term(u, inc, share - union) * DEG / N if halves else 0
    s = tails.Sentinel(u, inc, THETA2 * u * u + extra, 2 * T + 1 / (N * V))
    mean = THETA2 * u * u + 2 * T * u * inc
    # secret; single columns
    single = lambda x: union + log(2 + 2 * faces + (faces > 0)) + s.star(x * x * mean, N // DEG, 1)
    spread = next(x / 20 for x in range(34, 50) if single(x / 20) < share + log(4))
    group = tails.least(lambda g: union + tails.product(u * inc, 2 * T * N // DEG, g * g), share, 1, 4)
    parts = dict(
        single=single(spread), blocks=union + log(4 + 2 * faces) + s.star(spread**2 * mean, N // DEG, T), group=share
    )
    if halves:
        parts['interface'] = share
    return s, mean, spread, group, parts


def at_root(tau, count, fail):
    """A bound on this many values of multipliers in R' at roots."""
    return sqrt(DEG * tau**2 / (2 * pi) * tails.least(lambda x: log(count) + tails.gamma(1, x), fail, 1, 1e3))


def fingerprint(d, lanes, fail):
    """The layout of J and F that meets An2, (Lay) and the budget, with the least product as in solve.
    A byte of F takes a byte of payload, and so about 2.5 bytes of digest."""
    kq, tau, u = d['q'], d['tau'], d['u']
    rho = u * tau * DEG / sqrt(2)
    gamma = WINDOW * UNIT // DEG * at_root(tau, u * WINDOW * UNIT / 2, fail)
    s1, best = NJ * S0 / sqrt(pi), None
    for w, wl, limbs, k0, k1 in choices((16, 32), range(12, 30), range(3, 9), range(30, 56), range(18, 40)):
        digits = (
            N // NJ * (ceil((kq + 1) / w) + 2 * T * ceil((kq - d['coarse'] + 1) / w))
            + ceil((kq + 1) / w)
            + d['lists'] * ceil((d['Q'] + 1) / w)
        )
        planted = digits * NJ * (S0 / sqrt(pi) + 0.5) * 2 ** (w - 1 - QJ_BITS) + (s1 * 2**-k0 + 2**-k1) / 2
        # (Lay); 1.001 covers |Lambda| B_x / q
        b = max(planted, s1 * 2**-k0 + 2**-k1) * 1.001
        BJ = sqrt(DEG) * (2**kq * b * 2.0 ** (-wl * (limbs - 1)) + 1)
        if (2 * NU_F + 7) * b < 2 ** (-wl - 1) and (2 + rho) * BJ < d['B'] / 5 and (2 + gamma) * BJ < d['B']:
            extra = d['lists'] * (1 + ceil((d['Q'] + 1 + log2((2 * NU_F + 6) * b)) / wl))
            bits = NJ * k0 + ((lanes * DEG + WINDOW * UNIT) * limbs + 4 * extra) * k1
            rows = 1 + (lanes + WINDOW) * limbs + extra
            score = (d['digest_bits'] / 8 + PROOF + 2.5 * bits / 8) * (size_of(d) + rows * digits * NJ * QJ_BITS / 8)
            if extra <= u * limbs and (best is None or score < best['score']):
                best = dict(
                    score=score,
                    digit=w,
                    digits=digits,
                    wl=wl,
                    limbs=limbs,
                    k0=k0,
                    k1=k1,
                    b=b,
                    BJ=BJ,
                    bits=bits,
                    rows=rows,
                    extra=extra,
                )
    assert ceil((NJ // UNIT + ceil(best['limbs'] * DEG / UNIT)) / WINDOW) <= NU_F
    return best


@lru_cache(None)
def row_sum(n, fail):
    """A bound on the sum of n noises of width S0 at any embedding of R."""
    x = tails.least(lambda x: log(N / 2) + tails.gamma(n, x * n), fail, 1, 20)
    return n * S0 * sqrt(N * x / (2 * pi))


def solve(D, u, delta, delta3, kp, names=True, lists=True, halves=True, faces=0):
    """The parameters that meet all conditions with the least product of object size and key size.
    names: selector (this page) or coins with this many extra keys per level (merging without names).
    lists, halves: the optimizations Ad1 and Ad3."""
    w = walk(D, u, delta, delta3)
    tau, V, fail = w['tau'], w['tau'] ** 2 / (2 * pi), -(E_N + 4) * log(2)
    lanes = 2 * u + (halves if names else 1)
    rows, cols = 1 + 2 * T + lanes, 1 + 3 * T
    s, mean, spread, group, parts = norm_test(D, u, tau, faces, halves)
    dev = 2 * S0 / sqrt(2 * pi)
    sigma = dev * V * sqrt(DEG * N * mean)
    un = spread * sigma * N
    # the group coefficients, as one block
    unG = group * V * sqrt(u * DEG * (D + 1)) * 2 * T * N
    # the lane coefficients, on values of size 1
    unL = (u + 1) * (D + 1) * tau * DEG / sqrt(2) * sqrt(DEG)
    unL *= 1 + halves * at_root(tau, u * D * DEG, fail)  # the lane of Ad3
    # 1-norm of a reader's secret, by Lemma 4 of merged sentinels
    one = 2 * S0 / sqrt(pi) * N
    element = N * kp / 8
    slot = sum(ceil((1.15 * x + (14_000 if halves else 4_000)) / element) for x in LEAVES)

    @lru_cache(None)
    def frob(n):
        union = log(2 * u * N / 2)
        return sigma * sqrt(N) * tails.least(lambda m: union + s.frobenius(m * m * mean, n), fail, 5, 80)

    best = None
    k_low = ceil(log2(w['per_p'] * 2**kp * un))
    for kq, kc, kP in choices(range(k_low, k_low + 5), range(6, 18), range(-12, 14)):
        kP += kq
        kQ, q, P, C = kq + kP, 2.0**kq * (1 - 2**-20), 2.0**kP, 2**kc
        B = q / (w['per_p'] * 2**kp)
        digest = N * kq + 2 * T * N * (kq - kc) + lanes * DEG * kq  # bits
        slop = 1 + 4 * C_Q / P
        kappa = (un + unG + unL) / 2 * slop
        fixed = {'header of E': un * slop, 'kappa': kappa, 'other rows': (unG * (C + names) + unL * (1 + names)) * slop}
        if names:
            fixed['header of Df'] = un * slop
        inner = (q / 2 + 2 * T * q / (2 * C) + T * 2.0 ** (kp - 1)) / P  # inputs In_c, centered
        fixed['K'] = un * inner * (1 + 2 * faces) + un * faces * (q * sqrt(2 * u * DEG / N)) / P
        if not names:
            fixed['K'] = max(fixed['K'], un * SLOTS * slot * 2.0 ** (kp - 1) / P) + un * 2.0**kp / P
        for nr in range(5, 9):
            kr = ceil((digest + 2 * LAMBDA + 1) / (nr * N))
            if 2 * kr > kQ - 1 or kQ > Q_MAX:
                continue
            mask = un * sqrt(nr * (nr + 1)) * 2.0 ** (kr - 1) / P
            room = B * (1 - 2**-9) - kappa - sum(fixed.values()) - mask
            if room <= 0:
                continue
            keys = dict(
                level=rows * (cols + 1 + faces * (cols + 1)),
                leaf=rows * (SLOTS * slot + halves + 1),
                mask=rows * nr,
                sig=0 if names else rows,
                sel=0,
            )
            options = [None]
            if names:
                options = choices((2, 3), range(3, 9), (16, 32, 64), range(4, 11), range(4, 11))
            for opt in options:
                terms, reader = {}, 0
                if opt:
                    m, ls, n1, l1, l2 = opt
                    keys['sig'], keys['sel'] = rows * ls * m * (2 + 2 * T), (m + 1) * (ITEMS // n1 * l1 + n1 * l2)
                size = ((D - 1) * keys['level'] + sum(keys.values()) - keys['level']) * N * kQ / 8
                score = (digest / 8 + PROOF) * (size + J_KEY)
                if best and score >= best['score']:
                    continue
                if opt:
                    piece, dig, d1, d2 = (
                        2.0 ** (ceil((k + 1) / n) - 1) for k, n in ((kq, m), (kQ, ls), (kQ, l1), (kQ, l2))
                    )
                    Bs = n1 * d1 * row_sum(ITEMS // n1 * l1, fail - log(m)) + N / n1 * d2 * row_sum(
                        n1 * l2, fail - log(m)
                    )
                    both = dig * sqrt(ls * N) * piece * sqrt(m * ((1 + 2 * T) * N + lanes * DEG)) / P
                    terms['bit'] = m * Bs * piece * (un + unG + unL * sqrt(lanes)) / P
                    if terms['bit'] > room:
                        continue
                    n = ls * m * (2 + 2 * T)
                    terms['A_s'] = frob(n) * sqrt(DEG / 2) * both
                    top = tails.least(lambda x: log(2 * T * N) + tails.gamma(n, x), fail, n, 1e3)
                    reader = dev * sqrt(N * top) * both + m * Bs * piece * sqrt(N) * (one / sqrt(N) + 1) / P
                if sum(terms.values()) > room:
                    continue
                terms['mask'] = mask
                Bx = (
                    (one * (1 + names) + C + names) * slop
                    + one * (fixed['K'] / un + faces * q / P + terms['mask'] / un)
                    + reader
                )
                best = dict(
                    score=score,
                    D=D,
                    u=u,
                    t=T,
                    N=N,
                    NJ=NJ,
                    p=kp,
                    q=kq,
                    P=kP,
                    Q=kQ,
                    qJ=QJ_BITS,
                    coarse=kc,
                    rows=rows,
                    lanes=lanes,
                    mask=(nr, kr),
                    selector=opt,
                    slot=slot,
                    digest_bits=digest,
                    B=B,
                    Bx=Bx,
                    un=un,
                    sigma=sigma,
                    budget={**fixed, **terms},
                    key_elems=dict(keys),
                    **w,
                )
    d = best
    d.update(spread=spread, group=group, delta=delta, delta3=delta3, faces=faces, names=names, lists=lists)
    d['key_elems']['J'] = 0
    f = d['fp'] = fingerprint(d, 3 * u + (not names), fail)
    d['budget']['fingerprints'] = (2 * NU_F + 12) * f['BJ']
    # windows, Lemma 4, Ad3, A_s
    d['e_N'] = tails.logsum(list(parts.values()) + [fail] * (2 + halves + 2 * names)) / log(2)
    d['parts'] = {k: x / log(2) for k, x in parts.items()}
    d['key_elems']['J'] = f['rows'] * f['digits']
    d['key_bytes'] = size_of(d)
    d['payload_bytes'], d['digest_bytes'], d['fingerprint_bytes'] = (
        T * N * kp // 8,
        ceil(d['digest_bits'] / 8),
        ceil(f['bits'] / 8),
    )
    d['list_bytes'] = 32 * ITEMS
    d['statement_bytes'] = d['fingerprint_bytes'] + 128 + (0 if lists else d['list_bytes'])
    d['margins'] = dict(
        budget=log2(d['B'] / (sum(d['budget'].values()) + d['budget']['kappa'])),
        decode=d['q'] - kp - 2 - log2(2 ** (d['o'] + 1) * (3 * d['Bx'] + f['BJ'])),
        wrap=d['q'] - log2(w['other'] * d['B']),
    )
    assert min(d['margins'].values()) > 0 and d['e_N'] < -E_N
    assert 2 ** (d['o'] + 1) * (1 + NJ * S0) * d['Bx'] / 2 ** d['q'] < f['b'] / 2000
    d['hops'] = 12 * (u + T), 14 * u * f['limbs'] + 2 * WINDOW * f['limbs']  # e_K and e_J in e_h
    d['move'] = move(d)
    return d


def size_of(d, level=None):
    """Bytes of the keys of all levels up to this one."""
    k = d['key_elems']
    big = ((level or d['D']) - 1) * k['level'] + k['leaf'] + k['mask'] + k['sig'] + k['sel']
    return big * N * d['Q'] // 8 + k['J'] * NJ * QJ_BITS // 8


def move(d):
    """What one move at a level above 2 computes and commits to."""
    rows, cols, f, k = d['rows'], 1 + 3 * T, d['fp'], d['key_elems']
    wide = (1 + 2 * T) * N + d['lanes'] * DEG
    sent = f['bits'] - NJ * f['k0']
    values = [
        ('digits of E, E_1, E_2', 3 * f['digits'] * NJ, f['digit']),
        ('payloads', 2 * T * N, d['p']),
        ('rounding of E, fine', N + d['lanes'] * DEG, d['P'] + 1),
        ('rounding of E, coarse', 2 * T * N, d['P'] + d['coarse'] + 1),
        ('mask', d['mask'][0] * N, d['mask'][1]),
        ('rounding of fingerprints', 3 * NJ, QJ_BITS - f['k0']),
        ('the same, other rows', 3 * sent // f['k1'], QJ_BITS - f['k1']),
        ('quotients by q_J', 3 * (NJ + sent // f['k1']), ceil(log2(f['digits'] * NJ)) + f['digit']),
    ]
    products = [('A_0', k['mask'], d['mask'][1])]
    equations, pieces = rows + 3 * f['rows'], 0
    if d['names']:
        m, ls, n1, l1, l2 = d['selector']
        wq, ws, w1, w2 = ceil((d['q'] + 1) / m), *(ceil((d['Q'] + 1) / n) for n in (ls, l1, l2))
        values += [
            ('pieces of Df', m * wide, wq),
            ('rounding of Df', wide, d['P'] + 1),
            ('digits of Bz', ITEMS * l1, w1),
            ('switch digits', N * l2, w2),
            ('digits of sa', N * ls, ws),
        ]
        products += [
            ('K_l, twice', 2 * rows * cols, d['q']),
            ('selector keys', k['sel'], max(w1, w2)),
            ('dig sa and sb times Df', (ls + 1) * m * (2 + 2 * T), wq),
            ('K_sig', k['sig'], d['Q']),
        ]
        equations, pieces = equations + rows + 2, m * (2 + 2 * T)
    else:
        products += [
            ('K_l', rows * cols, d['q']),
            ("K'", d['faces'] * rows * (cols + 1), d['q'] + 1),
            ('K_mp', rows, d['p']),
        ]
        pieces = d['faces'] if d['faces'] > 1 else 0
    if d['lists']:
        values.append(('quotients of list polynomials', 10 * ITEMS, d['Q']))
    return dict(
        values=values,
        cells=sum(n * ceil(b / 16) for _, n, b in values),
        products_Q=products,
        products_J=3 * k['J'],
        equations=equations,
        pieces=pieces,
        poly_products=9 if d['lists'] else 0,
    )


def games(u, lists):
    return NU_V + (u + 2 * lists) * (NU_F + 1) + 1


@lru_cache(None)
def design(D=72, kp=66, u=3, lists=True):
    """The scheme with names, with Ad2, Ad3 and, if lists, Ad1."""
    v, eps = u + 2 * lists, least_eps(u)
    assert 32 * (D + 1) ** 2 * (1 + v * NU_F) * eps <= 1
    return solve(D, u, 1 / (8 * D * D + 16 * D) - 3 * eps, 1 / (16 * D * (1 + v * NU_F)), kp, lists=lists)


def losses(d, log_names, eras=True):
    """Bits lost on CS, on Ring-LWE and on collisions, with the factors 2 for Ad3 and for eras."""
    D1, nu, m = d['D'] + 1, games(d['u'], d['lists']), log_names + 1 + eras
    return (m + log2(D1**2 * nu + D1**3 / 3), m + log2(D1**2 * (nu + 1) * sum(d['hops'])), m + 2 * log2(D1))


def bits_left(loss, rounds=147):
    return min(rounds - loss, (256 - loss) / 2)


def leaf_steps(n=ITEMS, k=SLOTS):
    """The mean of the fullest slot when n items fall uniformly in k slots, for k a power of 2.
    The counts are k Poisson variables conditioned on their sum."""
    poisson = lambda mean, j: exp(j * log(mean) - mean - lgamma(j + 1))
    mean, top = n // k, n // k
    while True:
        a = [poisson(n / k, j) for j in range(top + 1)]
        for _ in range(k.bit_length() - 2):
            b = [0.0] * (2 * len(a) - 1)
            for i, x in enumerate(a):
                for j, y in enumerate(a):
                    b[i + j] += x * y
            a = b
        above = 1 - sum(a[i] * a[n - i] for i in range(n - len(a) + 1, len(a))) / poisson(n, n)
        if above < 1e-4:
            return mean
        mean, top = mean + above, top + 1


def is_prime(n):
    d, r = n - 1, 0
    while d % 2 == 0:
        d, r = d // 2, r + 1
    for a in 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37:
        x = pow(a, d, n)
        if x not in (1, n - 1) and all((x := x * x % n) != n - 1 for _ in range(r - 1)):
            return False
    return True


def primes(d):
    """q = 1 mod p just below 2^kq, and Q = P q + c_Q = 5 mod 8 just above 2^kQ."""
    a = 2 ** (d['q'] - d['p']) - 1
    while not is_prime(a * 2 ** d['p'] + 1):
        a -= 1
    q = a * 2 ** d['p'] + 1
    P = 2 ** d['Q'] // q + 1
    c = next(c for c in range(C_Q) if (P * q + c) % 8 == 5 and is_prime(P * q + c))
    return 2 ** (d['q'] - d['p']) - a, c


def report(d):
    f = d['fp']
    print(
        f"D = {d['D']}, u = {d['u']}, tau = {d['tau']}, o = {d['o']}; log2 of delta, delta_3, epsilon: "
        f"{log2(d['delta']):.1f}, {log2(d['delta3']):.1f}, {log2(d['eps']):.1f}"
    )
    print(
        f"bits of p, q, P, Q: {d['p']}, {d['q']}, {d['P']}, {d['Q']}; coarse step 2^{d['coarse']}; "
        f"mask of {d['mask'][0]} elements of {d['mask'][1]} bits"
    )
    if d['names']:
        print("selector: m = %d pieces, %d digits of sa, n_1 = %d, l = %d, l' = %d" % d['selector'])
    print(
        f"fingerprint: {f['limbs']} limbs, wl = {f['wl']}, {f['k0']} and {f['k1']} bits, {f['extra']} limbs for lists, "
        f"{f['rows']} rows, {f['digits']} columns of {f['digit']}-bit digits; b+ = 2^{log2(f['b']):.1f}, B_J = 2^{log2(f['BJ']):.1f}"
    )
    print(
        f"sigma = 2^{log2(d['sigma']):.1f}, un = 2^{log2(d['un']):.1f}, B = 2^{log2(d['B']):.1f} = {d['B'] / d['un']:.2f} un, "
        f"B_x = 2^{log2(d['Bx']):.1f}, spread {d['spread']:.2f}, on groups {d['group']:.2f}"
    )
    print('noise in units: ' + ', '.join(f"{k} {x / d['un']:.2f}" for k, x in d['budget'].items()))
    print('margins in bits: ' + ', '.join(f'{k} {x:.2f}' for k, x in d['margins'].items()))
    print(f"log2 e_N = {d['e_N']:.1f} (" + ', '.join(f'{k} {x:.0f}' for k, x in d['parts'].items()) + ')')
    print(f"e_h = {d['hops'][0]} e_K + {d['hops'][1]} e_J + 2 e_N")
    print(
        f"bytes: payload {d['payload_bytes']:,}, digest {d['digest_bytes']:,}, fingerprint {d['fingerprint_bytes']:,}, list {d['list_bytes']:,}, one lane {DEG * d['p'] // 8}, keys {d['key_bytes']:,}"
    )
    print('ring elements of keys: ' + ', '.join(f'{k} {x:,}' for k, x in d['key_elems'].items()))
    print(
        f"one move: {sum(n for _, n, _ in d['move']['products_Q']):,} products in R_Q, {d['move']['products_J']:,} in R_J, "
        f"{d['move']['cells']:,} cells"
    )


if __name__ == '__main__':
    d = design()
    report(d)
    print('q = 2^%d - %d p + 1, c_Q = %d' % (d['q'], *primes(d)))
    w = walk(d['D'], d['u'], d['delta'], d['delta3'])
    least = 4 * d['D'] * sqrt(d['u']) * 2 ** d['o']  # 4 r0 / B if Lean's radius r0 grows by sqrt(u) 2^o B a level
    print(
        f"log2 of radii: q/4p {d['q'] - d['p'] - 2}, R_2 {log2(w['R2'] * d['B']):.1f}, "
        f"R_2 at one embedding up to {log2(sqrt(DEG / 2) * w['R2'] * d['B']):.1f}, "
        f"Lean's small steps over all levels {log2(least * d['B']):.2f} or more"
    )
    s, mean = norm_test(d['D'], d['u'], d['tau'], 0, True)[:2]
    print(
        'log2 of the bound for the header at spreads 1.7, 1.8, 1.9: '
        + ', '.join(f"{(log(d['u'] * DEG) + s.star(x * x * mean, N // DEG, 1)) / log(2):.0f}" for x in (1.7, 1.8, 1.9))
    )
    print('\nnames   CS  Ring-LWE  collisions  bits left with rounds of 147 bits')
    for m in 16, 22:
        cs, lwe, col = losses(d, m)
        print(f'2^{m} {cs:6.1f} {lwe:9.1f} {col:11.1f} {bits_left(cs):10.1f}')
    M, half = 2**16, ITEMS // 2
    print(
        f'\nclashes of {half} names with {half} at M = 2^16: {half * half / M:.1f} on average, '
        f'some with probability {1 - (1 - half / M) ** half:.3f}'
    )
    print(f'leaf steps for {ITEMS} items in {SLOTS} slots fixed by names: {leaf_steps():.1f} on average')
    print('\ncore-SVP at width 8, with up to 2N samples: block size, classical and quantum bits')
    for name, n, bits in ('keys', N, d['Q']), ('fingerprint', NJ, QJ_BITS):
        b = lwe_block(n, 2 * n, 2.0**bits, S0 / sqrt(2 * pi))
        print(f'{name}: {b}, {core_svp(b):.1f}, {core_svp(b, True):.1f}')
