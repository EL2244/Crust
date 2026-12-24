#!/usr/bin/env python3
"""Parameters, sizes and reduction losses for Sections 6, 8 and 9 of hidden-queries-lattice-folds."""

from functools import lru_cache
from math import ceil, e, log, log2, pi, sqrt
from types import SimpleNamespace

SIGMA = 8 / sqrt(2 * pi)
KAPPA, F = 400, 2  # statistical parameter; children per merge
P, K_P, N_C, N_S = 65521, 3, 256, 64  # the leaf's prime, digits per element, core and largest cut
DEGREE = {150: 10, 270: 17}  # the leaf's extension degree, by the number of lanes
BLOCK = 624  # the LWE block size of ML-DSA-65


def cdiv(x, y):
    return -(-x // y)


def primal(n, lq, b, samples=None):
    """The condition of ePrint 2015/1092 at block size b, for a uniform secret."""
    ld = log2((pi * b) ** (1 / b) * b / (2 * pi * e)) / (2 * b - 2)
    d = round(sqrt((n + 1) * lq / ld))
    if samples is not None:
        d = min(d, samples + 1)
    return log2(SIGMA * sqrt(b)) <= (2 * b - d - 1) * ld + lq * (d - n - 1) / d


def block(n, lq, samples=None):
    return next((b for b in range(50, n) if primal(n, lq, b, samples)), None)


@lru_cache(None)
def dimension(lq, target=BLOCK):
    """The least n that reaches the target block size, with no limit on samples."""
    n = 50 * lq
    while primal(n, lq, target - 1):
        n += 1
    return n


def project(rows, t, w, mu):
    """The number of rows left after each step up."""
    out = []
    for _ in range(mu):
        rows = t * cdiv(rows, w)
        out.append(rows)
    return out


def entropy(deviation):
    """Bits per entry of a sum of many digits, modeled as a Gaussian."""
    return log2(deviation * sqrt(2 * pi * e))


def leaf(m, degree):
    """The counts of Section 5, with as many gates as fit."""
    h = m.bit_length() - 1
    degrees = {j: 1 if j == 1 else degree for j in range(1, h + 1)}
    drawn = N_C + h * N_S + sum(d * (5 + 2 * j) for j, d in degrees.items())
    columns = K_P * (1 + sum(cdiv(d, min(2**j, d)) for j, d in degrees.items()))
    return SimpleNamespace(h=h, drawn=drawn, nu0=drawn + degree * (h + 3), r0=columns, R0=1 + 2 * h)


def merge(t, log_cells, a, w, mu, k_d, target=BLOCK):
    """The least base and modulus that meet Section 2 under the short encoding, or None if the rows do not fit."""
    m, r, mu_d = int(2**log_cells // t), F * t * k_d, 0
    while a**mu_d < m:
        mu_d += 1
    left = project(m, t, w, mu)
    tau = sqrt(2 * log(4 * (m * t + r * sum(left))))  # the bound of Lemma 1 is one half
    b = 2
    while tau * b / 2 * sqrt(r / 2) > b // 2 * sum(b**i for i in range(k_d)):
        b += 1
    b_hat = sum(b**i for i in range(k_d))
    beta_tilde = 2 ** (mu + 2) * b_hat * b / 2 * (tau * sqrt(w / 2)) ** mu
    lq, need = 0, 1
    while lq < need:  # the no-wrap condition
        lq = ceil(need)
        m_tilde = m * lq + 2 * KAPPA
        lambda1 = 2 * SIGMA * sqrt(2 * log(2) * m * m_tilde * (m + KAPPA + 1)) * beta_tilde
        need = log2(2 ** (mu + 5) * b_hat * a**mu_d * (max(a, w) + 1) * lambda1)
    drawn, lf = 1 + a * mu_d + w * mu, leaf(m, DEGREE[t])
    nu_hat, nu = 0, lf.nu0 if lf.nu0 <= m else 1  # leave room for the leaf where it fits
    while nu_hat < nu:
        nu_hat = nu
        if nu_hat > m:
            return None
        kept = project(nu_hat, t, w, mu)
        nu = drawn + left[-1] + F * kept[-1]
    n, digit = dimension(lq, target), b / sqrt(12)
    elements = r * drawn + (r - F * t) * n + F * kept[-1] * (r - t)
    return SimpleNamespace(
        t=t,
        m=m,
        a=a,
        w=w,
        mu=mu,
        k_d=k_d,
        b=b,
        tau=tau,
        nu=nu,
        nu_hat=nu_hat,
        n=n,
        R=mu_d + mu + 3,
        lq=lq,
        m_tilde=m_tilde,
        lambda1=lambda1,
        drawn=drawn,
        leaf=lf,
        prover=elements * m,
        verifier=F * (nu_hat + sum(kept[:-1])) * t * m / 2,  # half of a challenge's entries are 0
        history=(elements * lq + left[-1] * r * entropy(digit * sqrt(w / 2) ** mu)) / 8,
        witness=m * t * entropy(digit * sqrt(r / 2)) / 8,
    )


@lru_cache(None)
def best(t, log_cells):
    grid = (
        merge(t, log_cells, a, t * i, mu, k_d)
        for a in range(2, 9)
        for i in range(2, 20)
        for mu in (1, 2, 3)
        for k_d in (2, 3)
    )
    return min((x for x in grid if x), key=lambda x: x.history)


def leaf_modulus(x, p, degree):
    return log2(2 * (2 + degree * (p // 2)) * x.lambda1 * p)


SHAPES = ('one merge', 1, 1), ('tree of 2^11 leaves', 11, 2047), ('chain of 2^11', 2048, 2048)


def reduction(x, depth, merges):
    """The number of types, the rows in a history, and the additions that one query costs the reduction."""
    rows = merges * x.drawn + (merges + 1) * x.leaf.drawn
    return depth * (x.R - 2) + x.leaf.R0, rows, 2 * x.m_tilde * (x.m + x.n) * rows


def lwe_queries(x, depth, merges, target=BLOCK):
    """log2 of the number of queries at which the LWE term reaches 1."""
    types, _, per_query = reduction(x, depth, merges)
    return 0.265 * target - log2(types * x.m_tilde * per_query)


def whole_bound(t, log_cells):
    """The terms of Theorem 1 side by side, and what a time T' asks of digests and of a pseudorandom function's key."""
    x = best(t, log_cells)
    k = max(x.a, x.w, N_C, DEGREE[t] * (5 + 2 * x.leaf.h))  # the most rows in one draw
    print(f't={t}, 2^{log_cells} cells, the whole bound:')
    for name, depth, merges in SHAPES:
        types, _, per_query = reduction(x, depth, merges)
        queries = min(t / 2 - 1, lwe_queries(x, depth, merges))
        time = queries + log2(per_query)
        print(
            f'  {name}: reaches 1 at 2^{queries:.1f} queries, statistical term 2^{log2(6 * types * sqrt(k)) - KAPPA / 2:.1f} Q,',
            f"2^{log2(per_query):.1f} additions a query, T' = 2^{time:.1f};",
            'key search term',
            ', '.join(f'2^{log2(2 * types + 2) + 2 * time - bits:.1f} at {bits} bits' for bits in (256, 384)) + ';',
            'digests cover',
            ', '.join(f'2^{bits / 3 - log2(per_query):.1f} queries at {bits} bits' for bits in (256, 384)),
        )


def chain(log_cells):
    """What a chain of 2^11 merges at t=150 gives the verifier."""
    x = best(150, log_cells)
    leaf_bytes = x.leaf.r0 * (x.n + x.leaf.nu0) * x.lq / 8
    points = x.R + x.mu - 1
    hashed = points * 2**21 * (x.history + leaf_bytes)  # each point spells out half the chain on average
    rows = reduction(x, 2048, 2048)[1] * x.m * x.lq / 8
    print(
        f"chain of 2^11, t=150, 2^{log_cells} cells: leaves' messages {2049 * leaf_bytes / 1e9:.0f} GB,",
        f'rows to expand {rows / 1e12:.1f} TB, hashing without a cache {hashed / 1e15:.1f} PB at {points} points a merge',
    )


def report(t, log_cells):
    x = best(t, log_cells)
    m, n, lq, lf = x.m, x.n, x.lq, x.leaf
    row = m * lq / 8e9
    print(
        f't={t}, 2^{log_cells} cells: m={m} a={x.a} w={x.w} mu={x.mu} k_d={x.k_d} b={x.b} tau={x.tau:.1f}',
        f"nu'={x.nu} nu_hat={x.nu_hat} n={n} R={x.R} log2(q)={lq}",
    )
    print(f'  block size {block(n, lq)} with unlimited samples, {block(n, lq, m) or "none (m < n)"} with m samples')
    print(
        f'  messages {x.history / 1e6:.1f} MB (2^11 merges: {x.history * 2048 / 1e9:.0f} GB),',
        f'witness {x.witness / 1e6:.2f} MB, commitment {n * lq / 8e3:.0f} kB,',
        f'digit column {m * log2(x.b) / 8e3:.1f} kB',
    )
    print(f'  drawn rows {x.drawn * row:.2f} GB, matrix M {x.nu * row:.2f} GB, matrix A {n * row:.2f} GB')
    print(
        f'  log2 of operations: prover {log2(x.prover):.1f}, verifier {log2(x.verifier):.1f},',
        f'root witness {log2((n + x.nu) * m * t):.1f}',
    )
    print(
        f'  leaf with e={DEGREE[t]}: 2^{lf.h} gates, nu_0={lf.nu0} r_0={lf.r0} R_0={lf.R0},',
        f'log2(q) > {leaf_modulus(x, P, DEGREE[t]):.1f}, messages {lf.r0 * (n + lf.nu0) * lq / 8e6:.1f} MB,',
        f'rows {lf.nu0 * row:.2f} GB, trace {2 * m / 1e6:.2f} MB',
    )
    if lf.nu0 > m:
        print('  this leaf does not fit')
        return
    print(f'  rows drawn: merge {x.drawn}, leaf {lf.drawn}')
    c1 = x.m_tilde * (m + n) * min(x.drawn, lf.drawn)  # Theorem 1, in elements modulo q
    c2 = max(8 * x.history / lq * (x.R + x.mu - 1), lf.r0 * (n + lf.nu0) * 2 * lf.R0)
    print(f'  c_1/c_2 at least 2^{log2(c1 / c2):.1f}')
    for name, depth, merges in SHAPES:
        types, _, per_query = reduction(x, depth, merges)
        hybrids = types * x.m_tilde
        loss = log2(hybrids * per_query)
        memory = hybrids * (n * lq + 5 * m)  # secrets, and five bits per noise entry
        print(
            f'  {name}: loss {loss:.1f} bits, LWE term reaches 1 at 2^{0.265 * BLOCK - loss:.1f} queries,',
            f'memory 2^{log2(memory):.1f} bits',
        )


if __name__ == '__main__':
    for size in (150, 20), (150, 22), (150, 24), (150, 26), (270, 20), (270, 24):
        report(*size)
    print(
        f'leaf with a 31-bit prime and e=5 at t=150, 2^20 cells: log2(q) > {leaf_modulus(best(150, 20), 2 ** 31 - 1, 5):.1f}'
    )
    for t in DEGREE:
        first = next(i / 2 for i in range(40, 60) if best(t, i / 2).history < best(t, i / 2).witness)
        print(f't={t}: the messages of a merge are smaller than a witness from 2^{first} cells')
    print(f'without fresh rows, t=150: {log2(2 * best(150, 20).tau * sqrt(F * 150 / 2)):.1f} bits of modulus per level')
    for size in (150, 20), (150, 24), (270, 24):
        whole_bound(*size)
    for log_cells in 20, 24:
        chain(log_cells)
    # Selectors from random polynomials of degree 4Q: m coefficients a row, computed and uncomputed, a product as one
    # step
    x = best(150, 20)
    types, rows, _ = reduction(x, 1, 1)
    print(
        'one merge, t=150, 2^20 cells, with a many-wise independent function: LWE term reaches 1 by',
        f'2^{(0.265 * BLOCK - log2(types * x.m_tilde * 2 * rows * x.m * 4)) / 2:.1f} queries',
    )
    x = best(270, 24)
    for name, depth, merges in SHAPES[0], SHAPES[2]:
        wider = lambda target: merge(270, 24, x.a, x.w, x.mu, x.k_d, target)
        target = next(b for b in range(BLOCK, 2000) if lwe_queries(wider(b), depth, merges, b) >= 128)
        print(
            f't=270, 2^24 cells, {name}, LWE term below 1 until 2^128 queries: block size {target},',
            f'n={wider(target).n}, messages {wider(target).history / 1e6:.1f} MB',
        )
