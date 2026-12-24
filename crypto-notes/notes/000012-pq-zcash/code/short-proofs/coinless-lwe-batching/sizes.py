#!/usr/bin/env python3
"""Sizes of the schemes of Theorems 1 to 5, found by iterating their parameter conditions.

Each LWE dimension is 60 log2(modulus). The reductions' losses are reported, and do not enlarge it."""

from math import ceil, log, log2, pi, sqrt

LAM, GATES, DEPTH, ROUNDS = 128, 2**17, 12, 12


def dim(log_modulus):
    return 60 * log_modulus


def noise_bound(n, loss, samples):
    """The tail bound beta of Section A, for Gaussian parameter 2 sqrt(n)."""
    return ceil(2 * sqrt(n) * sqrt((LAM + log2(2 * loss * samples)) * log(2) / pi))


def hash_modulus(ell, beta, eta=1 / 48):
    return ceil(log2(3 * ell * (beta + 1)) - log2(eta))


def second_set(lgP, target):
    t = 13 * (dim(lgP) * lgP + ceil(target))
    return t, int(t / (13 * log2(48 * t)))


def theorem1(l=DEPTH, lanes=False):
    L, b, lgP, beta = 64, 32, 32, 2
    for _ in range(ROUNDS):
        n = dim(L)
        m = n * L
        m1, m2 = m + LAM + l * m, 2 * m + LAM + L
        varpi = 2 * b * m2
        r = 4 * varpi * m1**2
        if lanes:
            tk, rk = second_set(lgP, LAM)
            count = -(-r // rk)
            r, t = count * rk, count * tk
        else:
            t = ceil(7 * (dim(lgP) * lgP + r * log2(48 * r) + LAM))
            tk, rk = t, r
        mu = (varpi * m1 + 4) * t
        T = -(-8 * mu // r)
        V = 4 * m1**2 * b * m
        b = ceil(2 + log2(max((1 + T * rk) * V, r * V * V)))
        beta = noise_bound(n, L * tk, tk * m)
        lgP = hash_modulus(tk * m, beta)
        theta = beta * m1 * (2**b + T * sqrt(rk) * 2 ** (b / 2))
        L = 2 * ceil(log2(10 * m1**2 * b * m * theta))
    assert beta <= m1
    digest = n * m * L
    return dict(
        proof=(2 * GATES + 2 * l * mu // m2) * digest,
        string=n * m1 * L + tk * (tk * m + 1) * lgP + tk * rk,
        lgq=L,
        work=(2 * GATES * m2 + 2 * l * mu) // rk * tk * tk * m,
        loss=L * tk,
        key_rows=tk,
        beta=beta,
        per_gate=2 * digest,
    )


def theorem2(k, T, nu, eta=1 / 96):
    L, lgP, t, beta = 512, 100, 2**20, 2**11
    for _ in range(5):
        n = dim(L)
        ell = t * nu * n * L
        N = (t + T) * nu
        Dp = T + 1 + T * sqrt(nu)
        p = max(nu * (2 * Dp / eta) ** 2, t * nu * Dp**2 + 2 * N + 10)
        k1 = 1 + p * k * beta
        B = k1 * sqrt(nu)
        Dq = k1 * (T + 1) + T * B
        L = ceil(log2(max(B * B + nu * (2 * Dq / eta) ** 2, t * nu * (Dq**2 + k1**2) + (N + 5) * (Dq + k1))))
        maps = nu * (L + ceil(log2(p)))
        beta = noise_bound(n, maps * t, ell)
        lgP = hash_modulus(ell, beta, eta)
        t = ceil((1 + dim(lgP) * lgP + LAM + log2(maps)) / -log2(2 / 3 + 2 * eta))
    return dict(
        proof=N * n * L + (T + 1) * k * k * ceil(log2(t * nu + 1)) + k * t * nu * ceil(log2(2 * T + 3)),
        string=n * k * L + t * (ell + 1) * lgP,
        lgq=L,
        work=T * t * ell,
        loss=maps * t,
        key_rows=t,
        beta=beta,
        witnesses=k * N,
        k=k,
        T=T,
        nu=nu,
        lgP=lgP,
    )


def theorem2_shrinking(factor):
    """The smallest batch, on a grid of half powers of 2, whose proof is at most its witnesses divided by factor."""

    def grid(lo, hi):
        return [round(2 ** (i / 2)) for i in range(2 * lo, 2 * hi + 1)]

    splits = (theorem2(k, T, nu) for k in grid(22, 30) for T in grid(24, 32) for nu in grid(30, 40))
    return min((s for s in splits if factor * s['proof'] <= s['witnesses']), key=lambda s: s['witnesses'])


def theorem3(d=DEPTH):
    L, lgP, maps = 64, 32, 1
    for _ in range(ROUNDS):
        n = dim(L)
        m = n * L
        t, r = second_set(lgP, LAM + log2(maps))
        maps, ell = (2 * t + 1) * (L + 8), t * (2 * t + 1) * m
        beta = noise_bound(n, maps * t, ell)
        lgP = hash_modulus(ell, beta)
        J, T = d + max(0, ceil(log2(GATES / t))), -(-t // r)
        lgB0 = log2(3) + 2 * J * log2(t + 1) + d * log2(2 * m)
        L = ceil(10 + log2(2 * d * m * beta) + lgB0 + 2 * J * T * log2(1 + 64 * r))
    labels, vectors = 6 * GATES * t + (2 * d + 1) * t * t, 2 * d * (t * t + 2 * t)
    return dict(
        proof=labels * m + vectors * m * ceil(lgB0 + 1),
        string=d * m * m + t * (ell + 1) * lgP + t * r,
        lgq=L,
        work=2 * J * T * t * ell,
        loss=maps * t,
        key_rows=t,
        beta=beta,
        T=T,
    )


def merging(target=None, d=DEPTH, kappa=40):
    """Theorem 4 with weighted selectors or, given a target, Theorem 5 with fixed ones.

    The circuit is estimated at four wires and four constraints per added bit, and for Theorem 5 it
    leaves out the hash H. There t makes 2^d N' 6 2^-t, the error per evaluation of H, at most 2^-target."""
    L1, L2, lgP, N, maps = 64, 64, 32, GATES, 1
    for _ in range(ROUNDS):
        L = L1 + L2
        n1, m = dim(L), dim(L2) * L2
        label = (n1 + 1) * L
        if target:
            t = ceil(target + d + log2(12 * N))
            beta = beta1 = noise_bound(n1, 2 * N, N)
            slack, hashing, key = (2 * d + 1) * log2(2 * t + 5), 0, 0
        else:
            t, r = second_set(lgP, LAM + log2(2 * N * maps))
            T, S = -(-(t + 2) // r), max(2 * t + 3, m * d)
            maps, ell = S * (L + 8), t * S * label
            beta = noise_bound(n1, 2 * N * maps * t, N)
            beta1 = kappa * (m + 1) * beta
            lgP = hash_modulus(ell, beta)
            key = t * ell * lgP
            slack, hashing = (2 * d * T + 1) * log2(1 + 64 * r), 3 * T * key
        listed = t * t + 2 * t + (t + 1) * m * d  # labels in Lambda
        folds = t * (t + 2) * (3 * t + 4 + m * d)  # additions in the three folds
        traces = 2 * listed * label  # additions in A iota, for both children
        N = GATES + 4 * d * (hashing + label * (traces + folds + 2 * d * m * m))
        lgBd = 2 + 2 * d * log2(t + 2 * m + 3)
        lgB = log2(N * beta) + lgBd + slack
        L1, L2 = ceil(log2(8 * m) + lgB), ceil(log2(256 * d * m * beta1 * N) + lgB)
    out = dict(
        proof=N * (t * t + 2 * t + t * m * d + m) * ceil(lgBd + 1),
        string=N * label + key,
        lgq=L,
        work=listed * N * n1,
        loss=2 * N,
        key_rows=t,
        beta=beta,
        merge=N * (folds + 2 * m * m + 2 * (t + 1) ** 2 * n1),
        circuit=N // d,
    )
    if not target:
        out.update(loss=2 * N * maps * t, loss_on_A=2 * N, T=T)
    return out


def show(name, row):
    print(name)
    for key, value in row.items():
        print('  %-10s %s' % (key, value if value < 10**6 else '2^%.2f' % log2(value)))


if __name__ == '__main__':
    show('Theorem 1', theorem1())
    show('Theorem 1 with lanes', theorem1(lanes=True))
    show('Theorem 1 at k = 2^52', theorem1(52))
    for factor, share in (2, 'halves'), (6, 'falls to a sixth of'):
        row = theorem2_shrinking(factor)
        show('Theorem 2(a), where it first %s the witnesses' % share, row)
        print('  exactly    k = %(k)d, T = %(T)d, nu = %(nu)d, t = %(key_rows)d' % row)
    show('Theorem 3', theorem3())
    show('Theorem 4', merging())
    show('Theorem 5, error 2^-128 per evaluation', merging(128))
    show('Theorem 5, error 2^-256 per evaluation', merging(256))
