#!/usr/bin/env python3
"""One move of the scheme at toy size, under planted keys: the selector lemma and Lemma N.

The ring has degree 64 and the subring degree 8. A digest has a header, two groups of one row and two lanes.
The keys hold a selector planted at a target name, a reader that loads, and a sentinel with message 0."""

import random
from math import sqrt

from params import is_prime

N, DEG, NAMES = 64, 8, 8
STEP = N // DEG
p, C = 2**16, 2**6
q = next(x for x in range(2**52 + 1 - p, 0, -p) if is_prime(x))
P = 2**58
Q = next(x for x in range(P * q + (5 - P * q) % 8, 2 * P * q, 8) if is_prime(x))
N1, N2, L, PIECES = 4, 2, 5, 2  # selector: n_1, n_2, digits of each gadget, pieces of Df
W, WD = -(-(Q.bit_length() + 1) // L), -(-(q.bit_length() + 1) // PIECES)
ENC = pow(4, -1, q) * ((q - 1) // p) % q  # o = 1
rng = random.Random(1)


def centered(x, m):
    return (x + m // 2) % m - m // 2


def mul(a, b):
    out = [0] * N
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j < N:
                    out[i + j] += x * y
                else:
                    out[i + j - N] -= x * y
    return out


def add(*v):
    return [sum(x) for x in zip(*v)]


def scale(c, a):
    return [c * x for x in a]


def mono(k):
    """X^k."""
    return [(-1) ** (k // N % 2) * (i == k % N) for i in range(N)]


def dot(a, b):
    return add(*(mul(x, y) for x, y in zip(a, b)))


def keep(a, step):
    """The component in Z[X^step]: Tr for step = STEP, Cl for step = N1."""
    return [x * (i % step == 0) for i, x in enumerate(a)]


def digits(a, w, n, m):
    """n balanced digits of w bits for each coefficient, taken modulo m."""
    a, out = [centered(x, m) for x in a], []
    for _ in range(n):
        out.append([centered(x, 2**w) for x in a])
        a = [(x - d) >> w for x, d in zip(a, out[-1])]
    assert not any(a)
    return out


uniform = lambda m: [rng.randrange(m) for _ in range(N)]
small = lambda s: [round(rng.gauss(0, s)) for _ in range(N)]
ZERO, ONE = [0] * N, mono(0)
UN = [[ONE if r == c else ZERO for c in range(4)] for r in range(3)] + [[ZERO] * 3 + [mono(-c)] for c in range(2)]


def selector_keys(beta):
    s, sig = [small(3.2) for _ in range(PIECES)], [small(3.2) for _ in range(PIECES)]
    powers = add(*(scale(pow(beta, k, Q), mono(-k)) for k in range(N1)))
    a = {(i, d): uniform(Q) for i in range(N2) for d in range(L)}
    abar = {(c, d): uniform(Q) for c in range(N1) for d in range(L)}
    b = [
        {
            (i, d): add(mul(s[j], x), small(3.2), scale(P * 2 ** (WD * j + W * d) * pow(beta, N1 * i, Q), powers))
            for (i, d), x in a.items()
        }
        for j in range(PIECES)
    ]
    bbar = [
        {
            (c, d): add(mul(sig[j], x), small(3.2), scale(-(2 ** (W * d)), keep(mul(mono(c), s[j]), N1)))
            for (c, d), x in abar.items()
        }
        for j in range(PIECES)
    ]
    return (a, b, abar, bbar), sig


def select(keys, first, second):
    """The ciphertext (sa, sb) for a split of the names."""
    a, b, abar, bbar = keys
    names, bz = first + second, [0] * NAMES
    for x in first:  # Lagrange interpolation modulo Q
        term, den = [1], 1
        for y in names:
            if y != x:
                term = [(lo - y * hi) % Q for lo, hi in zip([0] + term, term + [0])]
                den = den * (x - y) % Q
        bz = [(z + c * pow(den, -1, Q)) % Q for z, c in zip(bz, term + [0] * NAMES)]
    D = {(i, d): x for i in range(N2) for d, x in enumerate(digits(bz[N1 * i : N1 * i + N1] + [0] * (N - N1), W, L, Q))}
    a1 = add(*(mul(D[k], a[k]) for k in D))
    Dbar = {(c, d): x for c in range(N1) for d, x in enumerate(digits(keep(mul(mono(-c), a1), N1), W, L, Q))}
    sa = add(*(mul(Dbar[k], abar[k]) for k in Dbar))
    sb = [
        add(keep(add(*(mul(D[k], b[j][k]) for k in D)), N1), *(mul(Dbar[k], bbar[j][k]) for k in Dbar))
        for j in range(PIECES)
    ]
    return sa, sb


def column(xi, omega, message, free=False):
    """A key column with the reader's message planted in row 1 and the sentinel's message 0 in row 4."""
    col = [uniform(Q) for _ in range(5)]
    col[1] = [x % Q for x in add(message, small(6.4), scale(-1, mul(xi[0], col[0])))]
    if not free:
        col[4] = [x % Q for x in add(small(1000), scale(-1, dot(omega[:4], col[:4])))]
    return col


def apply(cols, values):
    return [add(*(mul(c[r], x) for c, x in zip(cols, values))) for r in range(5)]


def rnd(rows, coarse, dither):
    out = []
    for r, row in enumerate(rows):
        c = coarse if r in (1, 2) else 1
        y = [c * (centered(x + (rng.randrange(c * P) if dither else 0), Q) // (c * P)) for x in row]
        out.append(keep(y, STEP) if r > 2 else y)
    return out


def child():
    edge = lambda m: [rng.choice((-(m // 2), m // 2 - 1, rng.randrange(m) - m // 2)) for _ in range(N)]
    E = [edge(q), scale(C, edge(q // C)), scale(C, edge(q // C)), keep(edge(q), STEP), keep(edge(q), STEP)]
    return edge(p), E


def trial():
    names = rng.sample(range(1, 2**16), NAMES)
    first, second, beta = names[:3], names[3:], rng.choice(names)
    sel, sig = selector_keys(beta)
    xi = [small(6.4), ONE, ZERO, ZERO, ZERO]
    omega = [small(1000), small(30), small(30), keep(small(30), STEP), ONE]
    load = [scale(-P, xi[0]), scale(-P * C, ONE), ZERO, scale(P * ENC, ONE)]
    K = [column(xi, omega, m) for m in load]
    kappa, A0 = column(xi, omega, ZERO, free=True), [column(xi, omega, ZERO) for _ in range(4)]
    index = [(d, j, c) for d in range(L) for j in range(PIECES) for c in range(4)]
    Ksig = [
        [add(x, scale(-(2 ** (W * d)), mul(sig[j], UN[r][c]))) for r, x in enumerate(column(xi, omega, ZERO))]
        for d, j, c in index
    ]

    (pi1, E1), (pi2, E2) = child(), child()
    inp = lambda pi, E: [E[0], [x // C for x in E[1]], [x // C for x in E[2]], pi]
    in1, in2 = inp(pi1, E1), inp(pi2, E2)
    sa, sb = select(sel, first, second)
    diff = apply(K, [add(x, scale(-1, y)) for x, y in zip(in1, in2)])
    Df = rnd([add(scale(P, x), scale(-P, y), z) for x, y, z in zip(E1, E2, diff)], 1, False)
    packed = Df[:3] + [add(Df[3], mul(mono(1), Df[4]))]
    pieces = list(zip(*(digits(x, WD, PIECES, Q) for x in packed)))
    dsa = digits(sa, W, L, Q)
    bit = [add(*(mul(sb[j], dot(UN[r], pieces[j])) for j in range(PIECES))) for r in range(5)]
    mask = [[rng.randrange(2**44) - 2**43 for _ in range(N)] for _ in A0]
    E = rnd(
        [
            add(scale(P, e), *rest)
            for e, *rest in zip(
                E2,
                kappa,
                apply(K, in2),
                bit,
                apply(Ksig, [mul(dsa[d], pieces[j][c]) for d, j, c in index]),
                apply(A0, mask),
            )
        ],
        C,
        True,
    )

    pi, Ec = (pi1, E1) if beta in first else (pi2, E2)
    seen = dot(xi, E)
    decoded = [(2 * p * (4 * x % q) + q - 1) // (2 * (q - 1)) % p for x in seen]
    reader = max(abs(centered(x - ENC * y, q)) for x, y in zip(seen, pi))
    khat = [[(2 * x + P) // (2 * P) for x in row] for row in kappa]
    phase = lambda F: keep(dot(omega, [add(x, scale(-1, y), scale(-1, z)) for x, y, z in zip(E, F, khat)]), STEP)
    norm = lambda v: sqrt(sum(centered(x, q) ** 2 for x in v))
    return beta in first, decoded == [x % p for x in pi], reader, norm(phase(Ec)), norm(phase(E2 if Ec is E1 else E1))


if __name__ == '__main__':
    print(
        f'bits of p, q, Q: {p.bit_length() - 1}, {q.bit_length()}, {Q.bit_length()}; decoding allows an error of {q // (16 * p):.2e}'
    )
    print('target in  payload decoded  reader error  sentinel on that child  on the other child')
    for _ in range(8):
        side, ok, reader, near, far = trial()
        print(f"child {2 - side} {str(ok):>17} {reader:13.2e} {near:23.2e} {far:19.2e}")
