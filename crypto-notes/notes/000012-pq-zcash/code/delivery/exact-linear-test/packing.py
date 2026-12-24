# Runs the packed evaluation of Appendix D at full size and compares its noise with Lemma 7.
# 2^L groups of 64 clues share one mask. Clues are uniform, or have every digit at an end of its range.
import numpy as np
from wallet_model import Packing, Q, D

q, DU, DV, k, t = 2**27, 2**9, 2**19, 32, 64
rg = np.random.default_rng(1)
I = np.int64


def power(a, e):
    return pow(int(a), int(e), Q)


psi = power(5, (Q - 1) // (2 * D))
tw = np.array([power(psi, i) for i in range(2 * D)], I)
rev = np.array([int(format(i, '011b')[::-1], 2) for i in range(D)])


def cyc(a, sgn):  # cyclic transform of length D along the last axis
    a = a[..., rev]
    h = 1
    while h < D:
        w = tw[(sgn * np.arange(h) * (D // h)) % (2 * D)]
        a = a.reshape(a.shape[:-1] + (D // (2 * h), 2, h))
        x, y = a[..., 0, :], a[..., 1, :] * w % Q
        a = np.stack([(x + y) % Q, (x - y) % Q], -2).reshape(a.shape[:-3] + (D,))
        h *= 2
    return a


ntt = lambda a: cyc(a % Q * tw[:D] % Q, 1)
intt = lambda a: cyc(a, -1) * tw[(-np.arange(D)) % (2 * D)] % Q * power(D, Q - 2) % Q
# inner product of vectors of ring elements, in the transform domain
dot = lambda a, b: (a * b % Q).sum(-2) % Q
cen = lambda a, m=Q: (a + m // 2) % m - m // 2
tern = lambda *s: rg.integers(-1, 2, s)
xs = np.arange(-40, 41)
pr = np.exp(-(xs**2) / (2 * 3.19**2))
err = lambda *s: rg.choice(xs, s, p=pr / pr.sum())


# a = r + sum g1 B1^i a_i, with |r| <= g1/2 and |a_i| <= B1/2
def digits(a, P):
    a = cen(a)
    a = (a - cen(a, P.g1)) // P.g1
    o = []
    for i in range(P.dg - 1):
        o.append(cen(a, P.B1))
        a = (a - o[-1]) // P.B1
    assert abs(a).max() <= P.B1 // 2
    return o + [a]


def block0(u, s):  # [u s] over the integers, for rows u
    S = np.zeros((D, k), I)
    for c in range(k):
        i = c * t - np.arange(D)
        S[:, c] = np.where(i >= 0, 1, -1) * s[i % D]
    return u @ S


def run(P, extreme):
    G = 2**P.L
    s = tern(D)
    dig = (
        rg.integers(0, 2, (G, t, P.d0, D)) * (P.B - 1) - P.B // 2
        if extreme
        else rg.integers(-P.B // 2, P.B // 2, (G, t, P.d0, D))
    )
    u = sum(dig[:, :, i] * P.B**i for i in range(P.d0))
    v = rg.integers(0, 256, (G, t, k))
    # x, less the part that the wallet adds: the offset and the dithers
    want = (DV * v - DU * block0(u.reshape(-1, D), s).reshape(G, t, k)) % q
    sh = np.zeros((t, D), I)
    sh[0, ::t] = s[0::t]  # s^_0 = s_0, s^_j = Z s_(t-j)
    for j in range(1, t):
        b = s[t - j :: t]
        sh[j, t::t] = b[:-1]
        sh[j, 0] = -b[-1]
    z = [tern(D)]
    a0 = rg.integers(0, Q, (t * P.d0, D))
    msg = np.concatenate([(Q >> 18) * P.B**i * sh for i in range(P.d0)])
    key = (ntt(msg + err(t * P.d0, D)) - a0 * ntt(z[0])) % Q
    # D_(g,i,j) = sum_l X^l u^(l)_(j,i)(Z)
    Dg = ntt(dig.reshape(G, t, P.d0, k, t).transpose(0, 2, 4, 3, 1).reshape(G, P.d0 * t, D))
    # body - mask z = plaintext + noise
    body = (ntt((Q >> 8) * v.transpose(0, 2, 1).reshape(G, D)) - dot(Dg, key)) % Q
    mask = dot(Dg, a0)
    for lev in range(1, P.L + 1):
        mu = rg.integers(0, Q, (2 * P.dg, D))
        nz = [tern(D) for _ in range(2**lev)]
        E = ntt(np.stack(digits(intt(mask), P), 1).reshape(-1, 2 * P.dg, D))
        span = 2**lev
        # ciphertext c of each group: child (c >> (lev-1)) of node c mod 2^(lev-1)
        for c in range(span):
            m = np.zeros((2, P.dg, D), I)
            m[c >> (lev - 1)] = [P.g1 * P.B1**i * z[c % (span // 2)] for i in range(P.dg)]
            kc = (ntt(m.reshape(-1, D) + err(2 * P.dg, D)) - mu * ntt(nz[c])) % Q
            body[c::span] = (body[c::span] - dot(E, kc)) % Q
        mask = dot(E, mu)
        z = nz
    m = cen(intt(mask))
    m = m - cen(m, P.dm)
    got = intt((body - ntt(m) * ntt(np.array(z))) % Q).reshape(G, k, t).transpose(0, 2, 1)
    return cen(got - np.round(want * (Q / q)).astype(I))


for P in (Packing(32, 3, 2, 8, 4, 15), Packing(32, 3, 3, 6, 4, 17)):
    for ex in (0, 1):
        e = run(P, ex)
        # fmt: off
        print(
            'd0 %d dg %d lb %d L %d ub %d, %s clues: noise deviation %.0f, largest %d of %d coefficients; sigma_ses %.0f, bound %.0f'
            % (
                P.d0, P.dg, P.lb, P.L, P.ub, ('uniform', 'extreme')[ex], e.std(), abs(e).max(), e.size, P.deviation(),
                P.noise(384000),
            )
        )
        # fmt: on
