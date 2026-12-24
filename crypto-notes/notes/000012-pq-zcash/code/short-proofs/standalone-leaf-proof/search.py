# The shortest proof for a given field, code length and bound on the opening round's grinding, by the size
# formula of the page. It uses floating-point logarithms; rounds.py checks the registered sets exactly.
from math import log2, gcd, ceil
import numpy as np
from scipy.special import gammaln
from sets import SETS, opening_threshold, cap

GP = 12


def lc(n, k):
    return (gammaln(n + 1.) - gammaln(k + 1.) - gammaln(n - k + 1.)) / np.log(2)


def lsum(x):
    m = np.max(x)
    return m + log2(np.sum(2. ** (x - m)))


def halvings(n):
    for pads in range(1, 6):
        m, f = n + pads, 0
        while m > 5:
            m, f = (m + 1) // 2, f + 1
        if pads >= m:
            return f, m, pads


def pin_degree(lam, L, D, k, r, n, a):
    """The least t, with its t0 and -log2 mu, for which steps 1 and 6 reach lambda + 0.09 bits."""
    d, goal = k - 1, GP - lam - .09
    t0s = np.arange(1, a - d + 1)
    ok = np.nonzero(lc(n, d) + lc(n, t0s) - lc(a, d) - 2 * L * t0s < goal - 2)[0]
    if not len(ok) or -2 * L * D > goal - 2:
        return None
    t0 = int(t0s[ok[0]])
    s, u = np.meshgrid(np.arange(t0), np.arange(t0))
    s, u = s[s + u < t0], u[s + u < t0]
    w = -2 * L * (s + u) + u * log2(n) - gammaln(u + 1.) / np.log(2)
    c = (s + 1) * L - log2(2 ** L - 1) + lc(n, k + s) - lc(a - u, k + s)
    two = a - u >= k + 2 * s
    c[two] = np.minimum(c[two], lc(n, k + 2 * s[two]) - lc(a - u[two], k + 2 * s[two]))
    m = ceil(2 - goal)
    if s[w > -m].max() >= D:
        return None
    need = max(2 * lsum(c + np.minimum(0, w + m)) + log2(k + 2 * t0 + r),
               log2(r) + lam - 2 + lc(n, 2) + lsum(lc(n, d + np.arange(t0))))
    t = max(t0, ceil((need - goal + 1) / L))
    while gcd(t, L) > 1:
        t += 1
    return t, t0, m


def size(p, nl, L, D, k1, k2, r, q, t, sib):
    nu, kap, e0 = (p['calls'] - 1).bit_length(), L * D, q // k2 + 1
    lay = sum(2 * nu + 2 * f + m for f, m, _ in (halvings(960 * 24 // nl + (0 if l else p['glue'])) for l in range(nl)))
    return (p['digest'] * (sib + 3) + p['salt'] * q + L * (q * r + t + 2 * k1 - 1 + e0 - D + (k2 - 1) * D + 2 * k1 * k2)
            + kap * ((kap - 1).bit_length() + lay)) / 8 + 35


def rows(p, nl, kap, per_row):
    nu = (p['calls'] - 1).bit_length()
    pads = sum(2 * nu + 2 * f + x for f, _, x in (halvings(960 * 24 // nl + (0 if l else p['glue'])) for l in range(nl)))
    return ceil((p['calls'] * ceil((p['input'] + 1600 * (24 // nl - 1)) / kap) + ceil(p['aux'] / kap) + pads + (kap - 1).bit_length()) / per_row) + 5


def search(p, lam, L, D, n0, h, grind):
    n, found, sib = n0 << h, [], {}
    a = np.arange(45, n)  # for each q, the largest a that the opening round allows
    top = {q: 44 + int(np.sum(lc(n, q) - lc(a - 1, q) + grind >= lam + .1)) for q in range(8, 45)}
    for nl in (4, 6, 8, 12):
        for k1 in range(2 * D, 9 * D, D):
            for k2 in range(4, 30):
                for q in range(8, 45):
                    k, r = k1 * k2 + q + 1, rows(p, nl, L * D, k1 // D * k2)
                    a = top[q]
                    if a < k + 8 or (k1 - D) * (k2 - 3) < q:
                        continue
                    found.append((size(p, nl, L, D, k1, k2, r, q, 0, q * (log2(n / q) - 1.2)), nl, k1, k2, q, r, k, a))
    best = None
    for low, nl, k1, k2, q, r, k, a in sorted(found):
        if best and low > best[0]:
            break
        x = pin_degree(lam, L, D, k, r, n, min(a, 3 * k))
        if x and 2 * (k1 * k2 + 1) >= x[0]:
            sib[q] = sib.get(q) or cap(n0, h, q)[2]
            b = size(p, nl, L, D, k1, k2, r, q, x[0], sib[q])
            if not best or b < best[0]:
                best = (b, nl, k1, k2, r, q, min(a, 3 * k)) + x
    return best


if __name__ == '__main__':
    glue = {55: (494, 3445), 56: (493, 3189), 63: (526, 3477), 337: (9172, 20219), 873: (0, 0)}  # from tests.out
    show = '%.0f bytes: rounds per segment %d, k1 %d, k2 %d, r %d, q %d, a %d, t %d, t0 %d, -log mu %d'
    for name, st, calls, lam, nl, L, D, k1, k2, r, n0, h, q, a, t, t0, m in SETS:
        p = dict(calls=calls, glue=glue[calls][0], aux=glue[calls][1], input=1280, digest=256, salt=512)
        gr = 64 - log2(opening_threshold(lam, n0 << h, q, a))
        print(name, 'formula %.0f bytes | shortest at this field, length and grinding' % size(p, nl, L, D, k1, k2, r, q, t, cap(n0, h, q)[2]),
              show % search(p, lam, L, D, n0, h, gr + .01), flush=True)
    # Profile P2: 392-bit values, so two children for each node, paths of 38 levels, and two calls for a hash of
    # three or four values. The glue and the auxiliary bits grow in proportion.
    p = dict(calls=2 * 38 + 21 + 8, glue=600, aux=5300, input=1064, digest=392, salt=656)
    for n0, h, gr in ((1, 16, 16), (1, 18, 20)):
        print('P2, %d calls, n = 2^%d, grinding %d:' % (p['calls'], h, gr), show % search(p, 258, 18, 14, n0, h, gr), flush=True)
