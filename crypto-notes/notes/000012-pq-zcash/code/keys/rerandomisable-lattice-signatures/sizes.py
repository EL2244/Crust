# Norms and core-SVP block sizes of the lattice instances, tail bounds of the link, and the search for the shortest set at the SIS block sizes of ML-DSA-65 and ML-DSA-87.
import os, sys
from math import sqrt, log, log2, exp, pi, e, sin, cos, lgamma, erf, floor
from scipy.optimize import minimize_scalar
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import delta, lwe_block
q, n, FORK = 8380417, 256, 1.458
SIS = {'ML-DSA-65': 638, 'ML-DSA-87': 909}   # SIS block sizes in the Dilithium specification
STRONG = {'ML-DSA-65': 602, 'ML-DSA-87': 868}   # the same for strong unforgeability
ETA = {'ML-DSA-65': (4, 6, 5), 'ML-DSA-87': (2, 8, 7)}   # eta, rows and columns of the standard's key instance
T0 = 67800 / (1024 * cos(pi / 8) - 8)

def limit(b, k, l, q=q):
    """Norms below this value need block size b or more, for k rows and l + 1 + k columns."""
    d = delta(b - 1)
    return min(q, min(d ** (m - 1) * q ** (k * n / m) for m in range(k * n, (k + l + 1) * n + 1)))

def low_tail(k, dh, R):
    """lg Pr[|t_lo| >= R] for uniform t, by Chernoff's bound."""
    g = lambda t: k * n * log(sum(exp(t * x * x) for x in range(-dh // 2, dh // 2)) / dh * (1 + dh / q)) - t * R * R
    return minimize_scalar(g, bounds=(0, 40 / dh ** 2), method='bounded', options=dict(xatol=1e-12)).fun / log(2)

def norms(k, l, eta, N, D, dh, R1, E, Rt, B, cap2, T=T0):
    """R1 bounds |r|^2 and E bounds |e| of honest shifts; cap2 is the squared cap of the link, None for ranges only."""
    s1, s2 = eta * sqrt(l * n), eta * sqrt(k * n)
    Rp = sqrt(R1 + E * E)
    Rx = sqrt(cap2) + sqrt(s1 ** 2 + (Rt + s2) ** 2) if cap2 else sqrt(l * n * N * N / 4 + (sqrt(k * n) * (D + dh) / 2 + Rt) ** 2) + sqrt(s1 * s1 + s2 * s2)
    f = lambda c, R: sqrt(c * T * T + (B + T * R) ** 2)
    return Rx, f(81, Rx), f(81, Rp + sqrt(s1 * s1 + s2 * s2)), f(1, Rp)

def lg_x(k, l, N, D):
    """lg of the collision bound on X without its one-slot term, which key_law.py bounds at the full set."""
    vn = exp((n * log(pi) / 2 - lgamma(n / 2 + 1)) / n)
    def col(M, s):
        x, b = q ** (s / n), (M & -M).bit_length() - 1
        p = x / vn * sqrt(2 / 3 * log(20 * n / 9))
        u = s * log2(q) - b * pi * pi / x / x / log(2)
        return min(max(u, 0) + log2(1 + 2 ** -abs(u)) - s * log2(q), log2(10) + n * log2(1 + 2 * p / M) - s * log2(q), n * log2(1 / M + 16 / x))
    t = [n * (k * log2(q / D) - l * log2(N))]
    for s in range(2, int(n * log(16 * (N - 1), q)) + 1):
        t.append((lgamma(n + 1) - lgamma(s + 1) - lgamma(n - s + 1)) / log(2) + l * col(N, s) + k * (s * log2(q) + col(D, s)))
    return max(t) + log2(sum(2 ** (x - max(t)) for x in t))

def hint_bits(r):
    """Entropy of a hint in 16 contexts, r = sigma / gamma."""
    F, h = lambda x: (1 + erf(x / sqrt(2))) / 2, 0
    for b in range(16):
        p = [sum(F((j - u + .5) / r) - F((j - u - .5) / r) for u in ((16 * b + 2 * i + 1) / 256 - .5 for i in range(8))) / 8 for j in range(-int(8 * r + 6), int(8 * r + 7))]
        h -= sum(x * log2(x) for x in p if x > 0) / 16
    return h

def rule(k, l, eta, N, D, W, V0=.7886, s0=sqrt(2 / log(2))):
    """A set by the proportions of the full set: windows at 0.63 and 1 deviation, V_0 = 0.7886, B at 1.3 deviations, delta_h = delta / 8,
    cap = R_1 + (E + R_t)^2. Bytes: the packed key, the entropy of the signature and 18 bytes of coding slack.
    The proportions and the slack are fitted to the full set and its 7,992 bytes."""
    dh, g = D // 8, (q - 1) / W
    R1 = l * n * N * N / 12 + .63 * sqrt(l * n / 180) * N * N
    E = (sqrt(k * n * D * D / 3 + sqrt(k * n * 4 / 45) * D * D) + sqrt(k * n)) / 2
    Rt = dh * RT[k]
    sg = (sqrt(R1 + E * E) + eta * sqrt((k + l) * n)) / sqrt(V0 - s0 ** -2)
    B = sqrt((k + l) * n * sg ** 2 + k * n * g * g / 12 + 1.3 * sqrt(n * (2 * (k + l) * sg ** 4 + k * (sg * sg * g * g / 3 + g ** 4 / 180))))
    ent = lambda s: log2(s * sqrt(2 * pi * e))
    size = n / 8 * (k * (q // D).bit_length() + l * ent(sg) + ent(s0) + k * hint_bits(sg / g)) + 18
    return size, (dh, R1, E, Rt, B), R1 + (E + Rt) ** 2

def least(lo, hi, ok):
    while hi - lo > 1:
        m = (lo + hi) // 2
        lo, hi = (lo, m) if ok(m) else (m, hi)
    return hi
RT = {k: least(1, 32 * 16 * 3, lambda R: R * R > k * n * 342 and low_tail(k, 64, R) < -256) / 64 for k in range(3, 9)}

if __name__ == '__main__':
    k, l, eta, N, D, dh, R1, R2, Rt, B, cap2, pok = 6, 10, 2, 384, 512, 64, 31807993, 137280274, 872, sqrt(793865263698), 77356995, .0945
    E = (sqrt(R2) + sqrt(k * n)) / 2
    new, second = limit(SIS['ML-DSA-87'], k, l), limit(STRONG['ML-DSA-87'], k, l)
    Rx, be, b1, b = norms(k, l, eta, N, D, dh, R1, E, Rt, B, cap2)
    print('full set: lg e_t %.1f (least R_t below -256: %d) R_x %.1f beta %.1f (%.4f q) b\' %.1f b %.1f' % (low_tail(k, dh, Rt), RT[k] * 64, Rx, be, be / q, b1, b))
    print('norm/q: new point host %.5f %.5f third party %.5f, limit %.5f; released point host %.5f third party %.5f, limit %.5f'
          % (FORK * be / q, FORK * b1 / q, FORK * b / q, new / q, 2 * b1 / q, 2 * b / q, second / q))
    block = lambda norm: least(100, 2000, lambda c: limit(c + 1, k, l) <= norm)
    print('SIS block sizes: new point host %d %d third party %d, ML-DSA-87 %d; released point host %d third party %d, ML-DSA-87 %d'
          % (block(FORK * be), block(FORK * b1), block(FORK * b), SIS['ML-DSA-87'], block(2 * b1), block(2 * b), STRONG['ML-DSA-87']))
    T1 = least(67800, 99999, lambda t: FORK * norms(k, l, eta, N, D, dh, R1, E, Rt, B, cap2, T0 * t / 67800)[1] >= new) - 1
    print('largest T_1 under the first limit', T1)
    print('first row with ranges only, over the capped one: %.3f; ranges of 9 and 10 bits: %.3f'
          % (norms(k, l, eta, N, D, dh, R1, E, Rt, B, None)[1] / be, norms(k, l, eta, 512, 1024, 0, R1, E, Rt, B, None)[1] / be))
    print('SIS block size of the first row with ranges only', block(FORK * norms(k, l, eta, N, D, dh, R1, E, Rt, B, None)[1]),
          'with the common range', block(FORK * norms(k, l, eta, D + dh, D, dh, R1, E, Rt, B, None)[1]))
    # an honest witness misses the cap: Hoeffding on <e, t_lo> if r vanishes on no slot, else the tail of t_lo
    gap = cap2 - R1 - E * E - k * n * dh * dh / 4 - sqrt(k * n) * E
    ind = -gap ** 2 / (2 * ((dh - 1) * E) ** 2) / log(2) + k * n * log2(1 + dh / q)
    slot = log2(n) + l * log2((1 + q * exp(-7 * pi * pi / 2 / q ** (2 / n))) / q) + low_tail(k, dh, floor(sqrt(cap2 - R1) - E))
    fit = (q // D * D / q) ** (k * n)   # t_1 is in range
    print('lg miss of the cap: %.1f and %.1f, t_1 in range %.3f, over the pass rate %.1f' % (ind, slot, fit, log2(2 ** (ind + 400) + 2 ** (slot + 400)) - 400 - log2(fit * pok)))
    print('room for tries over their mean at 0.9 of the rate: %.3f; link witness bits %d' % (15 * .9 * .094, n * (k * 17 + l * 9 + k * 10)))
    # quantum term: sup norm x, loss, test of a short kernel vector
    x = (2 ** 17 + 16 * T0 * ((D + dh) / 2 + dh / 2 + eta)) / q
    ps = lambda u: sin(5 * pi * u) / 5 / sin(pi * u)
    v = 2 * Rx + 16
    s = int(n * log(v, q))
    print('x %.4f lg loss at x = 0.061: %.2f; kernel vector: slots %d, lg miss %.1f, lg pass %.1f'
          % (x, -2 * (be / q / .061) ** 2 * log2(ps(.061)), s, 9 - (q / 8) ** 2 / (8 * v * v) / log(2), (n - s) * log2((2 * (q // 8) + 1) / q)))
    print('LWE block sizes: key search %d; rank k with l + 1 samples %d' % (lwe_block(l * n, k * n, q, sqrt(2)), lwe_block(k * n, (l + 1) * n, q, sqrt(2))))
    print('rule at the full set: bytes %.0f' % rule(k, l, eta, N, D, 256)[0])
    # grid: delta and W powers of two, N a multiple of 32; e_U <= 2^-128 at 2^30 keys off 2^-128 of the matrices
    need = 2 * (-128 + log2(pok)) - 158
    for name in ETA:
        eta, k0, l0 = ETA[name]
        for capped in True, False:
            found = []
            for k in range(3, k0 + 1):
                for l in range(l0, 17):
                    new, second = limit(SIS[name], k, l), limit(STRONG[name], k, l)
                    for D in (2 ** i for i in range(4, 14)):
                        N = next((N for N in range(32, 4097, 32) if n * (k * log2(q / D) - l * log2(N)) <= need and lg_x(k, l, N, D) <= need), None) if 15 - 2 * l * log2(q) <= need else None
                        for W in (2 ** i for i in range(2, 14)) if N else ():
                            size, p, c = rule(k, l, eta, N, D, W)
                            _, be, b1, _ = norms(k, l, eta, N, D, *p, c if capped else None)
                            if FORK * be < new and 2 * b1 < second:
                                found.append((round(size), k, l, N, D, W, round(FORK * be / new, 3), round(2 * b1 / second, 3), round(lg_x(k, l, N, D), 1)))
            best = {}
            for f in sorted(found):
                best.setdefault(f[1], f)
            print('%s (block sizes %d, %d)' % (name, SIS[name], STRONG[name]), 'cap' if capped else 'ranges only', '(bytes, k, l, N, delta, W, norms over limits, lg X), best for each k:', sorted(best.values()))
