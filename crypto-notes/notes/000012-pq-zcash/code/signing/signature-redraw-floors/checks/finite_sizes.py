# Section 1 of notes/signing/signature-redraw-floors.md: the finite theorems at level 128 for 2^64 signatures,
# with perfect completeness and q_G <= q, beside the trees. The free parameters are searched on a grid, and each
# figure is the least value that no forger on the grid contradicts.
from functools import lru_cache
from math import ceil, exp, floor, log, log2, sqrt

LAM, LOG_Q, LN2 = 128, 64, log(2)


def log_sum(*terms):
    """ln of a sum, from the ln of its terms."""
    top = max(terms)
    return top + log(sum(exp(x - top) for x in terms))


def contradicts(h, alpha0, ln_verify, ln_q, ln_plant, share, ln_repair=None):
    """Whether the forger of Lemma 5, with the first choice of (p, eps), wins more often than the level allows."""
    p = alpha0 / (h + 1)
    terms = [ln_verify, log(ceil(2 * exp(h + 1))) + ln_q, log(4 / p) + ln_plant]
    if ln_repair is not None:
        terms.append(ln_repair)
    return log_sum(*terms) - LAM * LN2 < log(share * p)


def largest_h(*args):
    """The largest h at which that forger contradicts the level, or None."""
    if not contradicts(0, *args):
        return None
    lo, hi = 0, 200
    for _ in range(24):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if contradicts(mid, *args) else (lo, mid)
    return lo


def least(broken, lo, hi):
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (mid + 1, hi) if broken(mid) else (lo, mid)
    return lo


def corollary7(q, v):
    """log t at eta = 1 and delta = 1/3, below its value at every eta and every delta that leaves a success."""
    psi = 20
    for _ in range(200):
        psi = log(8.5 * q * psi / sqrt(v))
    return log2(24 * (v * v + q) * (1 + log(3))) + psi * sqrt(v / 2) / LN2


def corollary9(q, v):
    J = floor(min(LOG_Q, log2(0.3) + LAM - log2(LAM * v)))
    return v * log2(8.4 * q * J / v) ** 2 < 2 * J * (LAM - log2(40 * LAM * q))


def theorem12(q):
    """With v = q_G = q."""
    for log_N in range(2, LOG_Q + 1):
        ln_N = log_N * LN2
        ln_d = log_sum(log(q), log(q) + ln_N)
        for n0 in (1, 2, 4, 8, 16, 32, 64, 256, 1024, 4096):
            if ln_N <= log(n0):
                continue
            c = (q + q / n0) / (ln_N - log(n0))
            for gamma in range(1, LAM):
                g1 = gamma * LN2 - log(q)
                if g1 <= 0:
                    continue
                h = (1 + c + (3 * c * ln_d + 3) / g1) * LN2
                if h < 200 and contradicts(h, 1, ln_N + log(q), log(q), ln_N + log(q) + gamma * LN2, 0.38):
                    return True
    return False


def theorem16(q, v, scale):
    """The length that one scale forces, when the whole drop falls on it."""
    best = 0
    for i in range(1, 128):
        delta = i / 128
        r = ceil(2 * q * v / delta)
        ln_n = log(2 * q) + scale * log(r)
        for j in range(4, 4 * LAM):
            g2 = j / 4 * LN2 - log(v * r)
            h = g2 > 0 and largest_h(1 - delta, ln_n + log(v), log(q), ln_n + log(r / 2) + j / 4 * LN2, 0.38)
            if not h:
                continue
            for k in range(60):
                odds = 2 ** (-k / 4)
                drop = g2 * ((1 - delta) * h - 2 * LN2 - odds * v) / log(1 + 1 / odds) - 2
                best = max(best, drop / LN2 - 2)
    return best


def theorem20(q, v, bits):
    budget = (bits + 3) * LN2
    for i in (1, 2, 3, 4, 5, 6, 8, 10, 12, 16):
        delta = i / 64
        for g0 in range(40, 100, 3):
            r = ceil(2 * q * max(1, budget / ((g0 - 1) * LN2)) / delta)
            ln_repair = log(v * (8 * v * 2.0**g0 + 2))
            total, j = 0, 0
            while log2(2 * q) + j * log2(r) <= LOG_Q:
                ln_n, best = log(2 * q) + j * log(r), 0
                for gamma in range(1, g0 + 1):
                    g2 = gamma * LN2 - log(v * r)
                    if g2 <= 0:
                        continue
                    h = largest_h(1 - delta, ln_n + log(v), log(q), ln_n + log(r / 2) + gamma * LN2, 0.3, ln_repair)
                    if not h:
                        break
                    best = max(best, g2 * ((1 - delta) * h / LN2 - 2) - 2)
                total, j = total + best, j + 1
            if total > budget:
                return True
    return False


def theorem19(q, v, qG):
    best = 0
    for i in range(1, 40):
        delta = i / 200
        for j in range(4 * int(log2(qG) + 1), 4 * LAM):
            gamma = j / 4
            for k in range(4, 4 * LAM):
                s = k / 4
                tries = ceil(2 ** (s + 1) * log(1 / delta) / delta)
                t = v + qG * 2**gamma / delta + tries * q + v * (v * 2**gamma / delta + 2)
                if t / 2**LAM < 1 - 5 * delta:
                    best = max(best, s * (gamma - log2(qG)) - 5 - log2(1 / delta))
    return best


@lru_cache(None)
def vectors(k, total, w):
    """The number of vectors in [0, w]^k with this sum."""
    if k == 0:
        return int(total == 0)
    return sum(vectors(k - 1, total - i, w) for i in range(min(w, total) + 1))


q, v = 2**21, 2**12
print(
    f'Corollary 7, q = 2^21: t above 2^64 from v = {least(lambda x: corollary7(q, x) <= 64, 1, 2000)}, '
    f'above 2^128 from v = {least(lambda x: corollary7(q, x) <= 128, 1, 2000)}'
)
print('Corollary 9, q = 2^21: least v', least(lambda x: corollary9(q, x), 1, 2000))
print('Theorem 12: least q', least(theorem12, 2, 5000))
print(
    f'Theorem 16, q = 2^21, v = 2^12: r above 2^{log2(2 * q * v):.0f}; bits from the first scale '
    f'{theorem16(q, v, 0):.0f}, from the second {theorem16(q, v, 1):.0f}'
)
print('Theorem 20, q = 2^21, v = 2^12: least bits', least(lambda x: theorem20(q, v, x), 1, 8192))
print(f'Theorem 19, q = 2^11, v = 2^7, q_G = 2^10: bits {theorem19(2**11, 2**7, 2**10):.0f}')

# The tree of chain_128 in lean/signing/signature-redraw-floors: 9 levels of arity 2^8, 38 chains of 15 steps with
# depths of sum 285, a bottom key of 31 groups of 2^10 secrets, and values of 142 bits.
assert vectors(38, 285, 15) >= 2**142
v = 9 * (285 + 1 + 8) + 31 * 11 + 2
q = 9 * (256 * (38 * 16 + 1) + 255) + 31 * (2 * 1024 + 1023) + 1 + 3 + v
print(f'chain tree: v {v}, q {q} = 2^{log2(q):.1f}, bits {72 + 142 * (1 + 31 * 11 + 9 * (38 + 8))}')
# The slot of slot_128: 71 chains of 13 steps with depths of sum 71, and values of 137 bits.
assert vectors(71, 71, 13) >= 2**137
print(f'slot with fixed queries: v 73, q_G {71 * 14 + 1}, bits of key and signature {(2 * 71 + 3) * 137}')

# Shape in Lean: an index gets at most r messages (load), and r digests rarely cover a new one (cover).
# Rows: bits of a value, levels, log arity, groups, log secrets per group.
for name, b, L, h, k, c in (
    ('chain tree', 142, 9, 8, 31, 10),
    ('SHRINCS, stateless', 128, 5, 9, 10, 13),
    ('SLH-DSA-128s', 128, 7, 9, 14, 12),
    ('SLH-DSA-128f', 128, 22, 3, 33, 6),
    ('SLH-DSA-192s', 192, 7, 9, 17, 14),
    ('SLH-DSA-192f', 192, 22, 3, 33, 8),
    ('SLH-DSA-256s', 256, 8, 8, 22, 14),
    ('SLH-DSA-256f', 256, 17, 4, 35, 9),
):
    r = L + -(-b // h)
    met = 2**b * r**k <= 2 ** (c * k)
    assert met == (name == 'chain tree')
    print(f'{name}: Shape needs groups of 2^{ceil(b / k + log2(r))} secrets (has 2^{c}); signatures up to 2^{h * (L - 1)}')
