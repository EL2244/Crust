"""Rows of Flurry and the numbers that proofs/flurry.md and specs/flurry.md print.

Run: python3 flurry_numbers.py
"""
from math import ceil, comb, e, exp, lgamma, log, log1p, log2, pi, sqrt

Q, N, BASE = 8380417, 256, 12.8
S1, S2, PEAK = (1, 7), (1, 3), 640
ROWS = {  # most makers: (bits, weights of y1, weights of y2, budget)
    3: (11, (1, 7, 49, 346, 2446), (1, 7, 49, 346, 449), 1441100),
    5: (11, (1, 7, 49, 346, 2446), (1, 7, 49, 346, 262), 849300),
    10: (11, (1, 7, 49, 346, 2446), (1, 7, 49, 297), 403500),
    16: (12, (1, 7, 49, 346, 2119), (1, 7, 49, 239), 265100),
    25: (12, (1, 7, 49, 346, 1682), (1, 7, 49, 186), 164900),
    40: (12, (1, 7, 49, 346, 1312), (1, 7, 49, 141), 99400),
    64: (13, (1, 7, 49, 346, 1014), (1, 7, 49, 110), 64700),
    100: (13, (1, 7, 49, 346, 783), (1, 7, 49, 80), 39300),
    128: (13, (1, 7, 49, 346, 672), (1, 7, 49, 65), 29700),
}


def row(d):
    return ROWS[min(m for m in ROWS if m >= d)]


def width(w):
    return BASE * sqrt(sum(x * x for x in w))


def posterior(s, y, budget):
    return (1 / s**2 + budget / (y**2 - 4)) ** -0.5


def ripple(sigma, step):
    return 2 * sum(exp(-2 * pi**2 * sigma**2 * p**2 / step**2) for p in range(1, 20))


def k9(a1, a2):
    """Bound on the ratio of deconvolution for one key."""
    return exp(sum(n * (log1p(ripple(a, 9)) - log1p(-ripple(a, 1))) for n, a in ((1280, a1), (1536, a2))))


def tail(c):
    """ln of Banaszczyk's factor (c sqrt(2 pi e) exp(-pi c^2))^256."""
    return N * (log(c * sqrt(2 * pi * e)) - pi * c * c)


def gauss_sum(least, r):
    """ln bounds on rho_r(L) and rho_r(L - 0) for a lattice of rank 256 and minimum least, rho_r(x) = exp(-pi x^2/r^2)."""
    here = least / (r * sqrt(N))
    whole = float("inf")
    for k in range(3000):
        c = max(here, 0.4) + k / 1000
        if tail(c) < -1e-9:  # rho_r <= (r/r0)^256 rho_r0 for r >= r0
            whole = min(whole, N * log(r * c * sqrt(N) / least) - log1p(-exp(tail(c))))
    rest = tail(here) - log1p(-exp(tail(here))) if here > 0.399 and tail(here) < 0 else float("inf")
    return whole, rest


def ideal_sum(s, sigma):
    """The same for the lift to Z^256 of an ideal with s free slots, at the dual width q/(sigma sqrt(2 pi))."""
    r = Q / (sigma * sqrt(2 * pi))
    whole, rest = gauss_sum(Q ** ((N - s) / N), r)
    dual, _ = gauss_sum(Q ** (s / N) / Q, 1 / r)
    return min(whole, N * log(r) - (N - s) * log(Q) + dual), rest


def theta(s1, s2):
    """log2 of a bound on the mean over A of the dual sum Theta of Lemma 6."""
    terms = []
    for s in range(1, N + 1):
        g, _ = ideal_sum(s, s1)
        f, rest = ideal_sum(s, s2)
        six = min(6 * f, log(6) + rest + 5 * f)
        terms.append(lgamma(N + 1) - lgamma(s + 1) - lgamma(N - s + 1) - 5 * s * log(Q) + 5 * g + six)
    top = max(terms)
    return (top + log(sum(exp(t - top) for t in terms))) / log(2)


rows = {d: row(d) for d in range(2, 129)}
post = {d: (posterior(width(S1), width(r[1]), r[3]), posterior(width(S2), width(r[2]), r[3])) for d, r in ROWS.items()}
thetas = {d: theta(width(r[1]), width(r[2])) for d, r in ROWS.items()}
print(f"piece widths {width(S1):.2f}, {width(S2):.2f}")
print("most makers: nonce widths; posterior widths; K9; log2 of the mean of Theta")
for d, r in ROWS.items():
    print(f"  {d}: {width(r[1]):.0f}, {width(r[2]):.0f}; {post[d][0]:.2f}, {post[d][1]:.3f}; {k9(*post[d]):.3f}; {int(thetas[d])}")
low = (min(p[0] for p in post.values()), min(p[1] for p in post.values()))
print(f"least posterior widths {low[0]:.3f}, {low[1]:.3f}; K9 at most {k9(*low):.3f} ({log2(k9(*low)):.2f} bits)")
for a in (4.34, 5, 6, 7.5):
    scale = (1 / a**2 - 1 / width(S2) ** 2) / (1 / 36 - 1 / width(S2) ** 2)
    print(f"  posterior {a}: budget times {scale:.2f}, log2 K9 {log2(k9(26, a)):.3f}")
smooth = log2(sum(2.0 ** ((t + 1) / 2 - 1) for t in thetas.values()))
print(f"deferral: log2 eps_sm = {smooth:.1f}")
print(f"  control, widths 3000 and 600: log2 of the mean of Theta {int(theta(3000, 600))} (no bound)")
split = [max(1 / a**2 + 1 / (p[i] ** 2 - a**2) for p in post.values()) for i, a in enumerate((25.2, 5.6))]
print(f"Theorem B: splitting off widths 25.2 and 5.6 gives {split[0]:.4f} and {split[1]:.4f}, at most 0.25")


def other_budget(name, scale):
    """The least posterior widths over the rows, the largest K9, and the widest parts, in tenths, that game 11 of Theorem B can split off in all rows."""
    at = [(posterior(width(S1), width(r[1]), scale * r[3]), posterior(width(S2), width(r[2]), scale * r[3])) for r in ROWS.values()]
    least = [min(p[i] for p in at) for i in (0, 1)]
    test = lambda a, p: 1 / a**2 + 1 / (p**2 - a**2) if a < p else float("inf")
    part = [max(t for t in range(1, ceil(10 * p)) if test(t / 10, p) <= 0.25) / 10 for p in least]
    top = max(k9(*p) for p in at)
    print(f"  {name}, budgets times {scale:.4f}: least posterior widths {least[0]:.3f}, {least[1]:.4f}; largest K9 {top:.6g} ({log2(top):.4f} bits); widest parts {part[0]}, {part[1]},"
          f" which give {test(part[0], least[0]):.4f}, {test(part[1], least[1]):.4f}; 0.1 more gives {test(part[0] + 0.1, least[0]):.3f}, {test(part[1] + 0.1, least[1]):.3f}")


other_budget("control, the rows (25.2, 5.6 as above)", 1)
for a in (4.34, 5, 7.5):  # at the factor for this width, or at its rounding to two places if that is larger
    scale = (1 / a**2 - 1 / width(S2) ** 2) / (1 / 36 - 1 / width(S2) ** 2)
    other_budget(f"posterior {a}", max(scale, round(scale, 2)))
pairs = sum(ROWS)
print(f"min-entropy of w1: log2(16 * 2^-2295.3 * {pairs} pairs of row and k) = {4 - 2295.3 + log2(pairs):.1f}")
qh, qs, qe, qt, u = 128, 64, 30, 64, 40
secrets = keys = 2.0 ** (qh - 256)  # the two stops of game 3: a call on a secret of ML-KEM, and a call on a pair key or an own key
eps0 = log2(2.0 ** (qe - 174.8) + secrets + keys + 2.0 ** (qt - 255) + 2.0 ** (3 + 2 * qh - 512) + 2.0 ** (qh + qs - 383))
print(f"at Qh = 2^{qh}, Qs = 2^{qs}, Qe = 2^{qe}, Qt = 2^{qt}, U = 2^{u}: log2 eps0 = {eps0:.1f}, log2 U eps1 <= {u + qs + smooth + 1:.1f}")
print(f"  of which the stop on secrets 2^{log2(secrets):.0f} and the stop on keys 2^{log2(keys):.0f}")
print(f"  K/K9 - 1 = 2^{log2(exp(2.0 ** (qs - 77) + 8 * 2.0 ** (qs - 100.4)) - 1):.1f}")
x = PEAK / 49
print(f"peak test: Chernoff bound on a refusal {128 * x * exp(1 - x):.4f}, exponential tail {128 * exp(-x):.5f}")
fails = 0.0098  # above the Chernoff bound, with the rounding of Charge
cap = lambda d, t: ceil(1.25 * rows[d][3] * (d - t + 1) / 49)
caps = [cap(d, t) for d in rows for t in range(1, d + 1)]
spread = lambda p: 0.2 * log(0.2 / p) + 0.8 * log(0.8 / (1 - p))
print(f"counting responses: log2(L + 1) = {log2(cap(25, 17) + 1):.2f} at 17 of 25, at most {log2(max(caps) + 1):.2f};"
      f" a fifth of L requests fail the peak test with log2 chance at most {-min(caps) * spread(fails) / log(2):.0f}"
      f" (control, a test that fails one in five: {-min(caps) * spread(0.2) / log(2):.0f})")
print("T of N: log2 C(N, T-1), log2 sum_{j<T} C(N, j), log2 C(N-1, T-1)")
for t, n in ((2, 3), (3, 5), (7, 10), (17, 25), (43, 64), (67, 100)):
    print(f"  {t} of {n}: {log2(comb(n, t - 1)):.1f}, {log2(sum(comb(n, j) for j in range(t))):.1f}, {log2(comb(n - 1, t - 1)):.1f}")
print("T of N, all N make the key: bytes up / down for a session of all N and of T; for a new key; first check with T and with N vouches; sessions at the mean charge of one root, (B nu - P)/49 and (B/nu - P)/49 (the mean life is shorter, see lives.py)")
for t, n in ((2, 3), (3, 5), (7, 10), (17, 25), (67, 100)):
    b, budget, nu = rows[n][0], rows[n][3], n - t + 1
    up = 64 + 192 * b + 48 + 3680
    down = lambda s: 1 + 65 * s + 32 + 192 * b + 48 * s
    key_up = 64 + 4416 + 3680 * nu + 48 + 32 * (n - 1) + 3309 + 32
    key_down = 1 + 65 * n + 32 + 4416 + 64 + 17 + 48 * n + 32 * (n - 1) + 3680
    head = 1 + n + 64 + 1952 + 17
    print(f"  {t} of {n}: {up} / {down(n)}, {down(t)}; {key_up} / {key_down}; {head + 3310 * t + 3309}, {head + 3309 * n + 3309}; {int((budget * nu - PEAK) / 49)}, {int((budget / nu - PEAK) / 49)}")


def counted(budget, bits):
    """The largest count L whose tail bound stays within the budget, but for 2^-bits."""
    lo, hi = 0, budget
    while lo < hi:
        mid = (lo + hi + 1) // 2
        best = min((log(128) + bits * log(2) - mid * log1p(-k / 2000)) / (k / 2000 / 49) for k in range(1, 2000))
        lo, hi = (mid, hi) if best <= budget else (lo, mid - 1)
    return lo


print("counted form on the same budget, tail 2^-232 a key: L, sessions with all N and with T")
for t, n in ((3, 5), (17, 25), (67, 100)):
    count, nu = counted(rows[n][3], 232), n - t + 1
    print(f"  {t} of {n}: {count}, {count * nu}, {count // nu}")
print(f"  control, the budget 329,547 gives the count {counted(329547, 232)} of a variant of the rows (5,289)")
