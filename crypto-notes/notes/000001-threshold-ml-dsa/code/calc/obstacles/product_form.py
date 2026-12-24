#!/usr/bin/env python3
"""Constants and checks for the product-form rejection test (proofs/product-form-test.md).

Run: python3 product_form.py   (about a minute)

Part 1 gives the constants of Table 1: the total of Lemma 2 at two cuts, the cuts on the numbers of points, pass rates
and the cost of Lemma 3. Part 2 checks the sum of the selected rates against the log-ratio on real sizes, in integers.
Part 3 plays the attack on short lists on a small ring, and counts the tokens whose counts are all zero.
"""
import math

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.stats import chi2, norm, poisson

Q, N = 8380417, 256
LN2 = math.log(2)
SX2 = 472433829120
# name, k, l, eta, tau, variances of the nonce, cap g0, cap gbar, rho
ROWS = (
    ("Moulin's key, ML-DSA-65", 6, 5, 4, 49, (SX2 / 100, SX2 / 1600), 100 * 181888 / SX2, 100 * 19000 / SX2, 3.4),
    ("ternary key, ML-DSA-87", 8, 7, 1, 60, (1e10, 1.44e8), 9.94e-6, 0.95e-6, 3.0),
)
SLACK = 0.242  # s in units of the deviation of one coefficient of phi
TWIST = np.exp(1j * np.pi * np.arange(N) / N)


def log_mgf(mu, a, b):
    """ln E exp(mu max(a, |X| + b)) for a standard normal X and a >= b."""
    low = mu * a + math.log(max(1 - 2 * norm.sf(a - b), 1e-300))
    high = LN2 + mu * b + mu * mu / 2 + norm.logsf(a - b - mu)
    return float(np.logaddexp(low, high))


def total(tau, bits, rho, slack):
    """The least total of Lemma 2 over the base of the offsets and the tilt, in units of that deviation."""
    best = None
    for a in np.arange(0.8, 4.0, 0.05):
        f = lambda x: ((N / rho) * log_mgf(rho * x, a, slack) - (N - tau) * x * a + bits * LN2) / x
        r = minimize_scalar(f, bounds=(0.02, 6 / rho), method="bounded")
        if best is None or r.fun < best[0]:
            best = (r.fun, a, r.x)
    return best


def cut(rate, bits):
    """The least n >= rate at which a Poisson count of this mean passes n with chance at most 2^-bits."""
    n = math.ceil(rate)
    while poisson.logsf(n, rate) / LN2 > -bits:
        n += 1
    return n


def spectrum(x):
    return np.fft.fft(x * TWIST, axis=-1)


def back(x):
    return np.real(np.fft.ifft(x, axis=-1) / TWIST)


def challenges(rng, tau, n):
    c = np.zeros((n, N))
    places = np.argsort(rng.random((n, N)), axis=1)[:, :tau]
    np.put_along_axis(c, places, rng.choice([-1.0, 1.0], size=(n, tau)), axis=1)
    return c


def log2_binom(n, k):
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / LN2


def part1():
    rng = np.random.default_rng(1)
    for name, k, l, eta, tau, (v1, v2), g0, gbar, rho in ROWS:
        keys = rng.integers(-eta, eta + 1, size=(4000, l + k, N))
        power = np.abs(spectrum(keys)) ** 2
        roots = power[:, :l].sum(1) / v1 + power[:, l:].sum(1) / v2
        gamma = back(roots)
        passed = (gamma[:, 0] <= g0) & (np.abs(gamma[:, 1:128]).max(1) <= gbar) & (roots.max(1) - gamma[:, 0] <= (rho - 1) * g0)
        a = np.rint(back(np.abs(spectrum(challenges(rng, tau, 20000))) ** 2))[:, 1:128]
        fits = np.abs(a).max(1) <= 15
        lag = gbar * np.abs(a[fits]).sum(1)
        b0, dev = math.sqrt(tau * g0), math.sqrt(g0 * 129 / 128)
        draws = rng.normal(size=(20000, N))
        top = np.sort(np.abs(draws), axis=1)[:, -tau:].sum(1) / math.sqrt(tau)
        share = float(np.median(top / np.linalg.norm(draws, axis=1)))
        rest = (tau * g0 / 2 + 127 * 15 * gbar) / b0
        forced = {bits: share * math.sqrt(chi2.isf(2.1 * 2.0**-bits, N)) - rest for bits in (130, 70)}
        print(f"{name}: b0 {b0:.4f}, keys pass {passed.mean():.3f}, challenges pass {fits.mean():.3f}, mean cost of lags {lag.mean():.4f}")
        print(f"  smoothing widths: {math.sqrt(v1 / 129):.0f}, {math.sqrt(v2 / 129):.0f}")
        print(f"  sum of the {tau} largest of 256 independent |phi_j|: mean {top.mean():.1f} b0, median {np.median(top):.1f} b0")
        print("  least total of a test for all challenges, independent phi_j:", ", ".join(f"{math.floor(10 * x) / 10:.1f} b0 at 2^-{bits} ({x / math.sqrt(2 * bits * LN2):.2f} times the global test)" for bits, x in forced.items()))
        bound_u = math.sqrt(2 * 269 * LN2) * dev  # 512 exp(-U^2 / 2 dev^2) = 2^-260
        for bits in (131, 70):
            for slack in (SLACK, 0.0):
                phi, base, tilt = total(tau, bits, rho, slack)
                big = phi * dev
                kappa = math.sqrt(2 * min(bits, 130) * LN2)
                rate = float(np.exp(-big - lag).mean())
                line = (f"  cut 2^-{bits}, slack {slack}: base {base:.2f}, total {big / b0:.1f} b0, tilt {tilt / dev:.0f}, one global test {kappa:.2f} b0, "
                        f"ratio {big / b0 / kappa:.2f}, pass rate {rate:.3f} (global {math.exp(-kappa * b0):.3f})")
                print(line)
                if slack:
                    means = (N * (2 * bound_u + slack * dev), big - tau * base * dev + tau * g0 / 2, 254 * 15 * 2 * gbar)
                    cuts = [cut(x, 44) for x in means]
                    idle = big + (N - tau) * base * dev + tau * g0 / 2 + N * dev * math.sqrt(2 / math.pi) + means[2]
                    print(f"    points: means {means[0]:.1f}, {means[1]:.2f}, {means[2]:.3f}; cuts {cuts}; all counts zero on at least 1 token in {math.ceil(math.exp(idle))}")
                    eps, delta, g, order = 2**-41 + 2**-108, 1.001 * (2.0**-bits + 2.0**-260), math.exp(-big), 2**10
                    lack = g * eps + delta
                    cost = delta + order / 2 * math.exp(order * max(eps, lack / (1 - g))) * (g * eps**2 + lack**2 / (1 - g))
                    print(f"    Lemma 3 at order 2^10 over 2^66 attempts: exponent {2**66 * cost:.3f}")
    print("rounds for a signature on Moulin's key: two an attempt at 0.312 take", round(2 / 0.312, 1))
    print("sets of 2f+1 free of j cheaters, log2:", {f"{j} of {n}": round(log2_binom(n - j, t) - log2_binom(n, t), 1) for n, t, j in ((100, 67, 1), (100, 67, 10), (100, 67, 33), (25, 17, 8))})


def times(a, b):
    """The negacyclic product of two integer polynomials."""
    full = np.convolve(a.astype(object), b.astype(object))
    out = full[:N].copy()
    out[: N - 1] -= full[N:]
    return out


def star(a):
    return np.concatenate((a[:1], -a[:0:-1]))


def part2():
    """All values are in units of 1 / (2 * 9 * 10^10), at the widths 100,000 and 12,000."""
    rng = np.random.default_rng(2)
    weights = [18] * 7 + [1250] * 8
    equal = control = short = 0
    for run in range(26):
        s = rng.integers(-1, 2, size=(15, N))
        y = [np.rint(rng.normal(0, 1e5 if i < 7 else 12000, N)).astype(np.int64) for i in range(15)]
        while True:  # twenty challenges that pass, then six with one lag at 16
            batch = challenges(rng, 60, 2000)
            size = np.abs(np.rint(back(np.abs(spectrum(batch)) ** 2))[:, 1:128])
            fit = size.max(1) <= 15 if run < 20 else (size.max(1) == 16) & ((size == 16).sum(1) == 1)
            if fit.any():
                break
        c = batch[fit.argmax()].astype(np.int64)
        shift = [times(c, s[i]) for i in range(15)]
        theta = -sum(w * (2 * int(np.dot(y[i].astype(object), shift[i])) + int(np.dot(shift[i], shift[i]))) for i, w in enumerate(weights)) // 2
        phi = sum(w * times(y[i], star(s[i])) for i, w in enumerate(weights))
        gamma = sum(w * times(s[i], star(s[i])) for i, w in enumerate(weights))
        a = times(c, star(c))
        base, big, gbar = 1_400_000_000, 140_000_000_000, 200_000
        alpha = [max(base, abs(x) + int(rng.integers(0, 10**8))) for x in phi]
        top_up = big - (sum(alpha) - (N - 60) * base) + 30 * gamma[0]
        places = sum(alpha[j] + c[j] * phi[j] if c[j] else alpha[j] - base for j in range(N))
        lags = sum(2**i * (gbar + (1 if a[d] > 0 else -1) * gamma[d]) for d in range(1, 128) for i in range(4) if abs(a[d]) >> i & 1)
        want = big + gbar * sum(abs(a[d]) for d in range(1, 128)) - theta
        if run >= 20:
            d = next(d for d in range(1, 128) if abs(a[d]) == 16)
            short += want - (top_up + places + lags) == 16 * gbar + a[d] * gamma[d]
            continue
        equal += top_up + places + lags == want
        control += top_up + places - sum(alpha[j] - base for j in range(N) if not c[j]) + lags == want
    print(f"selected rates equal the total less the log-ratio: {equal} of 20; control with no counts at the zeros of c: {control} of 20")
    print(f"a lag of size 16: the selected rates fall short by 16 gbar + a_d Gamma_d on {short} of 6 challenges")


def solve(rows, rhs):
    """Solves a square system modulo Q, or returns None."""
    n = len(rows)
    m = [[x % Q for x in r] + [b % Q] for r, b in zip(rows, rhs)]
    for col in range(n):
        p = next((i for i in range(col, n) if m[i][col]), None)
        if p is None:
            return None
        m[col], m[p] = m[p], m[col]
        inv = pow(m[col][col], -1, Q)
        m[col] = [x * inv % Q for x in m[col]]
        for i in range(n):
            if i != col and m[i][col]:
                f = m[i][col]
                m[i] = [(x - f * z) % Q for x, z in zip(m[i], m[col])]
    return [r[n] for r in m]


def part3(tokens=60):
    """Degree 16, one polynomial, f = 3 of 10 parties, m = 3 columns. Returns the tokens on which the key shows, and those with no count."""
    n, f, m, tau = 16, 3, 3, 4
    rng = np.random.default_rng(3)
    root = pow(1753, 256 // n, Q)
    points = [pow(root, 2 * j + 1, Q) for j in range(n)]
    ntt = lambda a: [sum(int(x) * pow(p, i, Q) for i, x in enumerate(a)) % Q for p in points]
    corrupt, honest = list(range(1, f + 1)), list(range(f + 1, 3 * f + 2))

    def share(values):
        rest = rng.integers(0, Q, size=(f, len(values)))
        return {x: [(int(v) + sum(int(rest[d][j]) * pow(x, d + 1, Q) for d in range(f))) % Q for j, v in enumerate(values)] for x in range(1, 3 * f + 2)}

    def weight(at, x):
        w = 1
        for other in [0] + corrupt:
            if other != x:
                w = w * (at - other) * pow(x - other, -1, Q) % Q
        return w

    known = lambda sh, h: [sum(weight(h, x) * sh[x][j] for x in corrupt) % Q for j in range(len(sh[1]))]
    key = ntt(rng.integers(-1, 2, n))
    key_shares = share(key)
    shown = idle = 0
    for _ in range(tokens):
        nonce = share(ntt(np.rint(rng.normal(0, 1e5, n))))
        columns = [share(ntt(np.rint(rng.normal(0, 26, n)))) for _ in range(m)]
        mask = share(rng.integers(0, Q, n))
        drawn = rng.poisson(0.03, 3 * n)
        counts = share(drawn)
        idle += not drawn.any()
        rows, rhs = [[] for _ in range(n)], [[] for _ in range(n)]
        for h in honest[: m + 3]:
            c = np.zeros(n, dtype=int)
            c[rng.choice(n, tau, replace=False)] = rng.choice([-1, 1], tau)
            digits, chosen, ch = [ntt(rng.integers(-6, 7, n)) for _ in range(m)], [3 * j + c[j] + 1 for j in range(n)], ntt(c)
            count = sum(counts[h][e] for e in chosen) % Q
            sent = [(nonce[h][j] + sum(digits[a][j] * columns[a][h][j] for a in range(m)) + ch[j] * key_shares[h][j] + count * mask[h][j]) % Q for j in range(n)]
            # the adversary reads only sent, public values and the shares of corrupt parties
            ell, kappa = weight(h, 0), sum(known(counts, h)[e] for e in chosen) % Q
            kn, kc, ks, km = known(nonce, h), [known(col, h) for col in columns], known(key_shares, h), known(mask, h)
            for j in range(n):
                rows[j].append([1] + [digits[a][j] for a in range(m)] + [ch[j], kappa])
                rest = kn[j] + sum(digits[a][j] * kc[a][j] for a in range(m)) + ch[j] * ks[j] + kappa * km[j]
                rhs[j].append((sent[j] - rest) * pow(ell, -1, Q))
        found = [solve(rows[j], rhs[j]) for j in range(n)]
        shown += all(x is not None and x[m + 1] == key[j] for j, x in enumerate(found))
    return shown, idle


part1()
part2()
print("short lists: the key shows on %d of 60 tokens, of which %d have all counts zero" % part3())
