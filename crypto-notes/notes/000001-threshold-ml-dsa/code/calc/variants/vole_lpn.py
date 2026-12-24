#!/usr/bin/env python3
# The paragraph on LPN in proofs/glaze-vole.md: published cost formulas, each as its paper prints it, at the sizes of the stores.
# A code has length n, dimension k and h noisy places. Costs are base-2 logarithms of field operations.
# Each formula is first run on rows that are in print. No formula here is ours, and none is printed for our code.
# Two bounds on the searches follow the printed rows and not the statements: degree 2 or more, and at least one place left over. Part 3 shows what the second moves.
# Run: python3 vole_lpn.py   (under a minute)
from math import comb, inf, lgamma, log, log2

failed = []


def check(what, ok):
    print(("pass  " if ok else "FAIL  ") + what)
    if not ok:
        failed.append(what)


def add(*x):
    top = max(x)
    return top if top == -inf else top + log2(sum(2 ** (v - top) for v in x))


lg = lambda x: log2(x) if x > 0 else -inf
binom = lambda n, k: (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)
pairs = lambda x: x * (x - 1) // 2


def statistical(N, c, w):
    """Boyle et al., ePrint 2022/1035, sections 8.1 and 9: N (cN/(N - 1))^w, for c blocks of length N."""
    return log2(N) + w * log2(c * N / (N - 1))


def bernoulli(N, c, w):
    """The same paper, section 8.1, Gaussian elimination, with the constant of the O set to one."""
    return -(c - 1) * N * log2(1 - w / (c * N)) + 2 * log2((c - 1) * N) + log2(log2(N))


def gauss(n, k, h):
    """Liu et al., ePrint 2022/712, appendix B.1."""
    return 2.8 * log2(min(k, n - k)) + binom(n, h) - binom(n - k, h)


def algebraic_at(n, k, h, f, u, top=4):
    """Briaud and Oygarden, ePrint 2023/176, Proposition 5, at u guesses in each of f blocks, for degrees 2 to top (their tables begin at 2)."""
    b = n // h
    power = lambda a, e: [1] + [sum(comb(e, i) * a**i * comb(j - 1, i - 1) for i in range(1, j + 1)) for j in range(1, top + 1)]
    times = lambda x, y: [sum(x[i] * y[j - i] for i in range(j + 1)) for j in range(top + 1)]
    monomials = times(power(b - u, f), power(b, h - f))
    series = times(monomials, [(-1) ** j * comb(n - k - 1, j) for j in range(top + 1)])
    d = next((j for j in range(1, top + 1) if series[j] <= 0), None)
    if u >= b or d is None or d < 2 or k + 1 - f * u <= 0:
        return inf
    return -f * log2(1 - u / b) + log2(3 * (k + 1 - f * u)) + 2 * log2(sum(monomials[:d + 1]))


def algebraic(n, k, h):
    """A grid, a finer grid around its best point, and the edge where f u comes near k."""
    b = n // h
    step = max(1, b // 200)
    _, f, u = min((algebraic_at(n, k, h, f, u), f, u) for f in {max(1, h * i // 40) for i in range(1, 41)} for u in range(0, b, step))
    fine = min((algebraic_at(n, k, h, g, v), g, v) for g in range(max(1, f - h // 40 - 1), min(h, f + h // 40 + 1) + 1, max(1, h // 400))
               for v in range(max(0, u - step), min(b, u + step + 1), max(1, step // 40)))
    edge = min((algebraic_at(n, k, h, g, max(0, k // g - j)), g, max(0, k // g - j)) for g in range(1, h + 1) for j in range(4))
    return min(fine, edge)


def balanced_at(n, k, h, first, guesses, kept, excess, exponent=2.8):
    """Kim, Kim, Lee and Lee, arXiv 2610.29175v1 (ePrint 2026/2563), Corollary 1, at (eta_1, eta, eta_pre). Places past h whole blocks are set to zero, as there."""
    b = n // h
    n, k = b * h, k - (n - b * h)
    if not (0 <= first <= guesses and kept >= 0 and guesses + kept <= k and -(-(n - k + guesses + kept) // h) <= b):
        return inf
    reduce_ = lambda m, N: min(log2(m * N * min(m, N)), exponent * log2(max(m, N))) if m > 0 and N > 0 else -inf
    (w, f_lin), (mu1, f1), (mu, f), (mu2, f2), (nu, f_pre) = (divmod(x, h) for x in (n - k, first, guesses, guesses - first, kept))

    def free(m, g):
        a = b - w - m - 1
        return h * pairs(a) + (h - f_lin - g) * a if f_lin + g <= h else h * pairs(a) - (f_lin + g - h) * (a - 1)

    free1, free2 = free(mu1, f1), free(mu, f)
    start = (f_lin + f1) % h
    tau = h * w * mu2 + f_lin * mu2 + f2 * w + max(0, min(f_lin, start + f2) - start) + max(0, min(f_lin, start + f2 - h))
    n1, n2 = k - first, k - guesses
    N1, N2 = n1 * (n1 + 3) // 2, n2 * (n2 + 3) // 2
    if f * pairs(b - mu - 1) + (h - f) * pairs(b - mu) - N2 < excess:
        return inf
    N2a = N2 - kept * (kept + 1) // 2 - (free2 - f_pre * pairs(nu + 1) - (h - f_pre) * pairs(nu))
    trials = lambda x: -(x % h) * log2(1 - (x // h + 1) / b) - (h - x % h) * log2(1 - (x // h) / b) if x % h else -h * log2(1 - (x // h) / b)
    m = N2 + excess + tau - free2
    outer = add(reduce_(n - k, n - first), lg(free1), lg(m) + 2 * log2(n1 + 1), reduce_(m, N1 - free1))
    inner = add(lg((N2a + excess) * (n1 + 1) * (guesses - first)), reduce_(N2a - kept + excess, N2a - kept))
    return add(trials(first) + outer, trials(guesses) + inner)


def balanced(n, k, h, excess, exponent=2.8, rest=1):
    """A search from a grid downhill, with rest or more of the k places neither guessed nor preprocessed. The printed choices that are checked below leave one."""
    left = k - n % h
    at = lambda a, e, r: (balanced_at(n, k, h, a, e, left - e - r, excess, exponent), a, e, r)
    low, high = -1, left
    while high - low > 1:
        mid = (low + high) // 2
        low, high = (low, mid) if balanced_at(n, k, h, 0, mid, 0, excess) < inf else (mid, high)
    span = left - high
    best = min(at(e * i // 40, e, r) for e in {high + span * j // 40 for j in range(41)} for r in [rest, 2, 3, 5] + [2**j for j in range(3, 15)] for i in range(41))
    steps = [max(1, left // 40), max(1, span // 40), 64]
    while True:
        _, a, e, r = best
        near = min(at(a + x * steps[0], e + y * steps[1], max(rest, r + z * steps[2])) for x in (-1, 0, 1) for y in (-1, 0, 1) for z in (-1, 0, 1))
        if near[0] < best[0] - 1e-9:
            best = near
        elif max(steps) == 1:
            return best[0], (a, e, left - e - r)
        else:
            steps = [max(1, s // 2) for s in steps]


print("1. Rows in print")
rows = ((2**20, 4, 30, 80), (2**20, 2, 108, 128), (2**20, 4, 54, 128), (2**25, 4, 52, 128))
check("Boyle et al., Table 2: " + ", ".join(f"{statistical(N, c, w):.0f} for {x}" for N, c, w, x in rows), all(x <= statistical(N, c, w) < x + 2 for N, c, w, x in rows))
check("  control: one place fewer misses the level on each row", all(statistical(N, c, w - 1) < x for N, c, w, x in rows))
check("  elimination as in section 8.1, which does not set that table (section 9), returns lower figures on its rows with four blocks at 128 bits: " + ", ".join(f"{bernoulli(N, c, w):.0f}" for N, c, w, x in rows[2:]), all(bernoulli(N, c, w) < x - 10 for N, c, w, x in rows[2:]))
rows = ((2**16, 32, 108, 132), (2**18, 31, 112, 139), (2**20, 30, 116, 145))
check("Liu et al., Table 4, elimination: " + ", ".join(f"{gauss(4 * n, 3 * n, h):.1f} for {x}" for n, h, x, _ in rows), all(0 <= gauss(4 * n, 3 * n, h) - x < 1 for n, h, x, _ in rows))
check("  control: one place more misses each row", all(gauss(4 * n, 3 * n, h + 1) - x > 1 for n, h, x, _ in rows))
got = [algebraic(4 * n, 3 * n, h)[0] for n, h, _, _ in rows]
check("Proposition 5 of Briaud and Oygarden by our search, which ends near the edge f u = k here, for the algebraic column of Liu et al., Table 4 (from their estimator): " + ", ".join(f"{g:.1f} for {r[3]}" for g, r in zip(got, rows)), all(abs(g - r[3]) < 5 for g, r in zip(got, rows)))
rows = ((2**16, 7391, 389, 111), (2**12, 1589, 98, 107), (2**14, 3482, 338, 150))
got = [algebraic(n, k, h)[0] for n, k, h, _ in rows]
check("Briaud and Oygarden, Tables 3 and 5: " + ", ".join(f"{g:.1f} for {r[3]}" for g, r in zip(got, rows)), all(abs(g - r[3]) < 1 for g, r in zip(got, rows)))
check("  control: a tenth more places misses each row", all(algebraic(n, k, h + h // 10)[0] - x > 1 for n, k, h, x in rows))
rows = ((2**16, 2**15, 69, 1, 97.90, (11011, 28235, 4477)), (2**14, 2**13, 74, 1, 95.57, (3948, 7092, 1069)), (2**20, 32771, 2467, 1, 84.50, (0, 11826, 20843)),
        (2**18, 15336, 1312, 1, 93.45, (2211, 7293, 6986)), (2**16, 7391, 667, 1, 110.45, (2752, 4894, 2326)), (2**10, 652, 106, 2, 150.32, None),
        (10805248, 589760, 1319, 1, 110.23, (6958, 300538, 289221)), (642048, 19870, 2508, 1, 82.78, None))
got = [balanced(n, k, h, c) for n, k, h, c, _, _ in rows]
check("Kim et al., Tables 1 to 3: " + ", ".join(f"{g[0]:.2f}" for g in got) + ", all as printed, with the printed parameters where we could read them",
      all(abs(g[0] - r[4]) < 0.006 and r[5] in (None, g[1]) for g, r in zip(got, rows)))
check("  control: the exponent 3 in place of 2.8 misses each row", all(balanced(n, k, h, c, 3)[0] - x > 0.006 for n, k, h, c, x, _ in rows))
check("  with no place left over (eta + eta_pre = k) each row is missed by about one bit", all(0.8 < x - balanced(n, k, h, c, rest=0)[0] < 1.2 for n, k, h, c, x, _ in rows))

print("2. The stores: four blocks of length n', n' - 1 outputs")
P, EXCESS = 240 * 2**13 * 8380417 + 1, 16
for h in (136, 172, 260):
    for N in (122849, 31991):
        n, k = 4 * N, 3 * N + 1
        cost, (first, guesses, kept) = balanced(n, k, h, EXCESS)
        wrong = 2 * log2(k - guesses) - EXCESS * log2(P) + cost      # their condition on the excess of equations, with room
        check(f"{h} places, n' = {N}: statistical {statistical(N, 4, h):.0f}, elimination {gauss(n, k, h):.0f}, algebraic {algebraic(n, k, h)[0]:.0f}, "
              f"balanced {cost:.0f} at {(first, guesses, kept)}; section 8.1 {bernoulli(N, 4, h):.0f}", wrong < -40)
print("3. At 136 places, without the bound on places left over: " + "; ".join(
    f"n' = {N}: balanced with no place left over {balanced(4 * N, 3 * N + 1, 136, EXCESS, rest=0)[0]:.0f}" for N in (122849, 31991)))
print("   share of a block that the algebraic row guesses: " + ", ".join(f"{algebraic(4 * N, 3 * N + 1, 136)[2] / (4 * N // 136):.2f}" for N in (122849, 31991)))
print("4. The printed speed-ups for cyclic codes, in bits: " + "; ".join(f"n' = {N}: {log2(3 * N) / 2:.1f} and {log2(4 * N) / 2:.1f}" for N in (122849, 31991)))
raise SystemExit(1 if failed else 0)
