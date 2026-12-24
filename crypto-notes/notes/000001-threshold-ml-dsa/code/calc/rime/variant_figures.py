#!/usr/bin/env python3
"""Recomputes figures of proofs/rime-variants.md from the parameter lines of specs/rime-variants.md.

Command: python3 variant_figures.py
Each check has a control that must fail. Floating point suffices for the digits printed.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, erfc, exp, gcd, log, log2, pi, sqrt
from pathlib import Path

SETS = {65: dict(n1=1280, n2=1536, tau=49), 87: dict(n1=1792, n2=2048, tau=60)}

SPEC = (Path(__file__).resolve().parents[3] / "specs" / "rime-variants.md").read_text()


def rows(title):
    """The lines of integers that follow a title in the specification, with continued lines joined."""
    out = []
    for line in SPEC.split("\n" + title, 1)[1].splitlines()[1:]:
        if line.startswith("    |"):
            out[-1] += line
        elif line[:1].isdigit():
            out.append(line)
        else:
            break
    return "\n".join(out)


ESTIMATES = {65: rows("suite 7:").replace("|", ""), 87: rows("suite 8:").replace("|", "")}
OPEN = rows("suite 9:")


def lcm_to(m):
    out = 1
    for x in range(1, m + 1):
        out = out * x // gcd(out, x)
    return out


def theta(v):
    """Twice the sum of exp(-2 pi^2 v k^2) over k >= 1: the relative error of a Gaussian sum over the integers."""
    return 2 * sum(exp(-2 * pi * pi * v * k * k) for k in range(1, 400))


def normal_cdf(x):
    return erfc(-x / sqrt(2)) / 2


def posterior(prior, given):
    """The variance of a coefficient of the hidden piece given estimates (weight g, noise variance v)."""
    return 1 / (1 / prior + sum(g * g / v for g, v in given))


def log_factor(prior, given, gap_scale=1.0):
    """The gap delta, the width sigma_0 and the logarithm of the factor of Lemma E2 for one coefficient."""
    a2 = posterior(prior, given)
    weights = sorted(((g * a2 / v, v) for g, v in given), reverse=True)
    gap2 = max(weights[0][0] ** 2, 2**-10) * gap_scale**2
    chain, total = weights + [(1 - a2 / prior, prior)], 0.0
    d = gap2
    for c, v in chain:
        total += log(1 + theta(1 / (1 / v + c * c / d)))
        d += c * c * v
    total += log(1 + theta(d))
    a02 = a2 - gap2
    total += log(1 + theta(4096 * a02)) - log(1 - theta(a2)) - log(1 - theta(4096 * a02 * gap2 / a2))
    return sqrt(gap2), sqrt(a02), total


def energies(s, t, n, vp, h):
    """Mean squared lengths of c times the share and of c times the rest, for party 0 in the set 0..t-1."""
    d, members = lcm_to(min(t, n - t + 1)), set(range(t))
    pair, own = h[0] > 0, len(h) > 4
    w = {j: (h[3] if j in members else h[2]) / 2**16 for j in range(1, n)} if pair else {}
    share = rest = 0.0
    for u in combinations(range(1, n), t - 1):
        full = d / len(members - set(u))
        share += full**2
        rest += (full - sum(w[j] for j in w if j not in u) - (h[6] / 2**16 if own else 0)) ** 2
    noise = [sum(x * x for x in w.values()) * h[b] + ((h[6] / 2**16) ** 2 * h[4 + b] if own else 0) for b in (0, 1)]
    scale = (vp[0], 16 * vp[1])
    energy = lambda k, extra: s["tau"] * (s["n1"] * (k * scale[0] + extra[0]) + 2 * s["n2"] * (k * scale[1] + extra[1]))
    return d, share / d**2, energy(rest, noise)


def estimates():
    ok = True
    print("estimates: set T N | sigma_star | delta | sigma_0 | log2 ln F or log2 F | M | share, rest in pieces | rest / nom")
    for which, lines in ESTIMATES.items():
        s = SETS[which]
        for line in lines.splitlines():
            v = [int(x) for x in line.split()]
            t, n, vp, big_v, big_l, nom, h = v[0], v[1], (v[2] / 256, v[3] / 256), v[5], v[7], v[8], v[12:]
            m = n - t + 1
            lists = [[(g, h[b])] * comb(m, 2) * (h[0] > 0) + ([(g, h[4 + b])] * m if len(h) > 4 else [])
                     for b, g in ((0, 1), (1, 4))]
            star = [posterior(vp[b], lists[b]) for b in (0, 1)]
            parts = [log_factor(vp[b], lists[b]) for b in (0, 1)]
            total = s["n1"] * parts[0][2] + s["n2"] * parts[1][2]
            halved = sum(s[k] * log_factor(vp[b], lists[b], 0.5)[2] for b, k in ((0, "n1"), (1, "n2")))
            d, share, rest = energies(s, t, n, vp, h)
            piece = s["tau"] * (s["n1"] * star[0] + 32 * s["n2"] * star[1])
            shown = f"log2 ln F = {log2(total):.2f}" if which == 65 else f"log2 F = {total / log(2):.3f}"
            print(f"  {which} {t} {n} | {sqrt(star[0]):.3f} {sqrt(star[1]):.4f} | {parts[0][0]:.3f} {parts[1][0]:.3f} | "
                  f"{parts[0][1]:.3f} {parts[1][1]:.4f} | {shown} | {exp(big_l / (64 * d * d * big_v)):.3f} | "
                  f"{share:.2f} {rest / d**2 / piece:.2f} | {rest / nom:.3f}")
            ok &= abs(rest / nom - 1) < 0.03 and (total <= 2**-15.8 if which == 65 else total <= 2.04 * log(2))
            ok &= halved > 2**-15.8 if which == 65 else halved > 2.04 * log(2)  # control: half the gap must fail
    return ok


def put(phi, m, b):
    """The chance of an abstention, E (phi - exp(-b G - b^2 / 2) / m)^+ for a standard normal G."""
    d = (log(phi * m) + b * b / 2) / b
    return phi * normal_cdf(d) - normal_cdf(d - b) / m


def opened():
    ok = True
    print("open: T N place | M | B | phi | phi M | log2 (K delta) | log2 shortfall | abstention without the blur, at b = 0.7 B and B")
    for line in OPEN.splitlines():
        head, *places = [[int(x) for x in part.split()] for part in line.split("|")]
        for j, (v, big_l, nom, nb, qb, phi) in enumerate(places, 1):
            m, b, phi = exp(big_l / (64 * v)), sqrt(2 * qb / (64 * v)), phi / 2**16
            rate, short = head[4] * put(phi, m, b), put(phi, 1, b)
            print(f"  {head[0]} {head[1]} {j} | {m:.3f} | {b:.4f} | {phi:.4f} | {phi * m:.3f} | {log2(rate):.2f} | "
                  f"{log2(short):.1f} | {put(phi, m, 0.7 * b):.5f} {put(phi, m, b):.5f}")
            mean = -head[7] / (head[6] * 2**30)
            x_max = mean + 64 / 336 * (4 - mean) + 272 / 336 * 0.01 / head[6] + 2**-20
            ok &= (1 - 1183**2 / v) * qb >= x_max * nom > 0.97 * qb  # Lemma O2; control: a ceiling 3% lower fails
            ok &= abs(log2(rate) + 4) < 0.02 and log2(short) < -55.4 and 0.80 < phi * m < 0.98 and 2 * int(sqrt(1058 * v)) <= 1046942
            ok &= log2(head[4] * put(1.05 * phi, m, b)) > -3.5  # control: a higher floor abstains too often
    print("audit: chance that m shaped attempts of K + 4 escape four audits")
    for k in (11, 52, 81):
        print(f"  K = {k}: " + ", ".join(f"m = {m}: {comb(k + 4 - m, 4) / comb(k + 4, 4):.4f}" for m in (1, k // 4, k // 2, k)))
    return ok


def cells():
    """The sizes of the 1,024 cells of Z_q, the error of a decoded cell, and the exponent of Lemma 6."""
    q, size, worst = 8380417, [0] * 1024, 0
    for w in range(q):
        x = (w + (w >> 10)) >> 13
        size[x] += 1
        if w % 8 == 0 or w > q - 9000:
            worst = max(worst, abs(((2 * x + 1) * q >> 11) - w))
    run = max(sum(size[(a + b) % 1024] for b in range(64)) for a in range(1024))
    phases = all((((2 * x + t) * q >> 11) % q * 2**16 + q // 2) // q % 2**16 == 32 * (2 * x + t) % 2**16
                 for x in range(1024) for t in range(2, 11))
    bits = [n * log2(q / run) - 48 for n in (1536, 2048)]
    print(f"cells: {min(size)} to {max(size)} values; 64 in a row hold at most {run}; error at most {worst}; "
          f"exponents {bits[0]:.1f} and {bits[1]:.1f}")
    plain = [min(q - (x << 13), 2**13) for x in range(1024)]  # control: the plain top ten bits leave a cell of one value
    return phases and worst <= 4100 and bits[0] > 6095 and bits[1] > 8143 and min(plain) == 1 < min(size)


def wrong_approvals():
    """The least number of edges of a graph on n - f vertices that no t - 1 - f vertices cover."""
    def least(t, n, f, more=0):
        pairs = list(combinations(range(n - f), 2))
        for count in range(1, len(pairs) + 1):
            for edges in combinations(pairs, count):
                if all(any(a not in u and b not in u for a, b in edges) for u in combinations(range(n - f), t - 1 - f + more)):
                    return count
    found = {(t, n): [least(t, n, f) for f in range(t)] for t, n in ((2, 3), (3, 5), (4, 5), (4, 7))}
    print("repair: wrong approvals that give the key, for f = 0, 1, ...:", found)
    fewer = [least(3, 5, f, -1) for f in range(2)]  # control: one vertex fewer misses one of two disjoint edges, then any edge
    return found[3, 5] == [4, 2, 1] and found[4, 5] == [10, 6, 3, 1] and fewer == [2, 1]


def shortest(t, n):
    """The factor of Theorem B1, from the projections of the weights on the eigenspaces of the Johnson graph."""
    k = t - 1
    sets = [frozenset(u) for u in combinations(range(n), k)]
    index = {u: x for x, u in enumerate(sets)}
    near = [[index[u - {a} | {b}] for a in u for b in range(n) if b not in u] for u in sets]
    weights = [Fraction(0 not in u, len(set(range(t)) - u)) for u in sets]
    values, total = [(k - j) * (n - k - j) - j for j in range(min(k, n - k) + 1)], 0.0
    for j, own in enumerate(values):
        v = weights
        for other in values[:j] + values[j + 1:]:
            v = [(sum(v[y] for y in near[x]) - other * v[x]) / (own - other) for x in range(len(sets))]
        total += sqrt((comb(n, j) - (comb(n, j - 1) if j else 0)) * sum(x * x for x in v))
    return total**2 / len(sets)


def sharing():
    sizes = ((2, 2), (2, 3), (3, 5), (4, 5), (4, 7), (5, 7), (5, 9), (6, 9), (7, 10), (2, 40), (3, 24))
    limit = lambda t: (1 + sum(sqrt(t / j) for j in range(1, t))) ** 2 / t**2
    print("shortest sharing:", ", ".join(f"{t} of {n} {shortest(t, n):.3f} (limit {limit(t):.3f})" for t, n in sizes))
    ok = all(1 - 1e-9 <= shortest(t, n) < limit(t) < 4 for t, n in sizes)
    return ok and not shortest(3, 5) < shortest(3, 4)  # control: a further party does not shorten shares


def excuses():
    """Theorem B2 beside the rule: the largest forcing level, over 1 / M, at the rule's own rates."""
    ok = True
    print("excuses: T N rank | p_F M of the rule | bound")
    for line in OPEN.splitlines():
        head, *places = [[int(x) for x in part.split()] for part in line.split("|")]
        for j, (v, big_l, nom, nb, qb, phi) in enumerate(places, 1):
            m, square = exp(big_l / (64 * v)), 2 * nom / (64 * v)
            pieces = comb(head[1] - j, head[1] - head[0]) if len(places) > 1 else 1
            lam = 49**2 * pieces * max(head[2] / 256 / (32 * v), head[3] / 256 / v)
            shift = sqrt((square - lam * (1 + lam)) / (1 + lam))
            tail = lambda x: normal_cdf(-x)
            best = lambda rate: min((tail(k / 100) / m + rate + 2.0**-63) / tail(k / 100 * sqrt(1 + lam) - shift) for k in range(int(100 * sqrt(square)) + 51, 900))
            print(f"  {head[0]} {head[1]} {j} | {phi / 2**16 * m:.3f} | {best(2**-4 / head[4]) * m:.3f}")
            ok &= lam <= 1e-3 and phi / 2**16 <= best(2**-4 / head[4])
            ok &= phi / 2**16 > best(2**-14 / head[4])  # control: with rarer abstentions this level is out of reach
    return ok


if __name__ == "__main__":
    results = [estimates(), opened(), cells(), wrong_approvals(), sharing(), excuses()]
    print("pass" if all(results) else "FAIL")
    raise SystemExit(not all(results))
