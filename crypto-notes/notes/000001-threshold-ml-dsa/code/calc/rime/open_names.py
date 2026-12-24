"""The open form of Rime (suite 9): the cost of rejection, the size of the integer e of its rule (proofs/rime-variants.md, section 3), and the rates of names.

Command: python3 open_names.py
Inputs: the rows of suite 9, p_c on long keys from the stored run of long_keys.py, and p_S, set above the means that open_rates.py and long_keys.py measure. Each check has a control that must fail.
"""
import sys
from itertools import combinations
from math import ceil, comb, isqrt

from mpmath import erfc, exp, log, mp, mpf, pi, sqrt

from _long import taken
from _open import open_rows
from variant_constants import reach

mp.prec = 300
A, QS, D0, ETA = 4096, mpf(2) ** 64, mpf(2) ** -55, mpf(2) ** -59
ES = (1 + mpf(2) ** -110) / (1 - mpf(2) ** -110)
SPREAD = 2.0**-13.1
lg = lambda x: float(log(x, 2))
cdf = lambda x: erfc(-x / sqrt(2)) / 2
pdf = lambda x: exp(-x * x / 2) / sqrt(2 * pi)


def put(level, m, width):
    """E (level - exp(-width N - width^2 / 2) / m)^+ for a standard normal N."""
    d = (log(level * m) + width**2 / 2) / width
    return level * cdf(d) - cdf(d - width) / m


def clipped(nu, ln_m, zeta):
    """E Theta^+ and G(nu) of the main proof."""
    m, s = nu * nu / 2 - ln_m, nu / sqrt(1 - zeta)
    plus = s * pdf(m / s) + m * cdf(m / s)
    return plus, (exp(-A * m + A * A * s * s / 2) * cdf(m / s - A * s) - cdf(m / s) + A * plus) / exp(ln_m)


def rejection(row, r, spoil=1):
    """The bracket of Lambda for one rank, with its parts and conditions (Lemmas N1 and N2)."""
    z, zeta, budget = 64 * r.v, mpf(1183**2) / r.v, mpf(-row.off) / 2**30
    ln_m, nu0, top, level = mpf(r.ell) / z * spoil, sqrt(mpf(2 * r.nom) / z), sqrt(mpf(2 * r.ceiling) / z), mpf(r.phi) / 2**16
    m, m0 = exp(ln_m), budget / row.tilt
    x_max = m0 + mpf(64) / 336 * (4 - m0) + mpf(272) / 336 * mpf("0.01") / row.tilt + mpf(2) ** -20
    g = lambda x: clipped(nu0 * sqrt(x), ln_m, zeta)[1]
    cells, sup = [(x_max * i / 64, x_max * (i + 1) / 64) for i in range(64)], mpf(0)
    best = max(g(hi) * exp(-row.tilt * hi) for _, hi in cells)
    while cells:  # G is nondecreasing, so a cell is bounded by G at its right end and the weight at its left end
        lo, hi = cells.pop()
        right = g(hi)
        best = max(best, right * exp(-row.tilt * hi))
        if right * exp(-row.tilt * lo) <= best * mpf("1.0004"):
            sup = max(sup, right * exp(-row.tilt * lo))
        else:
            cells += [(lo, (lo + hi) / 2), ((lo + hi) / 2, hi)]
    mean, nu = 8 * ES * exp(budget + mpf("0.01")) * sup, nu0 * sqrt(x_max)
    plus, g_max = clipped(nu, ln_m, zeta)
    clip = ES * (plus + m * D0)
    flag, abstain = 3 * mpf(2) ** -110 + ES * clip, put(level, m, top)
    excuse = 1 - 1 / m - abstain
    most = max(flag, ETA / abstain, (flag / m + ETA) / excuse)
    outcome = A * A / 2 * exp(A * most) * (flag**2 / m + ETA**2 / abstain + (flag / m + ETA) ** 2 / excuse)
    release = exp(2 * A * clip) * (ES * m * (g_max + A * A * D0 * D0 * m * exp(nu * nu) / 2) + A * A * D0 * clip)
    bracket = exp(256 * release + 2 * A * clip) * (mean + 3 * A * A * D0 * D0 + A * A * D0 * clip) + outcome + A * (ES - 1)
    grid = mpf(2) ** -56 * level * (mpf("0.968") + mpf("2.4") * top) / 12
    floors = mpf(2) ** -64 + mpf(2) ** -87 + mpf("1.8") * level * (1 + top) / (2**32 * z)
    ok = clip <= 0.5 and ES * m * exp(nu * nu) <= 6 and (1 - zeta) * top**2 >= nu * nu and level * m < 1
    ok = ok and put(level, 1, top) + grid + floors < D0 and grid + floors + (ES - 1) * abstain < ETA
    return dict(bracket=bracket, clip=clip, outcome=outcome, release=release, mean=mean, abstain=abstain, m=m, ok=ok,
                errors=grid + floors, total=put(level, 1, top) + grid + floors)


def size_of_e(r, more=0):
    """The integer e of Rule, term by term at L = 1: a nonce within the range of Sample, and a share within 2^nb under 49 signs."""
    w = 49 * 2 ** (r.nb + more)
    return 2 * w * (1280 * reach(32 * r.v) + 8 * 1536 * reach(r.v)) + (1280 + 2 * 1536) * w * w + r.ell


def short_miss(r, level=5.75):
    """Lemma N3: an ideal response fails Short with at most this chance, on each coset."""
    zeta = mpf(1183**2) / r.v
    return 5632 * ES * min(cdf(a * sqrt(zeta) - level * sqrt(1 - zeta)) / cdf(a) for a in (mpf(i) / 50 for i in range(1, 200)))


def long_bound(row, pieces, v, x=64):
    """Lemma N4: the squared length that c times a sum of honest pieces passes with chance exp(-x) at most."""
    l1, l2 = mpf(pieces * row.vp[0]) / (256 * 32 * v), mpf(pieces * row.vp[1]) / (256 * v)
    return (49 * (1280 * l1 + 1536 * l2) + 2 * sqrt(x * (49**2 + 64**2) * (1280 * l1**2 + 1536 * l2**2))
            + 2 * x * (49 + 64 * sqrt(255)) * max(l1, l2))


def usable(row, corrupt, combine):
    """Lemma N6: the mean chance that a well-formed attempt combines beside raw corrupt nonces."""
    count = [comb(row.n - 1 - j, row.t - 1 - j) for j in range(row.t)]
    out = combine - sum(short_miss(r) for j, r in enumerate(row.ranks) if j not in corrupt) - mpf(2) ** -36
    if corrupt:
        shift = long_bound(row, sum(count[j] for j in corrupt), sum(r.v for r in row.ranks))
        out -= sqrt((1 - combine) * (ES**2 * exp(shift) - 1)) + mpf(2) ** -9 * (1 + mpf(2) ** -70)
        for j in corrupt:
            own, miss = long_bound(row, count[j], row.ranks[j].v), short_miss(row.ranks[j])
            out -= min(ES * exp((o - 1) * own / 2) * miss ** (1 - mpf(1) / o) for o in range(2, 200))
    return float(out)


def binomial(n, p): return [comb(n, k) * p**k * (1 - p) ** (n - k) for k in range(n + 1)]


def batch(row, parts, corrupt, chance, allowed):
    """Lemma N7: audits miss, and the good attempts number at most allowed(most abstentions of an honest signer)."""
    k, good, joint = row.k, 1.0, {(0, 0): 1.0}
    for j, (r, part) in enumerate(zip(row.ranks, parts)):
        good *= r.phi / 2**16 if j in corrupt else float(1 / part["m"])
        if j not in corrupt:
            one, new = binomial(k, part["delta"]), {}
            one = one[:9] + [sum(one[9:])]  # nine or more abstentions count as a loss
            for (top, total), p in joint.items():
                for a, pa in enumerate(one):
                    key = (max(top, a), total + a) if a < 9 else (k, k)
                    new[key] = new.get(key, 0) + p * pa
            joint = new
    few = [sum(p * sum(binomial(max(j - total, 0), good)[:allowed(top) + 1]) for (top, total), p in joint.items()) for j in range(k + 5)]
    out = 0.0
    for y, py in enumerate(binomial(k + 4, chance)):
        left = range(y + 1) if corrupt else [y]
        out += py * max(sum(comb(v, i) * comb(k + 4 - y, 4 - i) * few[v - i] for i in range(min(v, 4) + 1)) for v in left)
    return (1 + 2**-22) * out / comb(k + 4, 4) + (row.t - len(corrupt)) * (SPREAD + 2**-20)


def main():
    ok, rows, rounded = True, open_rows(), []
    print("rejection: T N | Lambda | log2 of clip, outcome, release, mean cost (worst rank) | shortfall, errors of the rule | log2 of a bound on |e|, rounded up | control")
    table = {}
    for row in rows:
        parts = [rejection(row, r) for r in row.ranks]
        for r, part in zip(row.ranks, parts):
            part["delta"] = float(part["abstain"] + ETA + ES * short_miss(r) / part["m"])
        table[row.t, row.n] = parts
        scale = (1 + mpf(2) ** -74) ** 8 * QS * row.k
        lam, worse = scale * max(p["bracket"] for p in parts), scale * rejection(row, row.ranks[-1], mpf("0.99"))["bracket"]
        top = lambda name: lg(max(p[name] for p in parts))
        size, wide = max(size_of_e(r) for r in row.ranks), min(size_of_e(r, 14) for r in row.ranks)
        print(f"  {row.t} {row.n} | {float(lam):.0f} | {top('clip'):.1f} {top('outcome'):.2f} {top('release'):.1f} {top('mean'):.2f} | "
              f"{top('total'):.2f} {top('errors'):.2f} | {ceil(10 * lg(size)) / 10:.1f} | ln M times 0.99: {float(worse):.0f}; nb + 14: {lg(wide):.1f}")
        ok &= all(p["ok"] for p in parts) and lam <= 1598 < worse and top("outcome") <= -75.1 and size < 2**58 < wide
    print("names: T N | p_c | log2 Short misses | drop for 1, 2 corrupt | log2 p_un | log2 p_mix | mean batches | log2 honest suspect | K delta | p_un, p_mix at p_c - 0.025")
    for row in rows:
        t, n, k, parts, combine = row.t, row.n, row.k, table[row.t, row.n], taken(("open", row.t, row.n))
        sets = [c for x in range(min(n - t, t - 1) + 1) for c in combinations(range(t), x)]
        chance = {c: usable(row, c, combine) for c in sets}
        worst = lambda allowed: max(batch(row, parts, c, chance[c], allowed(len(c))) for c in sets)
        unnamed, mixed = worst(lambda x: lambda m: x * max(m - 1, 0)), worst(lambda x: lambda m: x * m)
        low = {c: usable(row, c, combine - 0.025) for c in sets}
        lower = [max(batch(row, parts, c, low[c], f(len(c))) for c in sets) for f in (lambda x: lambda m: x * max(m - 1, 0), lambda x: lambda m: x * m)]
        drop = [combine - min(chance[c] for c in sets if len(c) == x) for x in range(1, min(n - t, t - 1) + 1)]
        signs = chance[()] / float(mp.fprod(p["m"] for p in parts))
        honest = max(k * p["delta"] for p in parts) * (1 - signs) ** (k - 1) + SPREAD + 2**-20
        miss = max(short_miss(r) for r in row.ranks)
        print(f"  {t} {n} | {combine:.3f} | {lg(miss):.2f} | {' '.join(f'{x:.4f}' for x in drop)} | {lg(unnamed):.2f} | {lg(mixed):.2f} | "
              f"{((1 - mixed) ** -(n - t + 1) - 1) / mixed:.2f} | {lg(honest):.2f} | {max(k * p['delta'] for p in parts):.4f} | {lg(lower[0]):.2f} {lg(lower[1]):.2f}")
        up = lambda x, places: f"{ceil(x * 10**places) / 10**places:.{places}f}"
        rounded.append(f"  {t} {n} | {combine:.3f} | {up(max(drop, default=0), 3)} | {up(lg(unnamed), 1)} | {up(lg(mixed), 1)} | {up(lg(honest), 1)} | "
                       f"{up(((1 - mixed) ** -(n - t + 1) - 1) / mixed, 2)} | {up(max(lg(lower[0] / unnamed), lg(lower[1] / mixed)), 2)}")
        ok &= miss <= 2**-13.9 < short_miss(row.ranks[0], 5.6) and honest <= 2**-10.8 and max(k * p["delta"] for p in parts) < 0.068
        ok &= n == t or worst(lambda x: lambda m: x * (m + 1)) > 2 * mixed  # control: one free abstention costs over a bit
        ok &= all(2 * isqrt(1058 * r.v) <= 1046942 for r in row.ranks)
    print("rounded up: T N | p_c | drop | log2 p_un | log2 p_mix | log2 honest suspect | mean batches | rise in bits at p_c - 0.025", *rounded, sep="\n")
    print("pass" if ok else "FAIL")
    return not ok


if __name__ == "__main__":
    sys.exit(main())
