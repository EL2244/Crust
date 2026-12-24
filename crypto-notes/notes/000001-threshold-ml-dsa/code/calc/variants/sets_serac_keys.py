"""Key generation on five values, the noise and the terms of the joined bound of Serac on ML-DSA-44 and ML-DSA-87 (proofs/other-sets-serac.md).

Run:  python3 sets_serac_keys.py   (under a minute)
"""
import contextlib
import io
import random
import sys
from math import ceil, comb, exp, log, log2, sqrt
from pathlib import Path

from scipy.stats import binom

from _sets_profile import BY_SET, TODAY
from _sets_serac import PARS, SE, batch
from _sets_serac_table import P, SETS, TABLES, q

HERE, bad = Path(__file__).resolve().parent, []
K = {"__file__": str(HERE / "moulin_cores_keys.py"), "__name__": "keys"}
text = (HERE / "moulin_cores_keys.py").read_text()
with contextlib.redirect_stdout(io.StringIO()):
    exec(text.split("seen, good =")[0], K)
    exec("chain = [1, 6]" + text.split("chain = [1, 6]")[1].split("worst, holds")[0], K)
FP, FQ, sets, fit = K["FP"], K["FQ"], K["sets"], K["fit"]
CANDIDATES = {44: 1312, 87: 2560}


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


print("1. Constants")
fifth = (P - 1) // 5
d, (base, w) = pow(5, -1, fifth), next((g, pow(g, fifth, P)) for g in range(2, 99) if pow(g, fifth, P) != 1)
A, B, inv5 = w - pow(w, 4, P), w * w - pow(w, 3, P), pow(5, -1, P)
l1, l2 = -(A + 2 * B) * inv5 % P, (2 * A - B) * inv5 % P
five = lambda z: (l1 * (z - pow(z, 4, P)) + l2 * (z * z - pow(z, 3, P)) + 2) % P - 2
check(f"5 divides P - 1 once; the exponent of the fifth root is {d:,}; with w = {base}^((P - 1)/5) the factors {l1:,} and {l2:,} take w^0 to w^4 to {[five(pow(w, i, P)) for i in range(5)]}",
      fifth % 5 and w != 1 and sorted(five(pow(w, i, P)) for i in range(5)) == [-2, -1, 0, 1, 2])
for name, n in CANDIDATES.items():
    p, kappa = PARS[name], PARS[name].nz * log(1 + 4 / 2 ** 26) + 2 * log(P / (329 * 2 ** 40))
    check(f"{name}: the factor of a key generation is {exp(kappa):.4f}; fewer than {p.nw:,} of {n:,} candidates pass with chance {binom.cdf(p.nw - 1, n, 5 / 6):.1e}; the largest sum of squares is 2^{log2(127 * (4 * p.nz) ** 2):.1f}",
          exp(kappa) < 1.0044 and binom.cdf(p.nw - 1, n, 5 / 6) < 1e-5)

print("2. A run on points, five holders with two corrupt")
rng, third = random.Random(5), (q - 1) // 3
keep = lambda R, x, m: (lambda mask: (lambda e: {j: (mask[j] + e) % m for j in x})(R.open({j: (x[j] - mask[j]) % m for j in x})))(R.share({U: rng.randrange(m) for U in sets}))
times = lambda a, b, m: {j: a[j] * b[j] % m for j in a}
cube, root = pow(3, -1, third), next(x for x in (pow(g, third, q) for g in range(2, 99)) if x != 1)


def by_fifth(lie=0):
    a = FP.share({U: rng.randrange(P) for U in sets})
    a2 = keep(FP, times(a, a, P), P)
    a3, a4 = keep(FP, times(a2, a, P), P), keep(FP, times(a2, a2, P), P)
    a4 = {j: (v + lie) % P for j, v in a4.items()}
    c = pow(pow(FP.open(times(a2, a3, P)), d, P), -1, P)
    s = {j: (l1 * (a[j] * c - a4[j] * pow(c, 4, P)) + l2 * (a2[j] * c * c - a3[j] * pow(c, 3, P))) % P for j in a}
    return (FP.open({j: s[j] for j in (1, 2, 4)}) + 2) % P - 2


def by_pair(drop=True):
    while True:
        a, r = (FQ.share({U: rng.randrange(q) for U in sets}) for _ in range(2))
        a2, sq = keep(FQ, times(a, a, q), q), FQ.open(times(r, r, q))
        c = pow(pow(FQ.open(times(a, a2, q)), cube, q), -1, q)
        low = min(x for x in (lambda y: (y, q - y))(sqrt_q(sq)))
        b = {j: (r[j] * pow(low, -1, q) + 1) * pow(2, -1, q) % q for j in r}
        t = {j: (a[j] * c - a2[j] * c * c) * pow(root - root * root, -1, q) % q for j in a}
        one = {j: (t[j] + (2 - a[j] * c - a2[j] * c * c) * pow(3, -1, q)) * pow(2, -1, q) % q for j in a}      # (t + t^2) / 2
        if not drop or FQ.open(times(b, one, q)) == 0:
            return (FQ.open({j: (t[j] + 3 * b[j] - 1) % q for j in (2, 3, 5)}) + 2) % q - 2


def sqrt_q(y):      # q - 1 = 2^13 * 1023
    x, t, z, m = pow(y, 512, q), pow(y, 1023, q), pow(5, 1023, q), 13
    while t != 1:
        i = next(i for i in range(1, m) if pow(t, 2 ** i, q) == 1)
        b = pow(z, 2 ** (m - i - 1), q)
        x, z, m = x * b % q, b * b % q, i
        t = t * z % q
    return x


for name, fn, wrong in (("fifth roots modulo P", by_fifth, lambda: by_fifth(1)), ("a bit and a trit modulo q", by_pair, lambda: by_pair(False))):
    got, off = [fn() for _ in range(500)], [wrong() for _ in range(60)]
    check(f"{name}: counts of -2 to 2 in 500 draws {[got.count(v) for v in range(-2, 3)]}; control (a false fourth power, or no drop): {sum(abs(v) > 2 for v in off)} of 60 lie outside", min(got.count(v) for v in range(-2, 3)) > 70 and all(abs(v) <= 2 for v in got) and any(abs(v) > 2 for v in off))

print("3. kB that a party sends in key generation: modulo P; modulo q; tags; check; all; GB of streams")
tests, bare, word = 12 * (9 + 16 + 1) + 80 + 4 * 96 + 1 + 1, 13, 49 * 2 ** 49 / P


def row(name, z, M, f, tags):
    p, two, one, folds, keys = PARS[name], (2 * f + 1) / M, (f + 1) / M, M <= 3 * f, comb(M - 1, f)
    n, deg, ep = CANDIDATES.get(name, p.nw), z.degree(q), z.element(P)
    a, b, c = 49 / 8 * ((4 * p.nz + 128 + tests) * two + (p.nz + 2) * one), 23 / 8 * (4 * n * two + p.nw * one) + 32 * one, tags * M * 256 * deg * 23 / 8 * two
    levels, y = SE["blocks"](4 * p.nz + 128 * p.nz + 127 + tests), batch(z, M, f, 1, l=z.ell, lr=z.ell_ring, residues=4 * n + p.nw * M * tags, flat=not folds)
    e = y["sent"] + ep * ((SE["values"](levels) * two + one) * folds + M - 1)
    drawn = word * (4 * p.nz + 128 + tests - bare + z.degree(P) * ((SE["values"](levels) + 1) * folds + M * (1 + folds))) + 26 * p.nz + 23 * (4 if name == 65 else 3) * n + tags * M * 256 * 23 * deg
    return a, b, c, e, keys * drawn + ((M - 1) * comb(M - 2, f) + keys) * tags * (256 * 23 * deg + p.nw * p.top) + y["stream"]


ROWS = ((4, 1, 0), (10, 3, 0), (13, 4, 0), (25, 8, 0), (3, 1, 0), (5, 2, 0), (17, 8, 0), (25, 12, 0), (5, 2, 1), (17, 8, 1), (25, 12, 1), (25, 8, 1))
for name in (65, 44, 87):
    print(f"   {name}:", " | ".join("%d, %d%s: %.0f; %.0f; %.0f; %.0f; %.0f; %.2g" % (M, f, ", tags" * t, *(v / 1e3 for v in x[:4]), sum(x[:4]) / 1e3, x[4] / 8e9) for M, f, t in ROWS for x in [row(name, BY_SET[name], M, f, t)]))
check("control: on 65 the printed 108, 206, 272, 68, 69, 45 and 182 kB return", [round(sum(row(65, TODAY, *x)[:4]) / 1e3) for x in ((5, 2, 1), (17, 8, 1), (25, 12, 1), (17, 8, 0), (25, 12, 0), (25, 8, 0), (25, 8, 1))] == [108, 206, 272, 68, 69, 45, 182])

print("4. The noise: set, table, n, k, h0 | first part Chain(m; a), deviation | second part | draws. Then the factor over 2^67 attempts of 25 signers")
for name in (44, 65, 87):
    s, p, worst, holds, most = SETS[name], PARS[name], 0, True, [0, 0]
    for kind, n, scales in s["rows"]:
        for k in scales:
            for h in range(1, 25):
                v1, v2 = (float(TABLES[kind]["s"]) * (k * q / 2 ** n) ** 2 + s["ratio"] * s["w"] ** 2) / h, s["v2"] ** 2 / h
                a, b = fit(2 ** n * sqrt(v1)), fit(sqrt(v2))
                worst, holds, most = max(worst, p.nz * a[3] + p.nw * b[3]), holds and a[4] and b[4] and a[2] >= 2 ** n * sqrt(v1) and b[2] >= sqrt(v2), [max(most[0], a[0]), max(most[1], b[0])]
                if (name, k, h) in ((44, 88, 2), (44, 64, 9), (44, 40, 1), (87, 320, 2), (87, 320, 9), (87, 320, 1)) and (h == 1) == (name == 87 and kind == "long" or k == 40):
                    print(f"   {name}, {kind}, {n}, {k}, {h} | ({a[0]}; {a[1]:,}), {a[2] / 2 ** n:.1f} | ({b[0]}; {b[1]}), {b[2]:.1f} | {p.nz * (a[0] + 1) + p.nw * (b[0] + 1):,}")
    check(f"{name}: all chains meet the conditions of the lemma, with m up to {most[0]} and {most[1]}; one signer's noise costs 2^{log2(worst):.2f}, and all of it 2^{log2(worst * 25) + 67:.1f} nat", holds and worst < 2 ** -88.5)

print("5. Terms of the joined bound for each call, in bits: the engine's oracle; weights of Release; keys of wraps and locks; stored keys; private seeds at 2^68 attempts of 25. For each kit: guesses of blinds. For each batch: links")
for name in (65, 44, 87):
    z = BY_SET[name]
    fq, fp = float(q) ** -z.degree(q), float(P) ** -z.degree(P)
    print(f"   {name}, {z.name}: %.1f; %.1f; %.1f; %d; %.1f; %.1f; %.1f, and %.1f with own ties modulo 11" % (
        log2(14 * (2.0 ** -z.ell + 3 * 2.0 ** -z.ell_ring + fq + fp)), log2(2.0 ** -min(z.ell, z.ell_ring) + fq), log2(max(2.0 ** -min(z.ell, z.ell_ring), fq, fp)), -8 * z.key, 68 + log2(25) - 8 * z.fresh, log2(2 * 2.0 ** -z.ell + 2 * fp),
        log2(float(q) ** -z.sums(q) + (q + 1) * 2.0 ** (23 + z.numbers - z.ell)), log2(float(q) ** -z.sums(q) + (q + 1) * 2.0 ** (23 + z.numbers - z.ell) + 11.0 ** -z.sums(11))))
sys.exit(1 if bad else 0)
