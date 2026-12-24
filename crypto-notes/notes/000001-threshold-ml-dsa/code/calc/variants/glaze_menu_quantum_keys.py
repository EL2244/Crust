"""The terms and bytes of proofs/glaze-menu-quantum-keys.md: key generation on small groups against quantum queries.

Run: python3 glaze_menu_quantum_keys.py   (a few seconds)
1. The count w of hidden fields in an input under root. Control: a walk over the groups inside a set of m parties finds a hidden
   field in each root and w fields at most, and each hidden seed has its dealer inside the set.
2. The small terms that the lemma gathers under R0^2 2^-245 and R0^2 2^-255, and the calls of a run. Control: the copies in a
   rest are those of Table 3 in specs/glaze-groups.md.
3. The terms of Lemma 1 in queries at 17 of 25, bare and padded, with the advantages at zero and at the price of searches for 32 bytes
   (4 u for a ciphertext, 4 u for an identity key, and three searches more where time shows the tries of the signer).
4. Bytes of the padded opening.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, log2, pi, sqrt
from random import Random

CLASSES = ((7, 10, 2), (7, 10, 3), (13, 19, 2), (13, 19, 3), (17, 25, 3), (17, 25, 4), (17, 25, 5))
D0 = 2.0 ** -512
failed = []
need = lambda ok, what: failed.extend([] if ok else [what])
w = lambda m, h: comb(m - 2, h - 2)
two = lambda e: Fraction(2) ** e

print("1. hidden fields in an input under root")
rnd = Random(1)
for t, n, h in CLASSES:
    m = n - t + 1
    dealer = {g: g[x % h] for x, g in enumerate(combinations(range(n), h))}
    for _ in range(5):
        hs = tuple(sorted(rnd.sample(range(n), m)))
        inside = list(combinations(hs, h))
        need(all(dealer[g] in hs for g in inside), "a dealer outside the set")
        counts = [sum(set(g) <= set(x) for x in inside) for z in range(2, h + 1) for g in combinations(hs, z)]
        need(min(counts) >= 1 and max(counts) == w(m, h), "count of fields")
    print(f"{t} of {n}, h = {h}: w = {w(m, h)}, hidden seeds of a name {m} + {comb(m, h)}, seeds in the root of a pair {comb(n - 2, h - 2)}")

print("2. small terms, over R0^2, at R0 = 1, where the ratio is largest; calls of a run that keeps no copy or root")
for t, n, h in CLASSES:
    m = n - t + 1
    first = {"equal ciphertexts": m * (m - 1) ** 2 * two(-257), "equal seeds in a list": (m * m + comb(m, h)) * two(-257),
             "guessed tags at (G2), (G4), (G6)": (n - 1 + 2 * (m - 1)) * m * two(-256), "the own seed is zero": m * two(-256),
             "tests of (G1)": 3 * m * two(-512), "equal coins": m * two(-512), "equal roots or secrets in a list": (2 ** m * m * m + m) * two(-512)}
    need(sum(first.values()) < two(-245), "first sum")
    kappa = lambda z: 1 if z <= h else h // gcd(z, h)
    copies = sum(comb(n - 1 if z <= min(h, 3) else n - t, z - 1) * kappa(z) for z in range(1, m + 1))
    need(t != 17 or copies == {3: 844, 4: 873, 5: 892}[h], "copies in a rest")
    sums = (n - 1) * (m - 1) + 1
    calls = 2 * ((comb(n - 1, t - 1) + 1) * copies + 2 * (2 + 2 * sums + 4 * copies)) + 2 ** 20
    need(calls < 2 ** 31, "calls")
    print(f"{t} of {n}, h = {h}: " + ", ".join(f"{name} {log2(x):.1f}" for name, x in first.items()) + f"; sum {log2(sum(first.values())):.1f}, under -245; calls 2^{log2(calls):.1f}")
need(two(-257) + two(-513) < two(-255), "second sum")
need(16 * two(1023 - 2048) < two(-1000), "second values")

T, N = 17, 25
M, K = N - T + 1, T - 1


def terms(q, d, n, r0, h, padded, priced, r=None):
    r = r0 if r is None else r
    s, dq = q + n, d * q
    u = dq * 2.0 ** -256
    sr = lambda e: (sqrt(n * e) + 2 * sqrt(dq * e)) ** 2
    seed = 2 * (2 * sqrt(dq * M * r0 * D0) + sqrt((n + M * r0) * M * r0 * D0)) ** 2
    col = 4 * (2 * sqrt(2 * dq) + sqrt(n)) ** 2 * (s * D0)
    hid = (1 + (M + w(M, h)) * r0) * sr(2.0 ** -256) + sr(M * r0 * D0)
    adv = r0 * M * (M - 1) * 4 * u + M * priced * u if priced else 0
    e0 = seed + col + hid + adv + r0 ** 2 * 2.0 ** -245
    op = M * r0 * D0 if padded else 2.0 ** -256
    x_op, x_sr = 2 * sqrt(dq * op), 2 * pi * sqrt(6 * K * s * D0) * (2 * K * sqrt(dq) + K * n)
    e1 = n * op + sr(r0 * D0) + r0 ** 2 * 2.0 ** -255
    x_rho, x_g = sqrt(s * 2.0 ** -256), sqrt(s) * 2.0 ** -283.5
    x_ext = 0 if padded else 8 * s * sqrt(K * D0)
    bind = 0 if padded else (pi * sqrt(2 * dq) + 2 * sqrt(2) * n) ** 2 * ((s + K) * D0)
    y = (sqrt(N ** 3 * 2.0 ** -256 + x_rho ** 2 + bind) + x_rho + x_g + x_ext) ** 2
    return dict(u=u, hid=hid, col=col, seed=seed, op=x_op ** 2, sr=x_sr ** 2, rho=x_rho ** 2, g=x_g ** 2, ext=x_ext ** 2, bind=bind,
                all=e0 + (sqrt(e1 + r * y) + x_op + x_sr) ** 2)


def void(d, n, r0, h, padded, priced):
    lo, hi = log2(d), 250.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if terms(2.0 ** mid, d, n, r0, h, padded, priced)["all"] < 1 else (lo, mid)
    return lo


up = lambda x: -(-round(log2(x) * 1000) // 100) / 10
down = lambda x: (round(x * 1000) // 100) / 10
print("3. log2 of the terms at Q = 2^128, n = 2^104; sums rounded up, void points down")
for h in (5, 4, 3):
    for e in (32, 64, 96):
        b, p = (terms(2.0 ** 128, 2.0 ** e, 2.0 ** 104, 1, h, x, False) for x in (False, True))
        line = " ".join(f"{x} {log2(b[x]):.1f}" for x in ("hid", "op", "sr", "rho", "g", "ext", "bind", "col", "seed"))
        print(f"h = {h}, D = 2^{e}: {line}; padded op {log2(p['op']):.1f}")
        for r0 in (1, 2 ** 10, 2 ** 20):
            cells = []
            for priced in (0, 4):
                for padded in (False, True):
                    a = terms(2.0 ** 128, 2.0 ** e, 2.0 ** 104, r0, h, padded, priced)
                    cells.append(f"{up(a['all'])} ({a['all'] / a['u'] / r0:.0f} u R0), void {down(void(2.0 ** e, 2.0 ** 104, r0, h, padded, priced))}")
            print(f"  R0 = 2^{log2(r0):.0f}: bare {cells[0]}; padded {cells[1]}; priced: bare {cells[2]}; padded {cells[3]}")
search = log2(comb(256, 49)) + 49
total = lambda h, r0, priced: log2(terms(2.0 ** 128, 2.0 ** 64, 2.0 ** 104, r0, h, False, priced)["all"])
print(f"challenges of ML-DSA-65: 2^{search:.1f}, of ML-DSA-87: 2^{log2(comb(256, 60)) + 60:.1f}")
cut = lambda x: int(x * 100) / 100
for h in (5, 4, 3):
    for each, name in ((0, "no price"), (4, "an identity key at 4 u"), (16, "at 16 u, with traces")):
        print(f"h = {h}, D = 2^64, bare, {name}: room under DQ over the first count at R0 = 2^20 {cut(192 - search - total(h, 2 ** 20, each)):.2f} bits, rounded down;"
              f" rise {total(h, 1, each) - total(h, 1, 0):.2f} bits at R0 = 1 and {total(h, 2 ** 20, each) - total(h, 2 ** 20, 0):.2f} at 2^20")
print("4. bytes of rounds 3 and 4 for the opening on ML-DSA-87, sent; received")
bare, pad = 64 + 736 * 8 + 32, 64 + 736 * 8 + 64
print(f"bare {bare}; {N * bare}, padded {pad}; {N * pad}, more {pad - bare}; {N * (pad - bare)}, kept until round 5 {N * 736 * 8}")
print("FAIL " + ", ".join(failed) if failed else "all checks hold")
