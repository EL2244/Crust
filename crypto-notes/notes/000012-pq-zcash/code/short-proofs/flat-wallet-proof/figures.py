#!/usr/bin/env python3
# figures.py : the computed figures of the page, other than the errors of Theorem 1 (those are read from */certify.out)
from math import ceil, comb, log2, sqrt
import os, subprocess, sys, tempfile
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
E = lambda x: 2.0**x
p = E(-256)
APPENDIX_A = {  # the rows of Appendix A, by folder
    "one-tree": "test-28132 value-34588 signature-33600 value-37732 signature-36468",
    "dials": "value-32437 signature-30181 value-34965 signature-32417",
    "three-trees": "value-30518 signature-29634 value-31990 signature-30990 joined-33906 joined-36190 product-33562",
}
CALL_BITS = dict(test=11, value=12, signature=12, joined=13, product=13)  # N


class Table:
    """q positions among n points; m trees of depth d and a cap D on siblings, or strata (D = 0)."""

    def __init__(s, q, tx, d, a, g):
        s.q, s.d, s.a, s.g, s.D = q, d, a, g, tx >> 5
        s.m = tx & 31 if s.D else q
        s.j2 = 0 if s.D else tx
        s.n = (s.m + s.j2) << d
        s.H = d + (s.m - 1).bit_length()

    def position_bits(s, a):
        """-log2 of the error of the positions, grinding included, if soundness needs agreement a."""
        return s.g + (s.q * s.H if s.D else s.q * (log2(s.q) + s.d) + s.j2) - s.q * log2(a - 1)

    def search_bits(s):
        """Grinding, counting the fields that V refuses."""
        return s.g + s.q * (s.H - log2(s.n))

    def cap_bits(s, low):
        """-log2 Pr[positions differ above bit low, and their paths need at most D digests]."""
        L = s.D + 2
        shift = lambda f: np.concatenate(([0.0], f[:-1]))
        unit = lambda e: np.eye(1, L, e)[0]
        f = [unit(0), unit(low)] + [np.zeros(L)] * (s.q - 1)  # f[k]: siblings in a subtree that holds k positions
        for _ in range(low, s.d):
            f = [f[0]] + [2 * shift(f[k]) / 2**k
                          + sum((comb(k, j) / 2**k * np.convolve(f[j], f[k - j])[:L] for j in range(1, k)), np.zeros(L))
                          for k in range(1, s.q + 1)]
        f[0] = unit(1)  # a tree with no position sends its root
        t = [unit(0)] + [np.zeros(L)] * s.q
        for _ in range(s.m):
            t = [sum(comb(k, j) * np.convolve(t[k - j], f[j])[:L] for j in range(k + 1)) for k in range(s.q + 1)]
        return -log2(t[s.q][:s.D + 1].sum() / s.m**s.q)


class Shape:
    def __init__(s, folder, line, cert):
        s.name, text, w = line.split()
        v = list(map(int, text.split(":")[0].split(",")))
        s.kind, s.w, s.bytes = folder, int(w), int(s.name.split("-")[1])
        s.N = CALL_BITS[s.name.split("-")[0]]
        s.J, s.l, s.kappa, s.gg, s.nu = v[0], v[4], 1 << v[8], v[9], v[12]
        s.t = Table(v[1], v[2], v[3], v[5], v[6])
        s.three = folder == "three-trees"
        q = s.t.q
        s.k = 4 * s.kappa * s.J + (4 * ceil(q / 4) if s.three else q) + 1
        s.cb = ceil(log2(2 * s.kappa * s.J))
        s.lines = 6 if folder == "one-tree" and s.name.startswith("test") else 7  # H rounds on the lines of step 3
        s.np = 9 + 2 * s.lines + 4 * (2 * s.N + 23) + 2 * s.cb
        s.cert = dict(zip(cert[2::2], map(float, cert[3::2])))
        if s.three:
            s.J2, s.kappa2, s.lA, s.lB, s.merged, s.nx = v[15], 1 << v[16], v[20], v[21], v[24], v[25]
            s.t2 = Table(v[17], v[18], v[19], v[22], v[23])
            G = s.kappa2 * s.J2
            s.k2, s.wA, s.wB = 4 * G, ceil(s.l / G), ceil((s.k // 4 + s.merged * s.kappa) / G)
            s.gz = 4 + ceil(log2((8 * s.J + 4 * s.kappa + 5) * 5 // 3))

    def parts(s):
        """Bytes of the encoded proof, by the formulas of sections 4.1 and 4.3."""
        t = s.t
        if not s.three:
            return dict(columns=t.q * (4 * s.w - 4 + 16 * s.nu) + 16 * (s.nu + 3), paths=32 * (t.q * t.d + t.j2), rounds=16 * s.np,
                        answers=16 * s.l, rows=16 * (s.kappa - 1) + 4 * (8 * s.J + s.k - 5), other=68)
        u = s.t2
        total = (74 + 16 * (s.nu + 4 + s.lA + s.lB + s.np + s.kappa2) + 4 * (8 * s.J + 8 * s.J2 + 2 * s.k2 - 3)
                 + t.q * (4 * s.w + 16 * s.nu) + u.q * (4 * (s.wA + s.wB) - 8) + 32 * t.D + 64 * u.D
                 + 2 * (s.gz > 14) + 8 * (s.nx - 4))
        r = dict(columns=t.q * (4 * s.w + 16 * s.nu) + 16 * (s.nu + 3) + u.q * (4 * (s.wA + s.wB) - 8), paths=32 * t.D + 64 * u.D,
                 rounds=16 * (s.np + 2), answers=16 * (s.lA + s.lB),
                 rows=4 * (8 * s.J - 4) + 4 * (8 * s.J2 - 5) + 16 * (s.kappa2 - 1) + 8 * (s.k2 - 1))
        return dict(r, other=total - sum(r.values()))

    def marks(s):
        """The marked rounds: lists of j, before the helper messages and among them."""
        m = [10] * ((s.N + 7) // 8 + 1) + [4] + ([2] * (s.N + 10) + [4]) * 4 + [2] * (s.lines + s.cb) + [1] * 7
        m += [1, 1, 8 * s.J2 + 1] if s.three else [8 * s.J + 3]
        return m, [s.t.q] + [6] * (4 + (s.w > 256))

    def round_sum(s):
        a, b = s.marks()
        other = ("pin", "gam", "q", "A", "B", "gam2", "q2") if s.three else ("sample", "projection", "last")
        return len(a + b) + len(other), sum(j / E(128 + ground(j)) for j in a + b) + sum(E(-s.cert[x]) for x in other)

    def prover_calls(s):
        """Mean Keccak calls of one attempt: columns, salts, trees and grinding."""
        a, b = s.marks()
        c = s.t.n * (blocks(s.w) + 2.5) + sum(E(ground(j)) for j in a + b) + E(s.gg)
        for t, low in [(s.t, log2(s.kappa))] + ([(s.t2, 0)] if s.three else []):
            c += E(t.search_bits() + t.cap_bits(int(low)) if t.D else t.g)
        if s.three:
            c += s.t2.n * (blocks(s.wA) + blocks(s.wB) + 2) + E(s.gz)
        return c

    def decoder_calls(s):
        """Mean Keccak calls to expand and check a one-tree proof: V's calls and the search for omitted nonce bits."""
        t, nb = s.t, lambda words: max(1, ceil(words / 16))
        a, b = s.marks()
        calls = (nb(20 + 4 * t.q) + ceil(4 * s.l / 20) + nb(2 * s.l) - 1 + 4 + len(a + b) + nb(4 * s.J) - 1 + nb(2 * s.kappa - 2)
                 + ceil(2 * (s.l + s.kappa) / 20) + nb(s.k // 2) + t.q * (blocks(s.w) + t.d + 1) + t.j2 + nb(2 * t.q) - 1)
        search = lambda g: E(g) - 1 if g < 9 else (E(g - 3 if g < 15 else max(0, g - 18)) - 1) / 2
        return calls, (calls + sum(search(ground(j)) for j in a) + search(s.gg) + search(t.g)
                       + sum(E(ground(j)) for j in b) + nb(2 * t.q) - 1)

    def extractor_products(s):
        """Products in K, as in common/extractor.h: testing every column, then finding the fraction."""
        tables = [(s.t, s.k + (4 * s.kappa * s.merged if s.three else 0), s.w, s.l, s.kappa, 1)]
        tables += [(s.t2, s.k2, s.wA + s.wB, s.lA + s.lB, s.kappa2, 2)] if s.three else []
        columns = algebra = 0
        for t, k, w, l, kappa, rows in tables:
            m, claims = t.a - k + 1, l + kappa
            columns += rows * t.n * (l * (ceil(w / 4) + 5) + w * (kappa + 1) + k)
            algebra += t.a * w * claims + claims * m * t.a + 4 * claims * m * m + (w + 3) * t.a * t.a
        return columns, algebra


ground = lambda j: 4 + ceil(log2(j))
blocks = lambda w: 1 + max(0, ceil((ceil(w / 8) * 4 - 20) / 16))  # hash calls for a column of w symbols


def shapes():
    for folder, names in APPENDIX_A.items():
        rows = {x.split()[0]: x for x in open(f"{HERE}/{folder}/shapes.txt")}
        cert = {x.split()[0]: x.split() for x in open(f"{HERE}/{folder}/certify.out")}
        yield from (Shape(folder, rows[n], cert[n]) for n in names.split())


def root(f, lo, hi):
    """log2 of the argument at which an increasing f reaches 1."""
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(E(mid)) < 1 else (lo, mid)
    return lo


def tower_terms(T, C, n_acc, eps, nu=E(-264), k=1):
    """delta_0, delta_1, delta_2, gamma' and Phi' of Theorem 1 of the short tower; k shapes share the tags."""
    eta, v = k * (T + C) * p, k * n_acc * p
    d0 = sqrt(32 * nu) * min(T + C, T + sqrt((T + 1) * C))
    d1 = 4 * T * sqrt(eta) + 4.3 * sqrt((T + 1) * C * eta)
    d2 = 4 * T * sqrt(v) + 2.9 * sqrt((T + 1) * C * v)
    g = 1 + 2 * (d0 + d1 + sqrt(eta)) + 4 * d2 + 4 * sqrt(v)
    return d0, d1, d2, g, d0 + d1 + g * (2 * T + sqrt(C)) * sqrt(k * eps)


def collision(T, C, p0=p):
    """Lemma 3C of the quantum tower theorem, with no targets and depth T."""
    e = sqrt(C * (T + C) * p0)
    u = min(2 / 3 * sqrt(6 * p0) * ((T + C)**1.5 - C**1.5), sqrt(12 * T * T * (T + C) * p0))
    return (u + 2.06 * sqrt(e * u) + 4.74 * e)**2


def hiding(T, C, N, n, nu=5):
    """Terms of Corollary 16(b): salts, seed (Theorem 14(a) of the hiding analysis), programmed point of mass 2^-256 (14(c) there)."""
    seed = 2 * T * sqrt(N * p) + (C + N) * N * p
    point = 8 * T * sqrt(N * p) + 5 * (T + C + 2 * N) * N * p + N * E(-264)
    return sqrt(2 * N * n * E(256 - 128 * nu)), seed, point


if __name__ == "__main__":
    S = list(shapes())
    span = lambda f, L=S, r=1: "%.*f to %.*f" % (r, min(map(f, L)), r, max(map(f, L)))
    x = S[0]
    a = sqrt(x.t.n * x.k)
    print("Section 1, test circuit")
    with tempfile.TemporaryDirectory() as tmp:  # the circuit that timing.py makes; word 2 of its header counts the calls
        subprocess.run([sys.executable, HERE + "/../../shared/flat-proof/sample_circuit.py", "380", "9", "0", "1", tmp + "/c", tmp + "/w"],
                       env=dict(os.environ, WIDE="1"), check=True)
        print(f"  calls {np.fromfile(tmp + '/c', np.uint64, 3)[2]}, rows {x.w}, k {x.k}, n {x.t.n}")
    for name, agree in ("Johnson", a), ("ours", x.t.a):
        b = log2(x.t.n / agree)
        print(f"  {name}: a {agree:.0f}, bits a column {b:.1f}, columns for 132 bits with {x.t.g} ground {ceil((132 - x.t.g) / b)}")
    print("  log2 rate of the first table:", span(lambda s: log2(s.k / s.t.n)), "; answers", span(lambda s: s.l, r=0), "; columns", span(lambda s: s.t.q, r=0))

    print("\nBytes by the formulas of sections 4.1 and 4.3 (columns paths rounds answers rows other = total, name)")
    for s in S:
        if s.kind != "dials":
            r = s.parts()
            print(" ", *r.values(), "=", sum(r.values()), s.name, "ok" if sum(r.values()) == s.bytes else "DIFFERS")
    print("  test row of", x.name, 4 * (x.k - 1), "; answers and test row", 16 * x.l + 4 * (x.k - 1))
    y = next(s for s in S if s.name == "value-30518")
    u = y.t2
    print("  value-30518: sending y and z", 16 * y.l + 4 * (y.k - 1), "; second table",
          16 * (y.lA + y.lB + 2 + y.kappa2 - 1) + 4 * (8 * y.J2 - 5) + 8 * (y.k2 - 1) + u.q * (4 * (y.wA + y.wB) - 8) + 64 * u.D)

    print("\nPer shape: rounds, -log2 of their summed errors; bits of the positions, at the Johnson bound; log2 prover calls; salts MB; log2 bits of the first table")
    for s in S:
        n, e = s.round_sum()
        john = [t.position_bits(sqrt(t.n * k) + 1) for t, k in [(s.t, s.k)] + ([(s.t2, s.k2)] if s.three else [])]
        s.john, s.sum = john, -log2(e)
        print(f"  {s.name:16} {n} {s.sum:.2f}; {s.t.position_bits(s.t.a):.2f},", *("%.1f" % j for j in john),
              f"; {log2(s.prover_calls()):.1f}; {16 * s.nu * s.t.n / 1e6:.1f}; {log2(s.t.n * (32 * s.w + 128 * s.nu)):.1f}")
    print("  summed errors", span(lambda s: s.sum), "; Johnson, first tables", span(lambda s: s.john[0]),
          ", second", span(lambda s: s.john[1], [s for s in S if s.three]))

    print("\nUniform positions: bits ground with refused fields, further bits for the cap (first table; second table)")
    G, C = [], []
    for s in S:
        if s.t.D:
            z = [(t.search_bits(), t.cap_bits(low)) for t, low in [(s.t, int(log2(s.kappa)))] + ([(s.t2, 0)] if s.three else [])]
            G += [g for g, _ in z]
            C += [c for _, c in z]
            print(f"  {s.name:16}", "; ".join("%.1f %.1f" % t for t in z))
    print("  ground %.1f to %.1f, caps %.1f to %.1f" % (min(G), max(G), min(C), max(C)))

    one = [s for s in S if s.kind == "one-tree"]
    print("\nOne tree: V's calls, mean calls to decode and check")
    for s in one:
        print(f"  {s.name:16} %d %.0f" % s.decoder_calls())
    rate = E(50) / (50 * 365.25 * 86400)
    print(f"  2^50 calls over 50 years: {rate:.0f} a second; checks a second at 653 to 670 calls {rate / 670:.0f} to {rate / 653:.0f},",
          "of one-tree proofs", span(lambda s: rate / s.decoder_calls()[1], one, 0))

    print("\nAborts, -log2")
    print("  last test of Good", span(lambda s: 32 - log2(s.t.q), [s for s in S if not s.three]),
          "; three trees", span(lambda s: 32 - log2(s.t2.q), [s for s in S if s.three]),
          "; caps", span(lambda s: 32 * log2(np.e) - log2(s.round_sum()[0])),
          "; gcd %.1f" % -log2(E(-96) * (1 + E(-32)) + E(-128)), "; subfield", span(lambda s: 64 - log2(s.l + 1)))

    eps = E(-132) * (1 + E(-18))
    print("\nTheorem 14")
    for k in 1, 2:
        cl = root(lambda C: k * (C * eps + C * C * p / 2) + C * E(-264) + E(-128), 1, 140)
        def b(T):
            d0, _, d2, _, phi = tower_terms(T, E(80), E(40), eps, k=k)
            return 2 * d0 + 2 * d2 + sqrt(phi**2 + E(2 * 30 - 257) + E(-128))
        print(f"  {k} shape(s) on the tags: (a) reaches 1 at 2^{cl:.3f} calls, (b) at 2^{root(b, 1, 90):.4f} queries")
    d0, d1, d2, g, phi = tower_terms(E(65), E(80), E(40), eps)
    print(f"  C = 2^80, T = 2^65: delta_0 2^{log2(d0):.2f}, 2 delta_2 2^{log2(2 * d2):.2f}, delta_0 + delta_1 2^{log2(d0 + d1):.2f},",
          f"gamma' sqrt(eps) 2^66 = {g * sqrt(eps) * E(66):.6f}")

    print("\nThe extractor, log2 products in K: testing the columns", span(lambda s: log2(s.extractor_products()[0])),
          "; linear algebra", span(lambda s: log2(s.extractor_products()[1])), "; total", span(lambda s: log2(sum(s.extractor_products()))))

    n = max(s.t.n for s in S)
    print("\nCorollary 16, N_p = 2^40, T = 2^64")
    print("  (a) 2^%.2f; salts" % log2(hiding(1, 1, E(40), n)[0]), span(lambda s: 16 * s.nu * s.t.n / 1e6, r=0), "MB")
    for c in 80, 107, 128, 170:
        h = hiding(E(64), E(c), E(40), n)
        print(f"  C = 2^{c}: seed 2^{log2(h[1]):.2f}, programmed point 2^{log2(h[2]):.2f}, sum 2^{log2(sum(h)):.2f}")
    digest = E(40) * max(s.w * s.kappa * s.J / 8 for s in S)  # the provers' own calls for the digest of the slots
    for c in 80, 84, 90:
        col = collision(E(64), E(c) + digest)
        print(f"  C = 2^{c}, a hidden word repeats: collision 2^{log2(col):.2f}, sum 2^{log2(col + sum(hiding(E(64), E(c), E(40), n))):.2f}")
