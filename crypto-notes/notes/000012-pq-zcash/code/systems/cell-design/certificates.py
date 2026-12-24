"""Proximity certificates and round errors for the shapes of a registry (A.8), in exact rationals.

Usage: python3 certificates.py [SHAPE ...]. With no argument it takes every shape
that the prototype lists in its counts, in both hash modes.

The rounds and their errors are those of Theorem I in Appendix G of the
standard-parts design, which gathers Theorem A of the pinned prover and Theorem W
of the wide one. The number B of bad folds comes from a certificate (m, b, h), in
the form that Lean proves as CorrAgreeCount.bad_count. A pinned level needs none.
"""
import re
import sys
from fractions import Fraction as Fr
from math import comb, isqrt, log2
from pathlib import Path

q = 2**192


def bits(x):
    shift = x.denominator.bit_length() - x.numerator.bit_length()
    return shift - log2(x * Fr(2) ** shift)


def is_certificate(n, D, A, m, b, h):
    """The predicate CorrAgreeCount.Cert."""
    H = h + 1
    return (D * b <= m * A and b <= h and m <= h and
            3 * n * m * (m + 1) * H + n * m + 3 * (D * H + m * A) * b * (b + 1)
            < 6 * (b + 1) * m * A * H + D * b * (b + 1) * (2 * b + 1) + n * m**3)


def bad_count(n, D, A, b, h):
    return (h * ((A - D) * 2 * b + (n - D) * (1 + 4 * D * b)) + b * (n - D) * (A - D + 1)) // (A - D)


def search(n, D, A):
    """For each m from the least that can work, the largest b and the least h."""
    def room(m):
        b = (m * A - 1) // D
        return b, (b + 1) * m * A - D * b * (b + 1) // 2 - n * m * (m + 1) // 2
    hi = 1
    while room(hi)[1] <= 0:
        hi *= 2
    lo = hi // 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if room(mid)[1] > 0 else (mid, hi)
    found = []
    for percent in range(100, 260, 4):
        m = hi * percent // 100
        b, gap = room(m)
        if gap > 0:
            need = m * A * b * (b + 1) // 2 - D * b * (b + 1) * (2 * b + 1) // 6 - n * (m - 1) * m * (m + 1) // 6
            h = max(b, m, need // gap)
            found.append((bad_count(n, D, A, b, h), m, b, h))
    best = min(found)
    assert is_certificate(n, D, A, *best[1:])
    return best


def threshold(n, D, M):
    x = n * D * (2 * M + 1) ** 2
    r = isqrt(x - 1) + 1
    return -(-r // (2 * M))


def check_shape(v, levels, m, pin):
    """The conditions of G.1 that concern a shape with no region."""
    nb, rows, lanes, zk, ns, _, k = v[:7]
    J, k0 = len(levels) - 1, levels[0][0]
    assert 3 <= k0 <= 7 and max(6, k0 + 1) <= nb <= 19 and 1 <= lanes <= 2
    assert rows + 11 * zk < 128 and 2 <= k <= 2 ** m[J] and ns == 8 * zk
    for l, (kl, d, t, g) in enumerate(levels):
        assert (l == 0 or kl <= 5) and (k << (m[l] - m[J])) + 2 <= t << d < 2**28
        assert g <= (24 if zk else 28) and 4 <= d <= 24 and 2 <= t <= 1024
    if zk:
        assert k0 < 7 and rows >= 16 and levels[0][2] <= 64 and nb + lanes + k0 <= 22
    if pin:
        seeds, A, mm = (int(x) for x in pin.split(","))
        mp = max(m[J], (max(k + seeds - 1, k + (3 << mm) - 1) - 1).bit_length())
        assert J > 0 and A >= k + 3 * seeds - 2 and k % (1 << mm) == 0 and mm < m[J]
        assert mp <= m[J] + 1 and max(A, 2**mp) <= levels[J][2] << levels[J][1]
    if k0 == 7:
        cap = (k << (m[0] - m[J])) >> 1
        assert nb >= 12 and cap % 2048 == 0 and levels[0][2] << levels[0][1] <= 2**19
        assert 6 <= levels[0][1] <= 12 and rows == 106


def certify(text):
    head, _, pin = text.partition("@")[0].partition("/")
    v = [int(x) for x in head.split(",")]
    nb, lanes, zk, k = v[0], v[2], v[3], v[6]
    levels = [v[i:i + 4] for i in range(7, len(v), 4)]
    J = len(levels) - 1
    m = [nb + 8 - sum(x[0] for x in levels[:l + 1]) for l in range(J + 1)]
    check_shape(v, levels, m, pin)
    glue = (lanes + 2) << (nb + 2)
    first = max(2 ** (3 * (nb - 5)) + 2**13, glue) if levels[0][0] == 7 else glue
    front = max(first, 765, 2**31)          # the largest round before the folds, in units of L_0 / q
    chosen = []
    for l in range(J + 1 - bool(pin)):
        _, d, t, g = levels[l]
        n, D = t << d, (k << (m[l] - m[J])) - 1

        def option(M):
            A = threshold(n, D, M)
            L = n * (A - D) // (A * A - n * D)
            cert = search(n, D, A)
            worst = max(Fr(A - 1, n) ** t / 2**g, Fr(cert[0], q - 1) + Fr(2 * L, q),
                        Fr(front * L, q) if l == 0 else Fr(comb(L, 2) << m[l - 1], q))
            return worst, n, D, A, L, cert
        chosen.append(min(option(2**e) for e in range(2, 14)))
    L = [c[4] for c in chosen] + [1, 1]
    err = {"front": Fr(front * L[0], q), "sum rounds": Fr(2, q)}
    for l, (_, n, D, A, _, cert) in enumerate(chosen):
        t, g = levels[l][2:]
        err[f"fold {l}"] = Fr(cert[0], q - 1) + Fr(2 * L[l], q)
        err[f"Q({l})"] = (Fr(A - 1, n) ** t + Fr((t + 1) * L[l + 1], q)) / 2**g
        if l:
            err[f"zeta {l - 1}"] = Fr(comb(L[l], 2) << m[l - 1], q)
    if pin:
        seeds, A, mm = (int(x) for x in pin.split(","))
        kJ, d, t, g = levels[J]
        n, w = t << d, 3 << kJ
        err["seeds"] = Fr(w, 2**64) ** seeds * comb(n, k + 2 * seeds - 1) / comb(A - seeds, k + seeds - 1)
        err["pinned zeta"] = Fr(seeds - 1 + (k >> mm), q - 2**128)
        err[f"Q({J})"] = (Fr(max(A, k + (3 << mm) + seeds - 2) - 1, n) ** t + Fr(t, q)) / 2**g
    worst = max(err, key=err.get)
    ok = err[worst] <= Fr(1, 2**132)
    print(f"{text}: {bits(err[worst]):.2f} bits, at {worst}" + ("" if ok else "  BELOW 132"))
    print("  " + ", ".join(f"{name} {bits(e):.1f}" for name, e in err.items()))
    for l, (_, size, D, A, L, (B, *cert)) in enumerate(chosen):
        print(f"  level {l}: n {size}, D {D}, A {A}, list {L}, certificate {tuple(cert)}, B {B}")
    if pin:
        print(f"  at the Johnson bound, Q({J}) would give at most {levels[J][3] + levels[J][2] * log2(n / (k - 1)) / 2:.1f} bits")
    return ok


if sys.argv[1:]:
    groups = [("arguments", sys.argv[1:])]
else:
    folder = Path(__file__).parent / "../../shared/cell-prototype"
    groups = [(f.name, list(dict.fromkeys(re.findall(r"^(\d+(?:,\d+){10,}(?:/\d+,\d+,\d+)?)@?\d* ", f.read_text(), re.M))))
              for f in sorted(folder.glob("counts*.out"))]
if not groups or not all(shapes for _, shapes in groups):
    sys.exit("no shapes to certify")
good = True
for name, shapes in groups:
    print(f"== {name}")
    good &= all([certify(s) for s in shapes])
print("every round errs with probability at most 2^-132" if good else "some round errs with more than 2^-132")
sys.exit(not good)
