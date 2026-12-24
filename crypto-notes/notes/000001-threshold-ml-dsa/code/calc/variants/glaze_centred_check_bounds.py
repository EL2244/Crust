#!/usr/bin/env python3
"""Run: python3 glaze_centred_check_bounds.py   (needs numpy and mpmath; some seconds)

The constants in the proof of Lemma N6 (b) and (c) of proofs/glaze-centred.md, on the 50 rows of specs/glaze-centred.md
and the 31 rows of Tables 1 and 3 of specs/glaze.md. Each line gives the worst value over the rows beside the figure that
the proof or the lemma prints. The control takes a row with twice the largest B, and names the bounds that it breaks.
"""
import re
import sys
from importlib import import_module
from math import lcm
from pathlib import Path

import mpmath as mp

NOTE = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(NOTE / "specs/reference"))
C = import_module("glaze_centred")
mp.mp.dps = 80
U, LG = mp.mpf(2) ** -64, lambda x: mp.log(x, 2)
COSINE = max(abs(c - mp.cos(mp.pi * i / 256) * 2**48) for i, c in enumerate(C.COS))
# A name, the figure of the proof, and whether the figure is a power of two.
FIGURES = [("2 half_B2 off 2^64 B^2", 1.7, False), ("errors of step 2, in units", 2870, False), ("|G_0| + 2 sum |G_t|", 57.2, True),
           ("error of a cosine", 1.67, False), ("error of at(G)", -53.2, True), ("inv off its real value", 2, False),
           ("omega^2", 0.096, False), ("error under the root", -53.05, True), ("S", 20.6, True), ("error of target", -23.4, True),
           ("error of at(kappa)", -30.7, True), ("both errors", -23, True), ("square of an entry at D = 2,642", 42, True),
           ("scale D", 2642, False), ("sum of products in step 1", 53, True), ("denominator", 8.3, True), ("G_0", 53.1, True),
           ("largest value of step 2", 114.1, True), ("largest value of step 3", 123.3, True), ("largest value of steps 4 to 6", 126, True)]


def rows():
    """Each row as (format, T, N, T', bits, dev1, dev2, dev0, B in ten-thousandths)."""
    out = [(r[1], *r[4:10], r[10] or r[9], r[11]) for r in C.TABLES.values()]
    for line in (NOTE / "specs/glaze.md").read_text().splitlines():
        line = re.sub(r"(?<=\d),(?=\d{3})", "", line)
        if m := re.fullmatch(r"\| (\d+) of (\d+) \| (\d+) \| (\d+) \| (\d+) \| \d+ \| \d+ \| \d+ \|", line):
            t, n, dev1, dev2, b = map(int, m.groups())
            out.append((65, t, n, t, 10, dev1, dev2, dev2, 10 * b))
        if m := re.fullmatch(r"\| (\d\d), [^|]*\| (\d+) of (\d+) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \| \d+ \| \d+ \| \d+ \|", line):
            form, t, n, signers, dev1, dev2, b = map(int, m.groups())
            out.append((form, t, n, signers, 11, dev1, dev2, dev2, b))
    return out


def values(form, t, n, signers, bits, dev1, dev2, dev0, big_b):
    k, l, tau, _, _, _, spread, smooth = C.FM[form]
    v1, v2, v0 = map(C.less, C.variances((form, signers, dev1, dev2, dev0, big_b, 0, 0, 0, bits)))
    m0 = (702 * big_b + 99999) // 100000
    s = 9**6 * 6 * 2**128 // (m0 * C.L2)
    b = C.fmul(s, big_b * 2**64 // 10000) >> 64
    half = C.fmul(b * 2**128 // s, b * 2**128 // s) // 2
    real_s = 9**6 * 6 / (m0 * mp.log(2))
    off = abs(2 * half - (b / real_s) ** 2 * 2**64)
    om = max(1200**2 * v2[1] * 2**64 // v2[0], 32 * smooth**2 * v1[1] * 2**64 // v1[0])
    inv, reserve = 2**128 // (2**64 - om), max(mp.mpf(1200**2) * v2[1] / v2[0], mp.mpf(32 * smooth**2) * v1[1] / v1[0])
    inv_off = abs(inv - 2**64 / (1 - reserve))
    # Past (K4): tau G_0 + spread isqrt / 100 <= room, and 2 sum |G_t| <= sqrt(254) (isqrt + 1).
    room = 2 * half - 2**72 // 10**6 - 2**12
    top = max(mp.mpf(room) / tau, mp.sqrt(254) * 100 * room / spread) + mp.sqrt(254)
    at_g = (765 + top * COSINE / 2**48) * U
    under = (at_g + U) * inv * U + (top * U + at_g) * inv_off * U + U / 2
    root = mp.sqrt((top * U + at_g) * inv * U + U)
    target = real_s * (2**9 * under + U) + root * (abs(s * U - real_s) + mp.mpf(2) ** -44) + mp.mpf(2) ** -32
    at_kappa = 254 * 364 * COSINE / 2**48
    g0, widest = mp.mpf(room) / tau, max(mp.mpf(v[0]) / v[1] for v in (v1, v0, v2))
    most = real_s * root
    later = max(128 * most * 2**80 + 2**86, (most + 1 + 2 * 127 * 364) * 2**49, spread**2 * 256 * (29524**2 + 254 * 364**2) ** 2, (100 * b * b) ** 2)
    return [off, 3 * tau + mp.mpf(spread) / 100 * (1 + 3 * mp.sqrt(254)) + 1 + off, top, COSINE, at_g, inv_off, reserve, under, real_s,
            target, at_kappa, target + at_kappa, widest * 2642**2 * (g0 + 1) * U, lcm(*range(1, n - t + 2)), max(l, k - 1) * 256 * 2**42,
            max(v1[1], v0[1], v2[1]), g0, 254 * g0**2, max((s >> 20) * root * 2**64, (top + 1) * inv, top * 2**48), later]


def report(table):
    worst = [max(column) for column in zip(*(values(*row) for row in table))]
    return [(name, LG(v) if power else v, figure, power) for (name, figure, power), v in zip(FIGURES, worst)]


if __name__ == "__main__":
    table = rows()
    print(f"{len(table)} rows")
    for name, v, figure, power in report(table):
        base = "2^" if power else ""
        print(f"{name:34} {base + mp.nstr(v, 5):10} against {base}{figure}: {'holds' if v <= figure else 'OVER'}")
    widest = max(table, key=lambda row: row[-1])
    broken = [name for name, v, figure, _ in report([(*widest[:-1], 2 * widest[-1])]) if v > figure]
    print("control, twice the largest B: " + (f"{len(broken)} bounds fail ({', '.join(broken)})" if broken else "NOT SEEN"))
