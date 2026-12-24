"""Cells of Table 2 in security/ladder.md for keys that sum local pieces and for short-lived keys.

Run: python3 ladder-rows-local.py
Each line evaluates the theorem that it names at the counts of the row, or reads a stored output. Factors and core losses
(at an advantage of 2^-128) are in bits, and residual terms are base-2 logarithms at 2^128 classical hash queries, with all
advantages zero. ladder-rows.py has the other core losses and residual terms of Rime and Glaze.
Terms under 2^-300 are left out.
"""
import re
import sys
from math import comb, log2
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
q, Q = 8380417, 2.0**128
two = lambda x: 2.0**x
read = lambda name, pattern: [float(x) for x in re.findall(pattern, (CALC / name).read_text(), re.M)]
span = lambda xs, places=2: f"{min(xs):.{places}f} to {max(xs):.{places}f}"
show = lambda row, source, *cells: print(f"{row} | {source} | " + "; ".join(f"{what} {x if isinstance(x, str) else format(x, '.2f')}" for what, x in cells))


def rime_rest(n, runs=two(24), offers=two(92), commits=two(68), secret=256):
    """Table 3 of proofs/rime.md with nobody corrupt, where the terms are largest, and as many keys as runs."""
    once = offers**2 * two(-385) + 3 * Q * Q * two(-513) + (runs**2 + n * Q + (n + 0.01) * Q * runs) * two(-secret)
    return once + runs * (Q * two(-secret) + two(-219) + commits * Q * two(-384))


show("Rime", "proofs/rime.md, Theorem 1 and Table 3, 5 parties, 2^24 runs and keys", ("ML-KEM", log2(two(24) * 4)), ("PRF", log2(two(24) * (comb(6, 2) + 1))),
     ("residual", log2(rime_rest(5))), ("rime/constants.out has", span(read("rime/constants.out", r"^  \d of \d: .*zero advantage 2\^(-[\d.]+)"), 1)))

show("Glaze", "proofs/glaze.md, Lemma C, 2^64 runs, at the 7 holders of a piece on 13 of 19 and 14 of 20, the most in Table 3", ("module-LWE", log2(2 * (19 - 13 + 1) * two(64))), ("ring-LWE", log2(5 * two(64))),
     ("variants/glaze_z.out: 2^15 rounds of the pick fail", read("variants/glaze_z.out", r"2\^15 rounds of the pick loop fail: 2\^(-[\d.]+)")[0]),
     ("2^18 on no sample", read("variants/glaze_z.out", r"2\^18 rounds of the pick loop fail with chance 2\^(-[\d.]+)")[0]),
     ("32 or more heavy draws", read("variants/glaze_z.out", r"32 or more heavy draws .*?: 2\^(-[\d.]+)")[0]),
     ("2^20 rounds of one fail", read("variants/glaze_z.out", r"2\^20 rounds at 2\^-12 fail with chance 2\^(-[\d.]+)")[0]))

free = two(-219) + two(64) * 17 * two(-159) + two(64 - 240) + two(72) * 8 * two(-169.9) + two(72 - 350)
calls = two(-255) + two(-256) + two(-254.9) + two(-252) + two(-251.8)  # Lemma K (once, run), the run, the engine, the checks
show("Pingo", "proofs/pingo.md, the theorem, at 17 of 25, with Lemma K of proofs/pingo-keys.md",
     ("core at 2^-192 in variants/pingo_terms.out", span(read("variants/pingo_terms.out", r"^   \w+ \d+ \d+ \d+ \|.*; ([\d.]+) \| [\d.]+$"))),
     ("residual with no call", log2(free)), ("for each call", log2(calls)))

K = read("short-keys/nilas_proof.out", r"K < 1.004: ([\d.]+)")[0]
U, L, T = two(40), two(13), 128
nilas = Q * Q * two(-513) + U * Q * (L + 1) * two(-384) * (1 + (T + 1) * two(-128))
show("Nilas", "proofs/nilas.md, Theorem A, U = 2^40, L = 2^13",
     ("core at K = 1.004", f"{log2(1.004):.4f}"), ("at the K of short-keys/nilas_proof.out", f"{log2(K):.4f}"), ("residual", log2(nilas)))

N, F, U, LOTS = 25, 8, two(20), two(15)  # 2^15 lots of a dealer and 2^64 requests, which move no digit
J = N * U
# The terms of Theorem R in proofs/range-keys.md, on which Freshet's theorem builds, at 25 parties and U = 2^20
ranged = (F + 3) * Q * Q * two(-512) + J * N * two(-174) + (3 * Q + N * two(64)) * two(-256) + U * 2 * N * LOTS * Q * float(q)**-17
lock = Q * (two(-206.9) + two(-241) + two(-269)) + Q * Q * two(-414)
show("Freshet", "proofs/freshet.md, Theorem 1 and the margin after it, L = 1,024", ("ML-KEM", log2(J * N)),
     ("residual", log2(ranged + lock + U * (two(-168) + 1024 * Q * two(-383) + 1.004 * two(-219)))),
     ("f + 1 attempts at 25 and 128 parties", ", ".join(f"{log2((n - 1) // 3 + 1):.2f}" for n in (25, 128))))

checks = [("Rime's residual term meets rime/constants.out at 5 parties", abs(log2(rime_rest(5)) - max(read("rime/constants.out", r"zero advantage 2\^(-[\d.]+)"))) < 0.06),
          ("control: on secrets of 24 bytes it passes 2^-101", log2(rime_rest(5, secret=192)) > -101)]
for what, held in checks:
    print("ok  " if held else "FAIL", what)
sys.exit(0 if all(held for _, held in checks) else 1)
