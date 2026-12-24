# Terms that stand beside the table of error_terms.py, as base-2 logarithms unless a unit is given: redrawing, seeds and samplers,
# where the bound of Theorem 1 ends, hash terms, keyword rates and decryption failures per session.
import os
import re
import sys
from math import exp, log2, sqrt

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "../../../shared"))
from lattice_size import core_svp, lwe_block

p, q = 61441, 9007198348607489
lam, nu = p**-2.5, 2**-40.3
b = lwe_block(2048, 4096, q, 6.4)
kc, kq = core_svp(b), core_svp(b, True)
sessions = open(os.path.join(here, "../box/bytes.out")).read()

# Samples in one upload: Q times the rows for separate queries, the rows alone for power sums and keyword views.
most = [int(a) * int(n) for a, n in re.findall(r"table a (\d+) .*\nQ (\d+)", sessions)]
most += [int(a) * int(n) for a, n in re.findall(r"(?:ANY a|SELF rows) (\d+) .*? Q (\d+)", sessions)]
most += [int(a) for a in re.findall(r"(?:SUMS|view) rows (\d+)", sessions)]
print("most samples in an upload %d, some uniform sample is q - 1: %.1f" % (max(most), log2(max(most) / q)))
print("16 T^2 multiplications pass the quantum level %.1f at T = 2^%.1f" % (kq, (kq - 4) / 2))
weight = lambda x: exp(-x * x / 81.92)
tail = 2 * sum(weight(x) for x in range(104, 400)) / sum(weight(x) for x in range(-400, 401))
print("error distribution, mass at 104 and beyond: %.1f" % log2(tail))
print("three public seeds, T = 2^64 quantum queries: %.1f" % log2(2 * sqrt(2**64 * 3 / 2**256)))

# Hash terms for 256-bit digests and T queries.
classical = lambda w: 2.0 ** (2 * w - 257) + 2.0 ** (2 * w - 256)
quantum = lambda w: 8 / 3 * 2.0 ** (3 * w - 256)
print("hash terms at T = 2^64: classical %.1f, quantum collision %.1f" % (log2(classical(64)), log2(quantum(64))))
print("two levels, true root: 3 / p^4 %.1f" % log2(3 / p**4))


def bound(level, runs, factor, hashes, work, squared, terms):
    ratio = runs * 2.0 ** (work - level)
    eps = terms * (sqrt(ratio) if squared else ratio)
    return 2 * eps + sqrt(lam**2 + factor * eps) + 2 * (nu + hashes(work))


def half(*args):
    low, high = 32.0, 128.0
    for _ in range(60):
        mid = (low + high) / 2
        low, high = (mid, high) if bound(*args[:4], mid, *args[4:]) < 0.5 else (low, mid)
    return low


# epsilon is a sum of 2 to 16 advantages, as in error_terms.py; the hash terms join nu, with one query per unit of work.
for server, setting in (("classical", (kc, 4, 8, classical)), ("quantum", (kq, 2, 4, quantum))):
    for name, squared in (("advantage", False), ("squared advantage", True)):
        per = [bound(*setting, 64, squared, t) for t in (16, 2)]
        n = [1 / x for x in per]
        print(
            "%s server, %s: at run 2^64 %.1f to %.1f, sum 1 after %.0f to %.0f sessions (%.0f to %.0f days at four a day),"
            " one session reaches 1/2 at run 2^%.1f to 2^%.1f"
            % (
                server,
                name,
                log2(per[1]),
                log2(per[0]),
                *n,
                n[0] / 4,
                n[1] / 4,
                *(half(*setting, squared, t) for t in (16, 2)),
            )
        )

# Keywords: 36 units a session, 19-bit positions, 25,200 keywords a unit at 10 payments a second.
member = 36 / p**3
print("16 absent keywords: false position %.2f, false membership %.2f" % (log2(16 * member * 2**19), log2(16 * member)))
print("T / 2^64 passes the false membership rate of one keyword at T = 2^%.2f" % (64 + log2(member)))
unit = int(re.search(r"rate 10 table 0 n (\d+)", sessions).group(1))
print("2^19 keywords a unit: %.0f payments a second" % (2**19 / (unit / 10)))
print("lists at 35 bytes an entry: one aimed payment a second %.1f MB a day" % (86400 * 4.2 * 35 / 1e6))
found = re.findall(
    r"rate (\d+) table 0 .* list (\d+) .*\nview .*\nnck 0 .*\nROW rate \d+ tags 0 J 2 .* all (\d+)", sessions
)
for rate, entries, total in found:
    print(
        "  session at %s payments a second: %.0f kB, from %.0f"
        % (rate, (int(total) + 24 * int(entries)) / 1e3, int(total) / 1e3)
    )

# Decryption failures: the bound per digit of box/noise.out, summed over the digits of an answer.
noise = {}
for rows, k, kind, bits in re.findall(
    r"rows (\d+) cols \d+ k (\d+) kind (\d) .*? 2\^-(\d+) a symbol", open(os.path.join(here, "../box/noise.out")).read()
):
    noise[int(rows), int(k), int(kind)] = int(bits)
digits = max(int(c) * int(n) for c, n in re.findall(r"ANY a \d+ b (\d+) .*? Q (\d+) .* NCK 0", sessions))
for kind, name in ((0, "random tables"), (1, "entries of +-30,720")):
    bits, rows, k = min((v, r, k) for (r, k, d), v in noise.items() if d == kind)
    print("%s: worst 2^-%d a digit at %d rows (k = %d), per session %.1f" % (name, bits, rows, k, log2(digits) - bits))
for name, pattern in (
    ("two levels", r"ANY a (\d+) b (\d+) .*? Q 1 "),
    ("self-checking rows", r"SELF rows (\d+) cols (\d+) .*? Q 1 "),
):
    rows, cols = max((int(r), int(c)) for r, c in re.findall(pattern, sessions))
    print(
        "%s, %d rows, entries of +-30,720: per session %.1f with circular keys, %.1f without"
        % (name, rows, log2(cols) - noise[rows, 1, 1], log2(cols) - noise[rows, 0, 1])
    )
