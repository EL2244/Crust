"""Figures of proofs/rime-wider-tables.md, adaptive-robust.md, robust-seeds-adaptive.md and lower-bounds/rounds.md.

Run: python3 rime_wider_b.py          (under a second)

Each line names its page and result, prints the value and checks the figure that the page prints. Inputs are read from
the named outputs of ../variants or stated with their source.
"""
import re
import sys
from math import ceil, comb, floor, log, log2, sqrt
from pathlib import Path

EXPLORE = Path(__file__).resolve().parent.parent / "variants"
bad = []
down = lambda v: floor(10 * v) / 10


def check(text, good):
    print("ok  " if good else "FAIL", text)
    if not good:
        bad.append(text)


def read(name, pattern):
    return re.search(pattern, (EXPLORE / name).read_text()).groups()


print("rime-wider-tables.md, section 6: bits lost by the table for 7 of 10 at three honest signers, 192/alpha + (Lambda/alpha)/ln 2")
# Lambda/alpha is above c alpha at each order. The sum of a/alpha and b alpha is least at alpha = sqrt(a/b), where it is 2 sqrt(ab).
c1 = int(read("rime_wider_tables_certify.out", r"Lambda / alpha above (\d+) alpha")[0])
c2 = 1 / int(read("rime_wider_tables_certify.out", r"Lambda / alpha above alpha / (\d+)")[0])
for name, c, printed in (("the damping r/h", c1, 66), ("the sharper damping", c2, 4.1)):
    least, at = 2 * sqrt(192 * c / log(2)), sqrt(192 * log(2) / c)
    check(f"{name}: least loss over all orders {least:.2f}, at order {at:.1f} (printed over {printed})", least > printed)
four = min(192 / 181 + 0.147 / log(2), 192 / 256 + 0.382 / log(2))      # Table 1 of the page, row 7 of 10
check(f"control: the same formula on Table 1 gives {four:.3f} at four honest signers (printed at most 1.28)", 1.27 < four <= 1.28)

print("adaptive-robust.md, Theorem 1: seeds, pair keys and cookie keys at N = 3f + 1")
keys = {3 * f + 1: comb(3 * f + 1, f) + comb(3 * f + 1, 2) + 3 * f + 1 for f in (1, 2, 3, 4)}
n = max(keys.values())
check(f"keys at N = 4, 7, 10, 13: {list(keys.values())}", list(keys.values()) == [14, 49, 175, 806])
check(f"log2 of the search for one call at the largest count: {log2(n) - 256:.2f} (printed under -246)", n * 2**246 < 2**256)
check(f"log2 of the chance of two equal keys: {log2(comb(n, 2)) - 256:.2f} (printed under -237)", comb(n, 2) * 2**237 < 2**256)

print("robust-seeds-adaptive.md, summary: terms beside the reductions, for one key")
yedoma = float(read("robust_adaptive_costs.out", r"robust Yedoma: static \S+ under falls (-[\d.]+)")[0])
check(f"bits for the N(N - 1) ciphertexts among 25: {log2(25 * 24):.2f} (printed 9.2)", round(log2(600), 1) == 9.2)
check(f"log2 for Yedoma, from robust_adaptive_costs.out, section 3: {yedoma:.2f} (printed about -120, and -120.6 rounded up)", ceil(yedoma) == -120 and ceil(10 * yedoma) == -1206)
# The far end costs 2Q times the tail of the test: 2^-160 in the tables of frazil.md, 2^-167 in Theorem 1 of serac-adaptive.md.
frazil, serac = 1 + 65 - 160, 1 + 67 - 167
check(f"log2 of the far end: Frazil at 2^65 attempts {frazil}, Serac at 2^67 attempts {serac}", (frazil, serac) == (-94, -99))
check("all three lie above 2^-128", min(yedoma, frazil, serac) > -128)

print("robust-seeds-adaptive.md, after Theorem 1: joined names of batches")
q = 8380417
link = (q + 1) * 2.0 ** (43 - 256) + q ** -9.0 + 1021 ** -20.0      # Lemma 4 of seed-engine.md at 9 sums and 256 bits, and the term modulo 1021 of yedoma.md
rest = 2.0**yedoma - 2.0**64 * link      # the sum there holds 2^64 names
first = next(k for k in range(64, 128) if 2.0**k * link > rest)
check(f"log2 of the term for one name: {log2(link):.2f} (printed -190)", round(log2(link), 1) == -190)
check(f"log2 of the other terms {log2(rest):.1f}; names pass them at 2^{log2(rest / link):.1f}, so from 2^{first} on (printed 70)", first == 70)
check(f"log2 of the sum at 2^80 names: {log2(rest + 2.0**80 * link):.1f} (printed -110)", round(log2(rest + 2.0**80 * link), 1) == -110)

print("lower-bounds/rounds.md, section 4: targets that take calls")
bits = lambda tau: log2(comb(256, tau)) + tau      # log2 B, section 1
needed = lambda tau, level, const=4: 2 * level - 2 * log2(const) - bits(tau)      # Corollary 6
old, new = (x / (0.998 * 0.632 * 0.849) for x in (2.071, 2.071 + 0.3))      # calls over the three factors in the proof of Corollary 5
check(f"control: the constant with free targets {old:.3f} (printed under 3.87)", 3.86 < old < 3.87)
check(f"the constant with 0.3 W more calls {new:.3f} (printed 4.43), bits lost {2 * log2(4.43 / 4):.3f} (printed 0.3)", new < 4.43 and 2 * log2(4.43 / 4) < 0.3)
rows = ((39, 128, 59.2), (49, 192, 154.6), (60, 256, 250.9), (60, 192, 122.9))      # Table 1
now = [down(needed(t, l, 4.43)) for t, l, _ in rows]
check(f"Table 1 at 4.43, rounded down: {now}", all(down(needed(t, l)) == p and abs(p - x - 0.3) < 0.01 for (t, l, p), x in zip(rows, now)))

print("lower-bounds/rounds.md, section 8: votes at ML-DSA-65 and level 192, bits left, rounded down")
for N, known, one, later in ((25, 152.2, 146.6, 148.9), (100, 152.5, 142.5, 149.3)):
    f = (N - 1) // 3
    left = lambda share: needed(49, 192) + 2 * log2(share)
    check(f"control: {N} validators, Theorem 12: {left((f - 1) / (2 * f)):.2f} (printed {known})", down(left((f - 1) / (2 * f))) == known)
    check(f"{N} validators, the leader and one voter: {left(1 / (2 * f)):.2f} (printed {one})", down(left(1 / (2 * f))) == one)
    check(f"{N} validators, the leader drawn later, share (f - 1)/(2N): {left((f - 1) / (2 * N)):.2f} (printed {later})", down(left((f - 1) / (2 * N))) == later)
eps = lambda k: 100 * 2**k * (2**k + 1)      # N Q (Q + 1), over 2^192
most = max(k for k in range(1, 96) if eps(k) < 2**181)
check(f"100 validators, log2 of epsilon_0 at 2^87 calls: {log2(eps(87)) - 192:.2f}; the last power of two under 2^-11 is 2^{most} (printed 87)", most == 87)

print(f"{len(bad)} checks failed")
sys.exit(1 if bad else 0)
