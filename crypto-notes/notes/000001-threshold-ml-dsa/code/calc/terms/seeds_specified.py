"""Sizes of terms for seeds under resets and for Serac: proofs/resets-seeds-specified.md, serac.md, serac-as-specified.md, serac-adaptive.md,
serac-deals.md, serac-key-move.md and specs/serac.md.

Run: python3 seeds_specified.py   (it reads stored outputs of calc/variants, calc/security and calc/margins, and Table 2 of proofs/serac.md)
Terms are base-2 logarithms. The price of a standard key is read from margins/tables.out. No attack is priced here.
"""
import re
from math import log, log2, sqrt
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
bad = []


def check(text, holds):
    print(("ok   " if holds else "FAIL ") + text)
    if not holds:
        bad.append(text)


def read(name, pattern):
    """The numbers that a pattern finds in a stored output or page."""
    return [float(x) for x in re.search(pattern, (CALC / name).read_text(), re.M).groups()]


def add(*t): return max(t) + log2(sum(2 ** (x - max(t)) for x in t))


X = r"(-?[\d.]+)"
GATES, = read("margins/tables.out", r"^\| gates \| %s \|" % X)   # a standard ML-DSA-65 key, in gates
KEM = -174.8                                                     # failure rate of ML-KEM-1024: FIPS 203, Table 1
FAR = 1 - 167                                                    # 2 * 2^-167 for an attempt or a test: hop 5 of proofs/serac.md

print("1. proofs/resets-seeds-specified.md, section 4: AES among 25 holders, from variants/engine_cipher_terms.out (rounded up there)")
s1, k1, s2, k2 = read("variants/engine_cipher_terms.out", r"^13 of 25 \| [\d.]+ \| [\d.]+; %s; %s;[^|]*\| [\d.]+; %s; %s;" % (X, X, X, X))
check("sigma is %.1f and the terms for keys %.1f over 2^64 signatures, and %.1f and %.1f at the caps (printed -10, -38, -5, -34.6)" % (s1, k1, s2, k2),
      (round(s1), round(k1), round(s2), k2) == (-10, -38, -5, -34.6))
f1, f2 = (2 ** s / log(2) for s in (s1, s2))
check("the factor e^sigma costs %.4f and %.3f bit (printed under 0.002 and 0.05)" % (f1, f2), f1 < 0.002 and f2 < 0.05)

print("2. proofs/serac.md: the far end of the test, the plateaus of the low bits, the short run")
check("far end: %d at 2^67 attempts and %d at 2^65 tests (printed -99 and -101)" % (67 + FAR, 65 + FAR), (67 + FAR, 65 + FAR) == (-99, -101))
exact, stream = read("security/ladder-t0-time.out", r"^gates:[^\n]*\n[^\n]*\nML-DSA-65 \| [^|]*\| 2\^%s, [^|]*\| [^,]*, 2\^%s \|" % (X, X))
check("program 2^%.1f and streaming solver 2^%.1f gates, against %.1f bits: plateaus %.1f and %.1f (printed 101.6, 60.7, 203.8, about -102 and -143)"
      % (exact, stream, GATES, exact - GATES, stream - GATES),
      (exact, stream, GATES, round(exact - GATES), round(stream - GATES)) == (101.6, 60.7, 203.8, -102, -143))
passed, used = read("../../proofs/serac.md", r"^\| the test passes \|.*\((\d+) of (\d+)\) \|$")
p, got = 0.917, passed / used                                    # the model's chance at k = 480, as variants/serac_key_move.out prints it
model, own = ((p - got) / sqrt(x * (1 - x) / used) for x in (p, got))
check("Table 2, 17 of 25: %d of %d lies %.1f errors under 0.917 at the model's chance and %.1f at its own (printed 1.8 and 1.4)" % (passed, used, model, own),
      read("variants/serac_key_move.out", r"the test passes with %s" % X) == [p] and (round(model, 1), round(own, 1)) == (1.8, 1.4))

print("3. proofs/serac-as-specified.md, section 6, and specs/serac.md: the far end priced before the guess of the key")
Qh, Qs, T = 128, 68, 25
for n in (0, 30, 62):
    lift = 2.0 ** (Qs - 89) * T
    term = lift / log(2) + add(n - 217, 1 + Qs + add(Qh, Qs) - 3072, Qs + FAR)
    check("2^%d keys: the factor is e^(2^%.1f), the added term %.5f (printed just over -98)" % (n, log2(lift), term), -98 < term < -97.999)

print("4. proofs/serac-as-specified.md, section 1, and proofs/serac-adaptive.md: the forger's own work at 17 of 25")
aes, keccak = read("variants/streams_keccak_work.out", r"Serac, 17 of 25: %s, %s," % (X, X))
drawn = (keccak - aes) / (1 / 0.45e9 - 1.5 / 7.0e9)              # core-seconds at 0.45 GB/s, and on AES at 7.0/1.5 GB/s (variants/_cores.py)
check("a party expands %.0f GB for a signature (printed about 170)" % (drawn / 1e9), round(drawn / 1e10) == 17)
sigs, = read("variants/serac_as_specified.out", r"for all keys 2\^%s by" % X)
perms = log2(drawn / 136 * 25) + sigs                            # 136 bytes for a permutation, the rate of cSHAKE256
work = perms + 18                                                # 2^18 gates for a permutation: the model Gates of security/margins.md
check("25 parties and 2^%.1f signatures: 2^%.1f permutations, 2^%.1f gates (printed 2^100 and 2^118)" % (sigs, perms, work), (round(perms), round(work)) == (100, 118))
plateau = work - GATES + 0.32                                    # with the loss of 0.32 bit of proofs/serac-keys.md
check("plateau %.1f, rounded up as in security/margins.md (printed -85, above the far end)" % plateau, -86 < plateau <= -85 and plateau > 67 + FAR)
check("one expansion for the 17 holders of a seed saves %.1f bits (printed four)" % log2(17), round(log2(17)) == 4)
kept = log2(drawn * 25 / 17) + sigs
check("all tables, each seed once: 2^%.1f bytes for a signature, 2^%.1f in all (printed about 2^103)" % (kept - sigs, kept), round(kept) == 103)

print("5. proofs/serac-deals.md, sizes: equal or failed ciphertexts of cells")
ct = add(30 + KEM, 2 * 30 - 257)
check("delta_ct at 2^30 openings is at most %.1f (printed under -144)" % ct, ct < -144)

print("6. proofs/serac-key-move.md, limit 4: terms that grow, from variants/serac_key_move.out")
near, any2 = read("variants/serac_key_move.out", r"has 2\^%s slots for ML-KEM if only neighbours meet and 2\^%s" % (X, X))
check("failed decapsulations: %.1f and %.1f (printed under -140 and -119)" % (near + KEM, any2 + KEM), near + KEM < -140 and any2 + KEM < -119)
e1, = read("variants/serac_key_move.out", r"log2 eps_1 is at most %s" % X)
share, lay = 2 * log2(25) + e1, add(7 - 265, log2(1280) - 320)   # eps_lay: Lemma 4 of proofs/key-moves-by-rows.md
check("a resharing among 25 adds %.1f and a load %.1f (printed under -233 and -257)" % (share, lay), share < -233 and lay < -257)
check("2^62 of each add %.1f (printed under -171)" % (62 + add(share, lay)), 62 + add(share, lay) < -171)
raise SystemExit(1 if bad else 0)
