"""Sizes of terms, counts and work in the files on Yedoma among large groups, on slots, with outside signers and with names.

Run: python3 exact_on.py
It serves proofs/exact-on-large.md, exact-on-slots.md, exact-on-slots-adaptive.md, exact-outside.md and exact-robust.md.
Counts of bytes and work are read from the stored outputs of calc/variants. Each line gives a value and the figure of the page, and tests the one against the other.
"""
import re
import sys
from math import ceil, comb, exp, log1p, log2
from pathlib import Path

EXPLORE = Path(__file__).resolve().parent.parent / "variants"
missed = []


def read(name, pattern):
    """The numbers that a pattern catches in variants/NAME.out."""
    return [float(x) for x in re.search(pattern, (EXPLORE / f"{name}.out").read_text(), re.S).groups()]


def holds(value, kind, figure, digits):
    return {"under": value < figure, "at most": value <= figure, "about": round(value, digits) == figure}[kind]


def show(label, value, kind, figure, digits=0, power=True):
    """Prints a value, a power of two unless power is off, and tests the figure of the page. about means equal after rounding to the digits of the figure."""
    good = holds(value, kind, figure, digits)
    lead = "2^" if power else ""
    print(f"{'ok  ' if good else 'FAIL'} {label}: {lead}{value:.{digits + 2}f}; the page has {kind} {lead}{figure:g}")
    if not good:
        missed.append(label)


q, GAMMA2 = 8380417, (8380417 - 1) // 32      # FIPS 204, ML-DSA-65
Q = 2**66.4                                    # attempts for 2^64 signatures, as the pages round it
DELTA = 2**-70.7                               # yedoma.md, sizes of Theorem 10
TRIES, = read("exact_seeds_rates", r"per signature: ([\d.]+) attempts")
ASKS, = read("exact_seeds_rates", r"both with ([\d.]+);")      # a simulated attempt asks the signer with this chance at large L
EPS, EPS_W, EPS_K = 2.0**-396, 2.0**-214, 2.0**-191      # half of epsilon, and the means of Lemmas 7 and 8 in yedoma.md, as in variants/exact_seeds_rates.py
print(f"Read from variants/exact_seeds_rates.out: {TRIES} attempts a signature, and a pass with chance {ASKS}")

print("1. exact-on-large.md, Theorem 4 and the work of the reduction, among 100 with 33 corrupt")
M, f = 100, 33
f1 = (M - 1) // 2      # the profile asks for M > 2f', and 17 slots reach this bound
batch, secs = read("exact_large_costs", r"\(100, 33, 2\) [^|]*\|[^|]*\|[^|]*\| (\d+), \d+, ([\d.]+)")
show("theta^Q for theta = 1 + delta/4 at 2^66.4 attempts", exp(Q * log1p(DELTA / 4)), "under", 1.02, 1, False)
show(f"the same at 2^64 batches of {batch:.0f}", exp(batch * 2.0**64 * log1p(DELTA / 4)), "under", 1.4, 1, False)
show("products to read the slots of a wire and test its degree", (M - 2 * f) * (f1 + 1), "about", 1700, 0, False)
show(f"core-seconds of 67 honest parties, at {secs} for a party and signature", 64 + log2(batch / TRIES * secs * (M - f)), "about", 72)
show("simulated draws, 300 L + 421 an attempt at L = 814 (yedoma-as-specified.md, Proposition 4)", 64 + log2(batch * (300 * 814 + 421)), "at most", 89)

print("2. exact-on-slots.md, short verdicts and limit 3, among 25 on nine slots")
short = -16 * log2(1021)      # sixteen values modulo 1,021; variants/exact_slots_costs.out prints it as 2^-159.9
show("tests in honest runs, 75 an attempt and 50 for Join and Verdict of a batch of 36", log2(Q * (75 + 50 / 36)), "under", 73)
show("the term in honest runs", log2(Q * (75 + 50 / 36)) + short, "under", -87)
show("the term if all attempts of 2^64 batches of 36 are spent", 64 + log2(75 * 36 + 50) + short, "under", -84)
sent, keygen, setup = read("exact_slots_costs", r"\(25, 8, 9\) ([\d.]+);.*?apart from the set-up (\d+) kB.*?set-up of seeds ([\d.]+) kB")
sent_17, = read("exact_slots_costs", r"any 2f \+ 1 sign.*?\(25, 8, 9\) ([\d.]+);")
plain, = read("exact_seeds_costs", r"\(17, 8\) (\d+);")
plain_setup, plain_keygen = read("exact_seeds_costs", r"\(17, 8, 1\) \d+ [\d.]+, ([\d.]+) \| (\d+),")
once = setup + 121 + keygen - plain_setup - plain_keygen      # keys for covers add 121 kB (the text under Table 3)
print(f"     kB sent once: {setup} + 121 + {keygen:.0f} among 25, {plain_setup} + {plain_keygen:.0f} among 17; for a signature {sent} or {sent_17}, against {plain:.0f}")
for name, each in (("all online", sent), ("17 online", sent_17)):
    show(f"signatures until 25 on slots have sent less than 17 with none, {name}", once / (plain - each), "about", 90, -1, False)

print("3. exact-on-slots-adaptive.md, the work under Theorem 3 and calls to the signer, among 25 with 8 falls")
show("bytes of kept values, at most what 25 preparers send", 64 + log2(25 * sent * 1e3), "under", 85)
show("bytes of set values of covers, the same for 8 parties", 64 + log2(8 * sent * 1e3), "under", 83)
show("signatures for nine calls an attempt at large L, in units of 2^64", 9 * ASKS * Q / 2**64, "about", 9, 0, False)
show("the same at L = 1", log2(9 * Q), "about", 69.6, 1)
for calls, bits, figure in ((9, 8.4, -113), (9, 6.4, -115), (4, 2.5, -121)):      # bits of P from Table 1
    show(f"P Q_s^2 2^-256 for {calls} calls at {bits} bits", bits + 2 * log2(calls * ASKS * Q) - 256, "under", figure)

print("4. exact-outside.md, sizes and costs")
KEM, KEY = -174.8, 1568      # ML-KEM-1024 in FIPS 203: failure of a ciphertext (Table 1) and bytes of a key (Table 3). A run for a channel makes two ciphertexts.
show("failures of ML-KEM, one run for each of 75 channels", log2(2 * 75) + KEM, "under", -167)
show("the same at 2^64 runs", 65 + KEM, "about", -110)
show("kB of MACs for an ask, 17 signers and 25 servers", 32 * 25 * 17 / 1e3, "about", 13.6, 1, False)
show("kB of a profile, 25 signers and two keys for each of three servers", (25 + 6) * KEY / 1e3, "about", 49, 0, False)
show("MB of a profile, 1,000 signers", (1000 + 6) * KEY / 1e6, "about", 1.6, 1, False)

print("5. exact-robust.md, sizes under Theorem 3, among 25 with 8 corrupt")
N, f = 25, 8
show("PRF terms for seeds of a set-up at 2^128 keys", log2(comb(N, f)) - 128, "at most", -107.9, 1)
show("those for keys of sets of up to 10 holders", log2(sum(comb(N, i) for i in range(f + 3))) - 128, "at most", -105)
# Bits of stream as in variants/names_costs.py: 1 for a bit, 40 for a residue modulo q, 16 for one modulo p. An element has 256 bits, 11 residues modulo q or 26 modulo p.
veil = sum(ceil(bits / 128) for bits in (256, 11 * 40, 26 * 16))
aes = lambda blocks: 2 * log2(blocks) - 129      # n blocks under one key cost n^2 2^-129
show("blocks of a veil on one set", veil, "at most", 10, 0, False)
show("veils of one summary, on f + 1 sets", log2(f + 1) + aes(veil), "under", -119)
summaries = 64 + log2(TRIES * 5 * N * N)      # 25 signatures of each holder for three checks, an audit and Release of each attempt
show("summaries that all holders answer", summaries, "at most", 78)
show("all veils", 78 + log2(f + 1) + aes(veil), "under", -41)
masks = []
for preparers, online in ((N, N), (N, 2 * f + 1), (2 * f + 1, 2 * f + 1)):      # the masks of an account on marks, as account() of variants/names_costs.py counts them
    flat, slots = online > 3 * f, min(preparers - 2 * f, f + 1)
    n = 1272 + 128 * slots
    rings = ((26 * 16, 2 * n + slots if flat else int(2.15 * n) + 2 * slots), (256, int(174 * 2.15) + 2 * slots))
    masks.append((flat * 1272 * 16 + sum(bits * (2 * ceil(log2(rows + 1)) + 1 + flat * slots) for bits, rows in rings)) / 128)
show("blocks of masks of an account on one seed, the most of three cases", max(masks), "under", 512, 0, False)
show("five accounts of each holder in each attempt, at 2^9 blocks", log2(5 * N * Q) + aes(512), "under", -37)
show("keys of veils", 78 + log2(f + 1), "about", 81.2, 1)
show("a search through 2^128 keys of 256 bits meets one", 78 + log2(f + 1) - 128, "about", -46.8, 1)
show("signatures under a cap at half of Q", log2(Q / 2 / TRIES), "about", 63)
show("attempts under a cap for 2^64 signatures, times (2f + 1)/(f + 1)", log2(2**64 * TRIES * (2 * f + 1) / (f + 1)), "under", 67.4, 1)
show("theta^Q for theta = (1 + delta/4)/(1 - delta) at 2^67.4", exp(2 * Q * (log1p(DELTA / 4) - log1p(-DELTA))), "under", 1.14, 1, False)
show("the middle term there", log2(2 * Q * (EPS + 3 * EPS_W + 2 * EPS_K)), "under", -122)
work, = read("names_costs", r"\n2\. f left out.*?\(25, 8\) [^|]*\|[^|]*\|[^|]*\|[^|]*\|[^|]*\| ([\d.e+]+),")
show(f"core-seconds of all holders, at {work:.0f} for a holder and signature", 64 + log2(N * work), "under", 75.7, 1)

print("6. exact-robust.md, a repeat of the challenge string under Theorem 4")
show("the largest mass of the high bits of a uniform w", 1536 * log2((2 * GAMMA2 + 1) / q), "under", -6143, 1)
show("3 Q eps_k", log2(3 * Q * EPS_K), "under", -123)
show("Q^2 2^-385", 2 * log2(Q) - 385, "under", -252)

print("control: a value twice as large as 3 Q eps_k is", "refused" if not holds(log2(6 * Q * EPS_K), "under", -123, 0) else "taken, which is wrong")
print("check: all figures of the pages are met" if not missed else f"a check of {len(missed)} figures failed")
sys.exit(1 if missed else 0)
