"""Figures for the unmerged ledger that follow from its payment sizes and times."""
import os, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared', 'tachyon-sizes'))
import tachyon_sizes as tachyon
from math import log2, sqrt

BLOCK, SECONDS, ROOM = 2_000_000, 75, 320  # bytes, time, nullifiers per block
DAY = 86_400 / SECONDS                     # blocks
YEAR = 365 * DAY
LAG_AND_LIFE = 512 + 4_096
HERE = os.path.dirname(os.path.abspath(__file__))


def saved(name):
    """The lines of a saved output, as dictionaries."""
    rows = open(os.path.join(HERE, name))
    return [dict(w.split("=") if "=" in w else ("variant", w) for w in row.replace("ms:", "").split("(")[0].split())
            | dict(w.split("=") for w in row.split() if "=" in w) for row in rows if row.startswith(("n=", "epoch="))]


SIZE = {(int(r["n"]), r["variant"]): int(r["payment"]) for r in saved("sizes.out")}
CHECK = {(int(r["n"]), r["variant"]): float(r["check_payment"]) / 1e3 for r in saved("ledger_times.out")}
DENSE, STRUCTURED = SIZE[2, "dense"], SIZE[2, "structured"]
SIGNATURE, LINK, VERSION = 9_458, 160 + 80, 187
ENTRY, CHANGE = 1_088 + 7 + 32 + 18 + 16, 7  # KEM ciphertext, value, randomness, text, tag; the change's value
MEMO = ENTRY + CHANGE  # for two outputs
IDENTIFIER, HEADER = 32, 2e6 / DAY  # headers are estimated at 2 MB per day
ACTIONS = 3  # in Tachyon's payment with two inputs and two new notes

print("Payments")
rest = SIGNATURE + LINK + VERSION
for name, size in (("dense", DENSE), ("structured", STRUCTURED)):
    bare, memo = BLOCK // size, BLOCK // (size + MEMO)
    print(f"  {name}: wallet proof {(size - rest) / 1e3:.1f} kB;"
          f" {bare} per block ({bare / SECONDS:.1f} per second),"
          f" {memo} with memos ({memo / SECONDS:.1f})")
for name in ("dense", "structured"):
    sizes = ", ".join(f"{(SIZE[n, name] + (n - 1) * ENTRY + CHANGE) / 1e3:.1f}" for n in (2, 4, 8, 16))
    print(f"  {name}: with memos, 2, 4, 8 and 16 inputs take {sizes} kB")
for name in ("dense", "structured"):
    full = BLOCK // SIZE[2, name] * CHECK[2, name]
    worst = max(sum(k * CHECK[n, name] for k, n in zip(mix, (2, 4, 8, 16)))
                for a in range(ROOM // 16 + 1) for b in range((ROOM - 16 * a) // 8 + 1)
                for c in range((ROOM - 16 * a - 8 * b) // 4 + 1)
                if (left := BLOCK - a * SIZE[16, name] - b * SIZE[8, name] - c * SIZE[4, name]) >= 0
                for mix in [(min(left // SIZE[2, name], (ROOM - 16 * a - 8 * b - 4 * c) // 2), c, b, a)])
    print(f"  {name}: checking a full block takes {full:.2f} s, the worst block {worst:.2f} s,"
          f" and a year of full blocks {full * YEAR / 86_400:.1f} core-days")
for r in saved("counts.out"):
    if r["variant"] == "dense":
        print(f"  dense, {r['n']} inputs: {1e3 * CHECK[int(r['n']), 'dense'] / int(r['calls']):.2f} ms of checking per call")
two = next(r for r in saved("ledger_times.out") if (r["n"], r["variant"]) == ("2", "structured"))
signature = float(two["check_payment"]) - float(two["check_wallet_proof"])
build, refuse = (float(row.split()[-2]) for row in open(os.path.join(HERE, "ledger_times.out"))
                 if row.startswith(("structured: building", "structured: with")))
print(f"  structured, 2 inputs: {signature:.2f} ms outside the wallet proof,"
      f" {signature + build + refuse:.2f} ms to refuse junk without grinding")
print(f"  at Tachyon's sizes: {BLOCK // tachyon.alone(ACTIONS)} unmerged,"
      f" {max(n for n in range(1, 4000) if tachyon.block(n, ACTIONS) <= BLOCK)} merged")
print(f"  two nullifiers are {100 * 64 / DENSE:.1f}% of a payment")
print(f"  the note tree lasts {5**14 / ROOM / YEAR:.1f} years")

print("Growth at full blocks, in GB per year")
n = BLOCK // DENSE
m = BLOCK // (DENSE + MEMO)
kept = VERSION + IDENTIFIER
for name, size in (("whole payments", n * DENSE),
                   ("as many unmerged Tachyon payments", n * tachyon.alone(ACTIONS)),
                   ("as many merged Tachyon payments", tachyon.block(n, ACTIONS)),
                   ("no bodies", n * kept + HEADER),
                   ("no bodies, with memos", m * (kept + MEMO) + HEADER),
                   ("static nullifiers", n * 64),
                   ("static nullifiers, at the limit", ROOM * 32)):
    print(f"  {name}: {size * YEAR / 1e9:.1f}")

print("A stateless wallet's reads at full blocks, in MB per day")
# With 16 outputs, we count the memos, nullifiers and commitments.
for name, size in (("2 outputs", m * (VERSION + MEMO)),
                   ("16 outputs", ROOM // 16 * (15 * ENTRY + CHANGE) + 2 * ROOM * 32)):
    print(f"  {name}: {(size + HEADER) * DAY / 1e6:.0f}, or {(size + HEADER) * YEAR * 10 / 1e12:.1f} TB in ten years")

print("Epochs")
for blocks, size in ((int(r["epoch"]), int(r["payment"])) for r in saved("epochs.out") if r["year"] == "10"):
    n = BLOCK // size
    print(f"  {blocks} blocks, payments of {size / 1e3:.1f} kB: {n} per block;"
          f" retries link for {(blocks + LAG_AND_LIFE) / DAY:.0f} days;"
          f" an epoch's nullifiers take {n * 64 * blocks / 1e9:.3f} GB")

print("Trusting a depth of 1,152 blocks, for 2^24 blocks"
      f" ({2**24 / YEAR:.0f} years)")
for b in (1 / 3, 0.4):
    print(f"  malicious share {b:.2f}: 2^{24 + 1152 * log2(4 * b * (1 - b)):.1f}")
    # The share at which the bound reaches 1, and the honest blocks that delay must waste to bring b there.
    limit = (1 - sqrt(1 - 2 ** (-24 / 1152))) / 2
    print(f"    vacuous once {100 * (1 - b * (1 - limit) / (limit * (1 - b))):.0f}% of honest blocks are wasted")

# Theorem 1 at eps = 2^-127 and cr = 5q^2: solve 2q + 7q^2 = 1/2.
q = (sqrt(18) - 2) / 14
print(f"The first bound of Theorem 1 reaches 1/2 at T = 2^{128 + log2(q):.1f}")

# Theorem 2 without spr and del, for an ideal h, U <= T/4, n_P <= T/2^12 and N <= T/2^17.
prf, ds, cr, prp = 1.5 + 2, 2, 5, 2  # in q^2, and prp in q / 2^128
linear = 2 + 7.5 + 1 + 2**-8 + 2**-7  # T eps, the collision finder, T sp, zk, n_P 2^-123
square = (4 * prf + prp / 2**12 + 2**-15 + ds + cr + 16  # Delta
          + 2 + cr + ds + 2.01 * prp * (1 / 4 + 1 / 2**12))  # eps_1 and n_P inv
q = (sqrt(linear**2 + 2 * square) - linear) / (2 * square)
print(f"Theorem 2 without spr and del: {linear:.1f} q + {square:.1f} q^2,"
      f" which reaches 1/2 at T = 2^{128 + log2(q):.1f}")
print(f"  del for one key with ML-KEM-768: q / 2^{164.8 - 128:.1f}")
print(f"  forged tags in spr, for 2^30 entries ({2**30 / m / YEAR:.0f} years): 1/2 at T = 2^{128 - 30 - 1}")
