"""Stored shares, resharing and top-level keys for proofs/graupel-variants.md and ideas/test-hidden/graupel-lock.md.

Run: python3 variant_sizes.py
Sections: What no test sees; on the lock page, Storage of the lock secrets and Two-round Graupel. Formats are those of specs/graupel.md
(sections 2, 7, 8, 9.4 and 12.1) and specs/graupel-keygen.md (section 8).
A secret that multiplies a phase with no round is held as shares modulo Q of its values and of its product with the
opening key. Junk leaves one ring element 16 places in each of 60 components, so each lock secret takes a product of its
own. On ciphertexts with no junk, which take a trace of key switches after the message, one element holds all five.
A resharing counts the points with the 40 blinds of the base. A test of the further shares would add to it.
The trial's sums on a true table count as independent and uniform modulo 2,048.
Controls: the counts for the base give the rows store and bytes-reshare of the crates and the size of the table, and
values packed at 167 bits do not.
"""
import json
from math import ceil, log2
from pathlib import Path

HERE = Path(__file__).resolve().parent
S = {}
exec((HERE / "spec_numbers.py").read_text().split("def section_3")[0], S)
PRIMES, width = S["PRIMES"], S["width"]
SUB, MAIN, PLACES, SECRETS, BLINDS = 15360, 61440, 16 * 60, 5, 40
row = lambda values, level, special=0: sum(ceil(values * width(p) / 8) for p in PRIMES[:level] + PRIMES[29:29 + special])
vector = lambda values: row(values, 6)
mb = lambda x: f"{x / 1e6:.2f}"


def record(n, values, pack=vector):
    """Group key, number, shares, pair keys, coin key, order, committee, origin, mark and checksum."""
    return 2082 + 1 + pack(values) + 32 * n + 32 + 8 + 64 + 64 + 1 + 32


def reshare(t, n, values, pack=vector):
    """What an old party sends: nonce, capsules, two kinds of tags, and the points that are no streams."""
    return 64 + 1568 * n + 32 * (t - 1) + 32 * n + (n - t + 1) * pack(values + BLINDS)


rows = [json.loads(x) for x in (HERE.parents[2] / "benchmarks/rows/graupel.jsonl").read_text().splitlines()]
gap = lambda pack: max(abs((record(r["setting"]["n"], SUB, pack) if r["what"] == "store" else reshare(r["setting"]["t"], r["setting"]["n"], SUB, pack)) / r["value"] - 1)
                       for r in rows if r["what"] in ("store", "bytes-reshare"))
tight = lambda values: ceil(values * 167 / 8)
print("control: record and resharing of the base meet the rows of the crates within 0.1%:", gap(vector) < 1e-3, "; at 167 bits a value:", gap(tight) < 1e-3)
assert gap(vector) < 1e-3 < gap(tight)

p = 801 / 2048
print(f"the trial refuses a true table with chance 2^{log2(SECRETS * (p**24 + 24 * (1 - p) * p**23)):.1f}")

print("lock keys as shares: values in a share; MB stored; MB that an old party sends in a resharing, at 3 of 5, 17 of 25 and 67 of 100")
for name, values in (("rows in the table", SUB), ("shares, five products", SUB + SECRETS * (PLACES + SUB)), ("shares, one product on ciphertexts with no junk", 2 * SUB + SECRETS * PLACES)):
    cells = ((3, 5), (17, 25), (67, 100))
    print(f"  {name}: {values}; {', '.join(mb(record(n, values)) for _, n in cells)}; {', '.join(mb(reshare(t, n, values)) for t, n in cells)}")
print(f"  the 20 rows take {mb(20 * row(SUB, 6, 2))} MB of the table")

# Table 3: name, rows, level, special primes
KEYS = (("relinearize", 6, 29, 5), ("to-opening", 6, 6, 2), ("rotate-16", 6, 29, 5), ("frobenius", 6, 29, 5), ("invert-zeta5", 3, 9, 4),
        ("rotate-source", 7, 29, 5), ("zeta11-source", 2, 18, 5), ("invert-source", 3, 27, 5), ("seed", 3, 29, 0), ("conjugate-key", 5, 8, 0), ("gamma", 1, 6, 0))
size = {name: count * row(MAIN, level, special) for name, count, level, special in KEYS}
assert 32 + 4 * row(SUB, 6) + 20 * row(SUB, 6, 2) + sum(size.values()) == 268738592
bits = lambda primes: sum(log2(x) for x in primes)
# Table 5: level, special primes, working level
DERIVED = ((18, 5, 25), (14, 5, 20), (13, 5, 19), (12, 5, 18), (12, 5, 22), (9, 4, 18), (16, 5, 27))
room = min(bits(PRIMES[low:high]) - bits(PRIMES[29:29 + k]) for low, k, high in DERIVED)
top = ("relinearize", "rotate-16", "frobenius")
print(f"top-level keys: a row has {mb(row(MAIN, 29, 5))} MB; chain {bits(PRIMES[:29]):.1f} bits, special primes {bits(PRIMES[29:]):.1f}, so {ceil(bits(PRIMES[:29]) / bits(PRIMES[29:]))} digits or more")
print(f"  the primes from a derived key's level up to its working level pass its special primes by {int(room)} bits or more; above level 28 lies one prime, of {bits(PRIMES[28:29]):.1f} bits")
print(f"  {', '.join(top)}: {sum(k[1] for k in KEYS if k[0] in top)} rows, {sum(size[k] for k in top) / 1e6:.0f} MB; rotate-source {size['rotate-source'] / 1e6:.0f} MB more,"
      f" where 45 more seed rows take {45 * row(MAIN, 29) / 1e6:.0f} MB")
