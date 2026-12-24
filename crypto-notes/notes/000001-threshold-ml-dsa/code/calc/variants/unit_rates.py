"""The units of work that the scripts on seeds take, beside measured rates (proofs/cores.md, section 6, and all files that take its units).

Run: python3 unit_rates.py
The units are read from the text of _cores.py and seed_engine_costs.py (other scripts repeat them), and the rates from _unit_times.py. A unit is a convention of the counts.
It stands for plain code on one core, and each line shows how far faster or slower code lies from it.
"""
import re
import sys
from math import comb
from pathlib import Path

from _unit_times import TIME, rate

HERE, bad = Path(__file__).resolve().parent, []


def stated(script, pattern):
    """The value of the arithmetic that the group of the pattern matches."""
    text = re.search(pattern, (HERE / script).read_text()).group(1)
    assert re.fullmatch(r"[0-9e.*/ -]+", text)
    return eval(text)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def beside(title, unit, scale, names, value=rate):
    """Prints a unit and the measured values, and gives these."""
    found = [value(x) for x in names]
    print(f"{title}: unit {unit / scale:.3g} | " + ", ".join(f"{x} {y / scale:.3g}" for x, y in zip(names, found)))
    return found


print("1. AES-256 in counter mode, GB a second")
sums = stated("_cores.py", r"AES, GF = (.*?),") / 8
bare = stated("_cores.py", r"AES, GF = (\S+)")
alone = beside("   a stream alone", bare, 1e9, ("openssl-aes-ctr", "aws-lc-aes-ctr", "aes-128-alone-8k", "aes-128-alone-64k", "aes-512-alone-8k", "aes-512-alone-64k"))
one = beside("   added to one running sum, as for seeds in the order of their weights", sums, 1e9, ("aes-128-sum-8k", "aes-128-sum-64k", "aes-512-sum-8k", "aes-512-sum-64k"))
library = beside("   the same by a library, in place", sums, 1e9, ("aws-lc-aes-sum-8k", "aws-lc-aes-sum-64k"))
planes = beside("   added to the planes of its weight, for seeds in any order", sums, 1e9, ("aes-128-planes-8k", "aes-128-planes-64k", "aes-512-planes-8k", "aes-512-planes-64k"))
two = beside("   the same by a library, with a fill of zeros and a second pass", sums, 1e9, ("aws-lc-aes-planes-8k", "aws-lc-aes-planes-64k"))
factor = lambda x: f"{min(a / b for a, b in zip(alone[2:], x)):.2f} to {max(a / b for a, b in zip(alone[2:], x)):.2f}"
print(f"   the sums slow a stream by the factor {bare / sums:.2f} in the unit, {factor(one)} on one sum and {factor(planes)} on planes; one sum runs {min(one + library) / sums:.1f} to {max(one + library) / sums:.1f} times as fast as the unit")
check("a stream alone lies within a tenth of all rates on 128 bits, and the unit with sums lies under all rates in one pass; control: not under those in two passes",
      all(abs(bare / x - 1) < 0.1 for x in alone[:4]) and sums < min(one + library + planes) and not sums < min(two))

print("2. Products by constants in GF(32), 10^10 a second")
gf = stated("_cores.py", r"AES, GF = .*?, (\S+)")
found = beside("   with their sums", gf, 1e10, ("small-tables-4096k", "small-gfni-4096k", "small-tables-256k", "small-gfni-256k"), lambda x: 1 / TIME[x])
check("the unit lies within the measured rates; control: a tenth of it or ten times does not", min(found) < gf < max(found) and not min(found) < gf / 10 and not 10 * gf < max(found))

print("3. Streams from Keccak, GB a second")
lane = stated("seed_engine_costs.py", r'"stream"\] / 8 / (\S+) \+')
found = beside("   one state", lane, 1e9, ("openssl-shake256", "aws-lc-sha3-256", "shake-shake256", "keccak-24-one"))
check("the unit lies within 5% of the three libraries; control: not at the rate of four states", all(abs(lane / x - 1) < 0.05 for x in found[:3]) and abs(lane / rate("keccak-24-four") - 1) > 0.05)
print("   side by side: " + ", ".join(f"{x} {rate(x) / 1e9:.3g}" for x in ("keccak-24-four", "keccak-24-eight", "keccak-12-one", "keccak-12-four", "keccak-12-eight")))
print(f"   the unit for AES is {sums / lane:.1f} times that for Keccak")

print("4. Keys of streams, microseconds")
label, lanes = stated("seed_engine_costs.py", r"LABEL, LANES = (.*?),"), stated("seed_engine_costs.py", r"LABEL, LANES = .*?, (\S+)")
key = lambda count, name: (count * TIME[name] + TIME["aes-schedule"]) * 1e6
print(f"   the key of a stream, with its round keys: units {label * 1e6:.2f} alone and {lanes * 1e6:.2f} on eight lanes | one short call {key(1, 'shake-shake256-call'):.2f}; "
      f"two permutations, as KMAC takes: {key(2, 'shake-shake256'):.2f} on one state, {key(2, 'keccak-24-four'):.2f} on four, {key(2, 'keccak-24-eight'):.2f} on eight")
seeds, labels = comb(24, 12), 22 + 8 + 24  # a key for each round and target, as seed_engine_costs.py counts them
times = [label * 1e6, lanes * 1e6] + [key(2, x) for x in ("shake-shake256", "keccak-24-four", "keccak-24-eight")]
print(f"   on the {seeds:,} seeds of 13 of 25, core-seconds for one label (for {labels}) in this order, without the short call: " + ", ".join(f"{x * seeds / 1e6:.2f} ({x * seeds * labels / 1e6:.0f})" for x in times))
sys.exit(bool(bad))
