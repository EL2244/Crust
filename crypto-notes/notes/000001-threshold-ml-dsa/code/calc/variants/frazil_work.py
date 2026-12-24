"""Work and memory of Frazil (proofs/frazil.md, section 6, the paragraph on work and memory), by count and beside the stored rows of the crate.

Run:  python3 frazil_work.py      (under a minute)

Parts 1 and 2 run the model of moulin_tables_costs.py on the cells of its tables at 3.2 and 2.15 rounds, three times: with streams from AES, as
printed, at 0.45 GB/s, and at the rate that cores_engine.out reads off the engine's rows on Keccak. The second is the unit for one state of Keccak at a
time, which unit_rates.py meets, and the third has four states side by side. Streams and whole elements take the slower
rate, as in coverings_adaptive_work.py, and so do the strings that two rounds add to an attempt (specs/frazil.md, section 4, Pieces). Core-seconds of
the model are counts at the unit prices that moulin_tables_costs.py and _cores.py type in: 7 ns for a whole element, the keys of a label and the rate of AES.
Those of the crate come from benchmarks/rows/frazil.jsonl, where the first T holders sign, and are scaled to the attempts and bodies of the model. At 17 of 25
each row is one batch. The crate hashes on four states and runs AES faster than the count, so its factor for Keccak among 25 is estimated from the count on four
states, scaled by the one row on Keccak. frazil_signer_sets.py gives this factor for other sets of signers.
Part 3 counts the bytes that a holder keeps for an attempt and for its share, from the lists in sections 2, 4, 5 and 7 of the specification: packed,
and in the words of code/frazil/src/items.rs and stock.rs, with no headers of vectors. Kits and coins in three rounds are items of their own.
"""
import contextlib
import io
import json
import re
import subprocess
import sys
from itertools import combinations
from math import ceil, comb, prod
from pathlib import Path

HERE, bad = Path(__file__).resolve().parent, []
CELLS = [(4, 1, 3, 2), (7, 2, 5, 3), (10, 3, 7, 4), (13, 4, 9, 5), (19, 6, 13, 7), (25, 8, 17, 9)] + [(2 * f + 1, f, 2 * f + 1, 1) for f in (1, 2, 4, 6, 8, 12)]      # N, f, T, slots
FORMS = ((0, 3.2), (1, 2.15))


def model(slower):
    """The cells of the model, with streams at this fraction of the rate of AES."""
    import _cores
    import _rounding_costs
    aes = _cores.AES
    _cores.AES, _rounding_costs.AES = aes / slower, _rounding_costs.AES / slower
    text = (HERE / "moulin_tables_costs.py").read_text().split('\nprint("1. Controls")')[0]
    for old, new in (("7e-9", "%g" % (7e-9 * slower)),
                     ("8 * (slots - 1) * M * comb", "8 * (slots - 1) * M / %r * comb" % slower),      # blinds in further slots read the same blocks
                     ("fx[\"secs\"]) + early\n", "fx[\"secs\"]) + early + two * kits * keys * 8 * (3072 + 416 * (f + 1)) * (1 / CO.AES - 1 / %r)\n" % aes),
                     ("secs=secs,", "secs=secs, tries=float(a), bodies=float(bodies), late=lists * keys * 3 * T * tk if two else early,")):
        assert old in text and (old == "7e-9" or text.count(old) == 1), old
        text = text.replace(old, new)
    space = {"__file__": str(HERE / "moulin_tables_costs.py"), "__name__": "part"}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(text, space)
    cells = [space["pick"](space["rows"](N, f, T, slots, two), at, "any") for N, f, T, slots in CELLS for two, at in FORMS]
    return dict(aes=aes / 8e9, label=space["space"]["LABEL"], cells=[{k: x[k] for k in ("any", "secs", "late", "tries", "bodies", "minutes", "keep", "profile")} for x in cells])


if len(sys.argv) > 1:
    print(json.dumps(model(float(sys.argv[1]))))
    sys.exit()


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


import _cores
FOUR = float(re.search(r"in the rows on Keccak [\d.]+ and ([\d.]+)", (HERE / "cores_engine.out").read_text())[1])
jobs = [subprocess.Popen([sys.executable, __file__, repr(r)], stdout=subprocess.PIPE, text=True) for r in (1.0, _cores.AES / 8e9 / 0.45, _cores.AES / 8e9 / FOUR)]
AES, ONE, WIDE = (json.loads(j.communicate()[0]) for j in jobs)
at = lambda run, N, f, two: run["cells"][2 * [c[:2] for c in CELLS].index((N, f)) + two]
ROWS = {}
for r in map(json.loads, (HERE / "../../../benchmarks/rows/frazil.jsonl").read_text().splitlines()):
    s = r["setting"]
    if s["circuits"] == "deep" and "degree" not in s:
        ROWS[s["n"], s["f"], 3 - s["rounds"], s["streams"], r["what"]] = r["value"]
        ROWS[s["n"], s["f"], 3 - s["rounds"], s["streams"], "batch"] = s["batch"]


def crate(N, f, two, streams="aes"):
    """Core-seconds of the busiest party for a signature: ahead and after the message, scaled, and after the message as run."""
    row, x = lambda what: ROWS[N, f, two, streams, what], at(AES, N, f, two)
    return (row("cpu-party-offline") / 1e3 * x["tries"] * row("bytes-attempt") / row("bytes-offline"), row("cpu-party-online") / 1e3 * x["bodies"] / row("bodies"), row("cpu-party-online") / 1e3)


print("1. Core-seconds of a party for a signature, by count: on AES at %.2f GB/s; at 0.45 GB/s (times the first); at %.2f GB/s (times the first). Three rounds | two rounds" % (AES["aes"], FOUR))
for N, f, T, slots in CELLS:
    print("   %d of %d, %d corrupt, slots %d: " % (T, N, f, slots) + " | ".join("%.3g; %.3g (%.1f); %.3g (%.1f)" % (a, b, b / a, c, c / a) for a, b, c in ([at(run, N, f, two)["secs"] for run in (AES, ONE, WIDE)] for two in (0, 1))))
line = (HERE / "coverings_adaptive_work.out").read_text().splitlines()[0]
other, here = [float(x) for x in re.findall(r"(?:AES|GB/s) ([\d.]+)", line)], [at(run, 25, 8, 0)["secs"] for run in (AES, ONE, WIDE)]
check("17 of 25 in three rounds meets the first row of coverings_adaptive_work.out within 1%; control, the row in two rounds does not",
      all(abs(x / y - 1) < 0.01 for x, y in zip(here, (other[0], other[1], other[-1]))) and abs(at(ONE, 25, 8, 1)["secs"] / other[1] - 1) > 0.01)
for name, run in (("0.45", ONE), ("%.2f" % FOUR, WIDE)):
    part = lambda keep: [at(run, N, f, two)["secs"] / at(AES, N, f, two)["secs"] for N, f, T, slots in CELLS if keep(N) for two in (0, 1)]
    print("   factors at %s GB/s: up to 13 holders %.1f to %.1f, among 17 and 19 %.1f to %.1f, among 25 %.1f to %.1f" % (name, *(g(part(k)) for k in (lambda N: N <= 13, lambda N: 13 < N < 25, lambda N: N == 25) for g in (min, max))))
print("   a batch of 36, core-minutes of a preparer on AES: 17 of 25 %.0f and %.0f, 25 of 25 with 12 corrupt %.0f and %.0f; a signature at 17 of 25, summed over all 25: %.0f and %.0f"
      % (*(at(AES, 25, f, two)["minutes"] for f in (8, 12) for two in (0, 1)), *(25 * at(AES, 25, 8, two)["secs"] / 60 for two in (0, 1))))

print("\n2. Beside the crate, core-seconds for a signature")
for N, f, T in ((19, 6, 13), (25, 8, 17)):
    for two in (0, 1):
        c, x = crate(N, f, two), at(AES, N, f, two)
        print("   %d of %d, %s rounds: the crate on AES %.3g, of it after the message %.2g (%.2g as run); the count %.3g, of it keys, seeds and blinds after the message %.2g; the count at 0.45 and %.2f GB/s over the crate on AES %.1f and %.1f"
              % (T, N, ("three", "two")[two], c[0] + c[1], c[1], c[2], x["secs"], x["late"], FOUR, at(ONE, N, f, two)["secs"] / (c[0] + c[1]), at(WIDE, N, f, two)["secs"] / (c[0] + c[1])))
print("   the keys of one label on all seeds of a holder: %.2g among 19, %.2g among 25" % tuple(comb(N - 1, f) * AES["label"] for N, f in ((19, 6), (25, 8))))
for N, f, two, streams, what in sorted(ROWS):
    if (streams, what) == ("keccak", "cpu-party"):
        a, k = crate(N, f, two), crate(N, f, two, "keccak")
        print("   among %d, %s rounds, the crate on Keccak: %.3g, or %.1f times its work on AES (%.1f ahead, %.1f after the message), and %.2f times the count at %.2f GB/s"
              % (N, ("three", "two")[two], k[0] + k[1], (k[0] + k[1]) / (a[0] + a[1]), k[0] / a[0], k[1] / a[1], (k[0] + k[1]) / at(WIDE, N, f, two)["secs"], FOUR))
scale = sum(crate(19, 6, 0, "keccak")[:2]) / at(WIDE, 19, 6, 0)["secs"]
print("   among 25, the count on four states times %.2f, over the crate on AES: %.1f in three rounds, %.1f in two" % (scale, *(scale * at(WIDE, 25, 8, two)["secs"] / sum(crate(25, 8, two)[:2]) for two in (0, 1))))
measured = sum(crate(19, 6, 0, "keccak")[:2]) / sum(crate(19, 6, 0)[:2])
check("control, the count on one state over the crate on AES misses the measured factor among 19 by over a quarter", at(ONE, 19, 6, 0)["secs"] / sum(crate(19, 6, 0)[:2]) > 1.25 * measured)

print("\n3. Bytes at a holder: an attempt packed; in the crate's words | the share. Three rounds, then two")
size = lambda count, bits: ceil(count * bits / 8)
point = lambda N, slots: 2 if N + slots <= 4 else 4 if N + slots <= 16 else 8      # bits of a point, as the engine's specification fixes them


def attempt(N, f, T, two, labels=52):
    """Bundles of mu, u, w*, a digest and, in two rounds, Gamma, the vectors K, the mask of the kit and two keys."""
    bundles, bits = ceil(1280 / (T - f)), prod((41, 43, 47, 53, 59) if N == 25 else (31, 37, 41, 43, 47)).bit_length() if two else 49
    packed = size(bundles, 23) + size(256 + two * (128 + labels * (f + 1) + 1), bits) + size(1536, 14) + 64 + 128 * two
    return packed, 4 * bundles + 8 * 256 + two * (8 * 128 + 4 * labels * (f + 1) + 8) + 2 * 1536 + 64 + 128, bits


def share(N, f, T, slots, two, more=0):
    """Group, number, own key and digest, s1 in each lane, both parts in each slot on the ring, and Gamma."""
    ring = 22 if N <= 3 * f else 18 if at(AES, N, f, two)["profile"][0] in ("2", "2f") else 17
    return 4645 + 97 + (T - f) * size(1280, 23) + slots * size(point(N, slots) * 2816, ring + more) + size(128, 49)


SPEC = [c for c in CELLS if c[:2] != (25, 12)]      # the rows of the specification's table
for N, f, T, slots in SPEC:
    print("   %d of %d, slots %d: " % (T, N, slots) + ", ".join("%d; %d | %d" % (*attempt(N, f, T, two)[:2], share(N, f, T, slots, two)) for two in (0, 1)))
for two in (0, 1):
    print("   over these rows, kB in %s rounds: packed %.1f to %.1f, in words %.1f to %.1f" % (("three", "two")[two], *(g(attempt(N, f, T, two)[i] for N, f, T, slots in SPEC) / 1e3 for i in (0, 1) for g in (min, max))))
kept = [ROWS[N, f, 0, "aes", "store-pool"] / (2 * ROWS[N, f, 0, "aes", "batch"]) / 1e3 for N, f, T, slots in SPEC if N > T and (N, f, 0, "aes", "store-pool") in ROWS]
print("   with kits and coins, the rows store-pool in three rounds over two batches, where holders are spare: %.1f to %.1f kB an attempt, packed" % (min(kept), max(kept)))


def pools(labels):
    """Two whole batches in two rounds, less the row store-pool: what is left are the bits that mark coins."""
    out = []
    for N, f, T, slots in SPEC:
        if N > T and (N, f, 1, "aes", "store-pool") in ROWS:
            n, (one, _, bits) = 2 * ROWS[N, f, 1, "aes", "batch"], attempt(N, f, T, 1, labels)
            out.append(ROWS[N, f, 1, "aes", "store-pool"] - n * one - size(n, 2) - 2 * (129 + size(labels * N, bits)))
    return out


check("with spare holders the row store-pool in two rounds is two whole batches of such attempts, up to the marks on coins: %s bytes; control, labels of 51 values miss it" % pools(52), all(0 <= x <= 16 for x in pools(52)) and not any(0 <= x <= 16 for x in pools(51)))


def keys(N, f, slots):
    """The stored keys of the holder with the most: pair keys, seeds and keys for covers (specs/seed-engine.md, sections 7 and 9)."""
    groups = (N - f - 1) // (slots - 1) if slots > 1 else 0
    anchors = [a for g in range(groups) for a in combinations(range(g, f + groups * (slots - 1) + 1, groups), slots)]
    sets = {frozenset(a + (j,)) for a in anchors for j in range(N) if j not in a}
    return 325 + 32 * (N - 1 + comb(N - 1, f) + max(sum(j in b for b in sets) for j in range(N)))


gaps = lambda more: [ROWS[N, f, two, "aes", "store"] - share(N, f, T, slots, two, more) - keys(N, f, slots) for N, f, T, slots in SPEC for two in (0, 1) if (N, f, two, "aes", "store") in ROWS]
check("share and keys give the row store to the byte in all %d rows; control, a ring with one more bit misses each" % len(gaps(0)), not any(gaps(0)) and all(gaps(1)))
print("   the coordinator keeps for an attempt, kB: %.1f in three rounds, %.0f to %.0f in two" % (at(AES, 25, 8, 0)["keep"], *(g(at(AES, N, f, 1)["keep"] for N, f, T, slots in CELLS) for g in (min, max))))
sys.exit(1 if bad else 0)
