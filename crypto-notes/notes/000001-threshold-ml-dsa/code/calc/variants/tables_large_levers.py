"""Set-up, memory, roads not taken and a rival with attempts at once, for Frazil for large groups (proofs/frazil-large.md, section 6).

Run:  python3 tables_large_levers.py              (some seconds)

Units, sizes of batches and the search for panels are those of tables_large_costs.py, and three-round Moulin is the model of moulin/_majority_model.py.
Set-ups follow sections 1 and 6 of specs/large-engine.md, message by message. Memory is counted as if packed, after Commit and without names of batches.
The forms of part 4 have no proof. Each count changes only the terms that its line names.
The controls read a run of the crate (code/frazil-large/runs/setup.txt), moulin/majority-costs.out and the row store-pool of benchmarks/rows/frazil-large.jsonl.
That row is no measure of memory: it is the benchmark's own count of held items at packed sizes. The sizes in machine words follow the types of src/stock.rs and src/coordinator.rs of the crate.
"""
import json
import random
import re
import sys
from collections import Counter
from itertools import combinations
from math import ceil, comb
from pathlib import Path

from _large import Large
from _large_more import ML, TL

NOTE, HM, rows, bundle, bad = Path(__file__).resolve().parents[3], ML["HM"], TL["rows"], TL["bundle"], []
SET = ((25, 8, 17, 5, 3, (30, 255)), (34, 11, 23, 6, 3, (36, 270)), (50, 16, 34, 8, 4, (36, 288)), (64, 21, 43, 8, 4, (44, 264)), (100, 33, 67, 8, 4, (68, 272)), (128, 42, 86, 8, 4, (66, 264)), (200, 66, 134, 8, 4, (70, 280)))
SALT, KEM, MAC, Z, W = 64, 1568, 32, 1280 * 23 // 8, 1536 * 14 // 8      # bytes: a salt or digest, a ciphertext of ML-KEM-1024, a key or MAC, 1,280 residues, a commitment


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def pair_run(M, echo=MAC):
    """Bytes sent and received: a salt, and toward each other holder a ciphertext and an echo. The reply lists all salts."""
    return SALT + (M - 1) * (KEM + echo), M * SALT + (M - 1) * (KEM + echo)


def group_run(M):
    """Most bytes sent and received, and bytes stored: a salt, each key from its maker to its third member, and an echo toward each other holder."""
    makes, takes = Counter(), Counter()
    for g in combinations(range(M), 3):
        makes[g[sum(g) % 3]] += 1
        takes[g[(sum(g) + 2) % 3]] += 1
    return SALT + MAC * (max(makes.values()) + M - 1), M * SALT + MAC * (max(takes.values()) + M - 1), MAC * comb(M - 1, 2)


points = lambda e: (2816 * 17 + 128 * 64) * e.w / 8 + Z      # s modulo 2^17, Gamma modulo 2^64 and the bundles of all turns
attempt = lambda e, T, w=W: Z / bundle(e)[0] + ceil(256 / e.l) * 17 * e.w / 8 + (T + 1) * e.ell / 8 + w + SALT      # mu, u, coin and blinds, the commitment and its digest
kit = lambda e, shared=True: 64 * e.w / 8 * (1 + 1 / (e.l if shared else 1)) + 128 * e.w / 8      # the cover, rho on a wire that the lanes share, and the verdict bits
words = lambda e, T: (4 * (512 + 1280 // bundle(e)[0]) + 32 * (T + 1) + 2 * 1536 + 2 * SALT, 256 + 8, 4 * 1280 + 2 * 1536 + SALT + 8)      # an attempt, a kit and the coordinator's record in the crate
seeds = lambda e: [2 * e.M * v / 8 for v in e.owned(e.ell, "residue", single=True)]      # two owned values for each holder: bytes sent and received for a kit


def moulin(T, M, f, k, layer):
    """Three-round Moulin, packed, with k attempts at once, which are all spent: kB sent and rounds. Batches of 32 count as spent evenly."""
    HM.SEALED = layer
    batch = max(HM.Run(T, M, f, M, 32, three=True).sent)
    HM.SEALED = True
    signs = 1 - (1 - HM.STANDARD) ** k
    return (k * batch / 32 + HM.three_rounds(T, k)) / signs / 1e3, 3 / signs


print("1. Controls")
e, (M, f, T, _, _, size) = Large(100, 33), SET[4]
x = rows(e, T, size)
check("at 67 of 100 the models return the 57; 43 and the 186 of Table 1: %.0f; %.0f and %.0f" % (x["kB"], x["down"], moulin(T, M, f, 1, False)[0]), [round(v) for v in (x["kB"], x["down"], moulin(T, M, f, 1, False)[0])] == [57, 43, 186])
ran = {int(l.split()[2][:-1]): [int(v) for v in re.findall(r"\d+", l.split(":")[1])] for l in (NOTE / "code/frazil-large/runs/setup.txt").read_text().splitlines() if re.match(r"\d+ of", l)}
check("both set-ups give the bytes of the crate among %s, and a run of pair keys with no echo does not" % sorted(ran), all(tuple(v[:2]) == pair_run(n) != pair_run(n, 0) and tuple(v[3:6]) == group_run(n) for n, v in ran.items()))
check("an encoded share of the crate, less its group and 97 bytes for number, own key and digest, has the %d bytes of points of eight bits" % points(e), all(v[6] - v[8] - 97 == points(e) for v in ran.values()))
held = [r for r in map(json.loads, (NOTE / "benchmarks/rows/frazil-large.jsonl").read_text().splitlines()) if r["what"] == "store-pool" and "absent" not in r["setting"]]
pool = lambda s, w=W: s["batch"] * attempt(Large(s["n"], s["f"]), s["t"], w) + s["kits"] * kit(Large(s["n"], s["f"]), False)
check("with a copy of rho for each kit full pools agree with the count of the benchmark at its %d sizes, and with no commitment they do not" % len({r["value"] for r in held}), len(held) > 4 and all(pool(r["setting"]) == r["value"] != pool(r["setting"], 0) for r in held))
text, coin = (NOTE / "code/calc/moulin/majority-costs.out").read_text(), random.Random(1)
told = [float(v) for v in re.search(r"three rounds ([\d.]+), two at a time ([\d.]+), three at a time ([\d.]+)", text).groups()]
turns = sum(next(n for n in range(1, 99) if any(coin.random() < HM.STANDARD for _ in range(3))) for _ in range(100000)) / 100000
check("Moulin's rounds are the %s of its own script, and three attempts a turn, at %.3f turns in 100,000 plays, give its bytes within 1%%" % (told, turns),
      [round(moulin(T, M, f, k, True)[1], 1) for k in (1, 2, 3)] == told and abs(3 * turns * HM.STANDARD * moulin(T, M, f, 1, True)[0] / moulin(T, M, f, 3, True)[0] - 1) < 0.01)
check("two owned values of 32 bytes, with M - f - 2 listed points each, give the %d bytes of the engine's units" % seeds(e)[0], abs(seeds(e)[0] - 2 * 32 * (M - f - 2)) < 1e-6)

print("\n2. Three-round Moulin with one, two and three attempts at once, kB sent at rounds: no sealed layer | with it | Frazil on pair keys, one attempt a list and a chain of three at once")
for M, f, T, w, l, size in SET[:6]:
    a, b = (rows(Large(M, f, w=w, lanes=l), T, size, chain=c) for c in (0, (3, 1)))
    print(f"   {T} of {M}:", *(", ".join("%.0f at %.1f" % moulin(T, M, f, k, layer) for k in (1, 2, 3)) + " |" for layer in (False, True)), "%.0f at %.2f, %.0f at %.2f" % (a["kB"], a["rounds"], b["kB"], b["rounds"]))

print("\n3. Once, kB: pair keys sent; received | keys of three add sent; received; stored | pair keys and points at a holder. In memory, as if packed: an attempt, a kit (with a copy of rho), full pools in MB")
for M, f, T, w, l, size in SET:
    e = Large(M, f, w=w, lanes=l)
    print(f"   {T} of {M}: %.1f; %.1f |" % tuple(v / 1e3 for v in pair_run(M)), "%.1f; %.1f; %.1f |" % tuple(v / 1e3 for v in group_run(M)) if M <= 128 else "|",
          "%.1f, %.1f | %.1f, %.2f (%.2f), %.2f" % (MAC * (M - 1) / 1e3, points(e) / 1e3, attempt(e, T) / 1e3, kit(e) / 1e3, kit(e, False) / 1e3, (size[0] * attempt(e, T) + size[1] * kit(e)) / 1e6))
print("   the coordinator keeps the sum e, the commitment and its digest: %.1f kB an attempt, as if packed" % ((Z + W + SALT) / 1e3))
print("   in the machine words of the crate, among 25, 50 and 100: an attempt", ", ".join("%.1f" % (words(Large(M, f), T)[0] / 1e3) for M, f, T, *_ in SET[:5:2]), "kB, a kit %.2f, the coordinator's record %.1f" % tuple(v / 1e3 for v in words(e, T)[1:]))

print("\n4. Roads and levers at 67 of 100 on pair keys, kB beside the row of Table 1")
(M, f, T, _, _, size), e = SET[4], Large(100, 33)
a, eK, point = x["rounds"] / 3, e.ell / 8, 8 * e.w      # lists of one attempt and one kit for a signature
owned, blinds = [v / 1e3 for v in seeds(e)], [T * v / 8e3 for v in e.drawn(e.ell, "residue", True)]
print("   two seeds that each holder owns, on single wires: %.1f sent; %.1f received for a kit, so %.1f; %.1f for a signature on lists of one attempt (the blinds of an attempt, which the wraps keep: %.1f; %.1f)" % (*owned, a * owned[0], a * owned[1], *blinds))
masked = lambda share: a * (share * Z - Z / bundle(e)[0] - (T - f - 1) * eK) / 1e3
print("   responses under pairwise masks, with f + 1 locks: %.1f more at a signer that sends all places, %.1f more in the mean if f' + 1 = %d send each place" % (masked(1), masked((e.d + 1) / T), e.d + 1))
up, down = (MAC * (T - 1) + eK + MAC * (T - 1)) - (eK + T * eK), (MAC + (f + 1) * eK + MAC) - eK      # an echo, then a point with MACs; a sum, then f + 1 points and a sum
print("   an echo on the list and a list of the coin as in the engine, in place of step 1 and the terms of the wraps: %+.1f sent, %+.1f received, %.1f rounds in place of %.1f" % (a * up / 1e3, a * down / 1e3, 4 * a, 3 * a))
print("   one element of the check ring over 64 bits: %d bytes, against %d in the check field for bits" % (64 * eK, eK))
for name, chain in (("one attempt a list", 0), ("a chain of three at once", (3, 1))):
    y = rows(e, T, size, chain=chain)
    z = rows(e, T, (size[0], 4 * size[1]), chain=chain, profile=y["profile"])
    fill = [rows(e, T, s, first=True, profile=y["profile"])["helper"] / 1e3 for s in (size, (size[0], 4 * size[1]))]
    print(f"   four times the kits in a batch ({4 * size[1]:,}), {name}: %.1f; %.1f in place of %.1f; %.1f, so %.1f; %.1f less, for %.1f MB more to fill the pools" % (z["kB"], z["down"], y["kB"], y["down"], y["kB"] - z["kB"], y["down"] - z["down"], fill[1] - fill[0]))
print("   keepers in turns: f points and a sum of MACs come to %d of %d signers, so a signer receives %.2f less in the mean" % (f + 1, T, a * (f * point + MAC) * (1 - (f + 1) / T) / 1e3))
sys.exit(1 if bad else 0)
