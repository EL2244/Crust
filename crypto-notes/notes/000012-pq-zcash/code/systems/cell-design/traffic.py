"""Bytes, storage and work under load: the main text's costs, B.4, B.8 and Appendices D to F.

Lengths follow A.6. Proof lengths come from the prototype's counts, and times from its saved runs.
"""
import re
import sys
from math import exp, factorial
from pathlib import Path
from statistics import median

HERE = Path(__file__).parent
sys.path.insert(0, str(HERE / "../../shared/tachyon-sizes"))
import tachyon_sizes as tachyon

DAY, BLOCK = 86400, 75
YEAR = 365.25 * DAY
PER_DAY, PER_YEAR = DAY // BLOCK, YEAR / BLOCK
WALLET_PROOF, BLOCK_PROOF, SHORT_PROOF = 59216, 59600, 15000    # shared/cell-prototype/counts.out; Appendix E


def size(x):
    for unit, name in ((1e15, "PB"), (1e12, "TB"), (1e9, "GB"), (1e6, "MB"), (1e3, "kB")):
        if x >= unit:
            return f"{x / unit:.3g} {name}"
    return f"{x:.0f} B"


def times(path, pattern):
    return [float(t) for t in re.findall(pattern, (HERE / path).read_text(), re.M)]


core, compact, rest, mutable = 1 + 128, 24 + 8 + 8, 48 + 528, 1 + 16
print("KEM: ciphertext, address, stream, one-cell body, each further cell")
for name, ct, ek in (("L34", 1488, 1408), ("L35", 1488, 1760), ("ML-KEM-1024", 1568 + 48, 1568),
                     ("ML-KEM-768", 1088 + 48, 1184), ("ML-KEM-512", 768 + 48, 800), ("D87", 2384, 2464)):
    print(f"  {name}: {ct}, {99 + ek}, {128 + compact + ct}, {core + compact + ct + rest + mutable},"
          f" {128 + compact + ct + rest + 32}")
CT = 1488
BODY, STREAM, SERVER = core + compact + CT + rest + mutable, 128 + compact + CT, 128 + compact + 32 + 96
print(f"the ledger's part of a body: {core + mutable}; the ciphertext's share: {CT / BODY:.2f}")

print("daily downloads at 1, 100 and 50,000 a second")
for name, b in (("whole bodies", BODY), ("stream", STREAM), ("detection server", SERVER), ("registry design", 100)):
    print(f"  {name}, {b} B: " + ", ".join(size(b * r * DAY) for r in (1, 100, 50000)))
mint = 8 + 32 + 24 + CT + rest
print(f"left out: mints {size(16 * mint * PER_DAY)}, block proofs {size(BLOCK_PROOF * PER_DAY)} a day")
print(f"mempool at 1 a second: {size((BODY + WALLET_PROOF) * DAY)} a day")
print("core-minutes a day of scanning at 100 a second")
trials = times("scan.out", r"^cell: .* median +([\d.]+)")    # L34, L35 and three wrappers, with AVX2 and then with SSE2
for name, i in (("L34", 0), ("L35", 1), ("ML-KEM-1024", 2)):
    lo, hi = trials[i], trials[i + 5]
    print(f"  {name}, {lo:.0f} to {hi:.0f} us a cell: {lo * 100 * DAY / 6e7:.0f} to {hi * 100 * DAY / 6e7:.0f}")

# Cycles on a Cortex-M4. A permutation and a transform are measured. The rest are rough counts: 1,000 for a
# BLAKE call, 10 for a coefficient of a product, 20 for a coefficient that is sampled or rounded, and for the
# Gaussian sampler 4 for each of its 139 table entries and 100,000 for its 11 wide comparisons. The counts are
# those of scan.out, with the expander's one call moved from the column blake to the permutations.
PERM = times("../../shared/device-kit/test_shake_ntt.out", r"SHAKE128 (\d+)")[0]
NTT = sum(times("../../shared/device-kit/test_shake_ntt.out", r"ntt (\d+)")) / 2
print(f"million cycles on the device, at {PERM:.0f} a permutation and {NTT:.0f} a transform")
for name, perms, ntts, products, calls, small, gauss, runs in (
        ("a payee under L34", 139, 12, 16, 5, 2048 + 2048, 0, 0), ("a payee under L35", 163, 14, 20, 5, 2304 + 2304, 0, 0),
        ("an address under L34", 154, 7, 12, 3, 1024, 1792, 2)):
    cycles = perms * PERM + ntts * NTT + products * 2560 + calls * 1000 + small * 20 + gauss * 139 * 4 + runs * 1e5
    print(f"  {name}: {cycles / 1e6:.1f}")
digest, flash = map(float, re.search(r"^standard 24 constant-time .* ([\d.]+) \| (\d+) \d+$",
                    (HERE / "../../signing/one-call-device-signatures/device/cycles.out").read_text(), re.M).groups())
print(f"  hashing 2^20 bytes of firmware, at {digest} for {flash:.0f} bytes: {digest * 2**20 / flash:.0f}")

print("caps on cells, the rate at half the cap, and a day of spam at half the cap")
for name, leaves in (("depth 15", 2**15), ("depth 24", 2**24), ("keyed, depth 9", 3**9),
                     ("keyed, depth 10", 3**10), ("keyed, depth 15", 3**15)):
    cap = (leaves - 16) // 2
    print(f"  {name}: {cap}, {cap / 2 / BLOCK:.0f} a second, {size(cap // 2 * BODY * PER_DAY)}")

T = "../../shared/cell-prototype/times.out"
merge, pair = median(times(T, r"^aggregate: ([\d.]+)")), median(times(T, r"^pair node: ([\d.]+)"))
# The block of 511 cells is the second one applied; the first can find cold caches.
per_cell = (median(times(T, r"^apply block of 511: ([\d.]+)")) - median(times(T, r"^verify seal: ([\d.]+)"))) / 511
print(f"merging {merge:.1f} ms a cell, a lone pair as much as {pair / merge:.0f} cells; validating {1e3 * per_cell:.0f} us a cell")
# A first-level merge proof covers 64 cells. An update proof covers 1,280 keys at depth 9 and 768 at depth 17,
# and eight update proofs are merged by one proof above them.
node = lambda name: times("pruning.out", rf"^{name}: min .* med (\d+) ms")[0]
absent = (node("cleared 17") - node("plain")) / 128
insert = [(node(name) + node("merge 8") / 8) / keys for name, keys in (("U 256/9", 1280), ("U 256/17", 768))]
print(f"core-ms a nullifier: absence {absent:.2f}, insertion {insert[0]:.2f} to {insert[1]:.2f},"
      f" both {absent + insert[0]:.2f} to {absent + insert[1]:.2f}")

print("the chain under load")
for rate in (100, 50000):
    cells = rate * BLOCK
    print(f"  {rate} a second: bodies {size(cells * BODY)} a block, {size(rate * BODY)} a second;"
          f" proofs relayed {size(rate * WALLET_PROOF)} a second, kept {size(54 * cells * WALLET_PROOF)}")
    print(f"    bodies kept {size(128 * cells * BODY)}; archive {size(rate * BODY * YEAR)} a year;"
          f" validation {cells * per_cell / 1e3:.2g} core-s a block; aggregators {rate * merge / 1e3:.3g} cores")
    print(f"    pruning: nullifiers {size(2 * rate * 32 * YEAR)} a year, index {size(2 * rate * 28 * YEAR)},"
          f" provers {2 * rate * (absent + insert[0]) / 1e3:.2g} to {2 * rate * (absent + insert[1]) / 1e3:.2g} cores")
print(f"proofs relayed for each byte of body: {WALLET_PROOF / BODY:.0f}")
header = 4 * 4 + 2      # version, branch, lock time, expiry, and the two counts of an empty X
print(f"replay reads {core + mutable + 2 * 32 + header} B a cell, and its part of a map, which C1 caps at 40 B")
print(f"a year at 1 a second: bodies {size(BODY * YEAR)}, block proofs {size(BLOCK_PROOF * PER_YEAR)},"
      f" at the cap {size(131072 * PER_YEAR)}, short {size(SHORT_PROOF * PER_YEAR)}")

print("calls for pruning (A.11)")
for depth, insert in ((9, 71.5), (17, 119.5)):
    print(f"  absence 54.5 and insertion {insert} at depth {depth}: {54.5 + insert}")
print(f"  the longest path: {size(80 * 3 * 32 + 3 * 32)} at 5 digits a shard")

print("calls in a keyed-data cell: 102 or 114, and two signature checks")
for name, check in (("preimage proof", 266), ("line", 174), ("ML-DSA-87, shared", 256), ("ML-DSA-87", 958), ("ladder", 640)):
    print(f"  {name}: {102 + 2 * check} or {114 + 2 * check}")
print("calls with three or four checks: standard " + ", ".join(str(826 + k * 335) for k in (1, 2))
      + "; keyed-data " + ", ".join(str(634 + k * 271) for k in (1, 2)))
# zero-knowledge/hiding-binary-iop/hashes.out and systems/registry-specification/block_bench.out
base = median(times("../registry-specification/block_bench.out", r"([\d.]+) ms per payment")[:2])
print(f"merging at P2, 9.9 times {base:.0f} ms, over merging on the wide prover: {9.9 * base / merge:.0f}")

print("a session overruns a window of L blocks when more than L arrive; mean over L = 24 to 31")
for minutes in (30, 40):
    mean = minutes * 60 / BLOCK
    over = [1 - sum(exp(-mean) * mean**k / factorial(k) for k in range(L + 1)) for L in range(24, 32)]
    print(f"  {minutes} minutes: {100 * sum(over) / 8:.0f}%")

on_chain = [tachyon.block(910, actions) / 910 for actions in (3, 4)]
print(f"beside Tachyon: {on_chain[0]:.0f} or {on_chain[1]:.0f} B on chain, and a proof of {tachyon.BLOCK_PROOF} B"
      f" for up to {tachyon.capacity(4)} payments")
print("  with equal memos " + ", ".join(f"{BODY / (t + 512):.1f}" for t in on_chain)
      + "; with none " + ", ".join(f"{BODY / t:.1f}" for t in on_chain))
print(f"  one or two block proofs of 60 kB: {60000 / tachyon.BLOCK_PROOF:.1f}, {120000 / tachyon.BLOCK_PROOF:.1f} times as long;"
      f" they tie at {60000 / tachyon.BLOCK_PROOF * tachyon.capacity(4):.0f} cells a block")
