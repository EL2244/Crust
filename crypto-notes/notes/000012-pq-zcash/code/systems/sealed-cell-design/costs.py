"""Computed figures of D.8 and Appendix G of the sealed-cell design. Sizes of proofs and times are inputs."""
import contextlib
import io
from itertools import combinations
from math import comb, log2

with contextlib.redirect_stdout(io.StringIO()):
    from round_errors import analyze

BLOCKS_DAY, BLOCKS_YEAR, YEAR = 1152, 365 * 1152, 365 * 86400
P, AU, JOINED, SINGLE, SEAL = 42883, 71443, 73091, 59347, 60019      # bytes
CT = {"MK": 1616, "MKs": 1736, "D87": 2384, "L34": 1488}
RESTORE = {"MK": 0.418, "MKs": 0.520, "D87": 3.487, "L34": 0.595}    # ms per cell, eight scans (D.3)
body = lambda ct, c=1: 7 + (784 + ct) * c

print("D.8 traffic at 100 a second: bytes a payment, GB a day, TB a year")
COLUMN_T, OUT, MEMO, DX = 8 + 224, 48, 528, 16         # A.6 and A.11, for one cell
level_s = lambda ct: COLUMN_T - 32 + ct - DX + OUT + 32
level_d = COLUMN_T + OUT + 32 + 32
for name, n in [(f"B, {k}", body(CT[k])) for k in ("L34", "MKs")] + [(f"S, {k}", level_s(CT[k])) for k in ("L34", "MKs")] + [
        ("D", level_d), ("D, watching", level_d - OUT - 32)]:
    print(f"  {name:12}{n:7,}{n * 8.64e6 / 1e9:7.1f}{n * 100 * YEAR / 1e12:7.2f}")
mint = 8 + 32 + 32 + OUT                   # value, cm, nonce, out
block = lambda rest: (1500 + 32 + 8 + 32 + mint + rest) * BLOCKS_DAY / 1e6    # header, root, the coinbase's entry and txid
print(f"  headers, roots and a mint, MB a day: D {block(DX + 32 + 32):.1f}; "
      + "; ".join(f"S {block(CT[k]):.1f} and B {block(CT[k] + MEMO):.1f} under {k}" for k in ("L34", "MKs")))
blob = lambda k: CT[k] - DX + MEMO
print("  blobs, TB a year: " + ", ".join(f"{k} {blob(k) * 100 * YEAR / 1e12:.1f}" for k in ("L34", "MKs"))
      + f"; with digests in their place {(body(CT['L34']) - blob('L34') + 64) * 100 * YEAR / 1e12:.1f}")
print(f"  S under MKs: {level_s(CT['MKs']) * 86400 / 1e6:.0f} MB a day at one a second, {level_s(CT['MKs']) * 5e4 * 86400 / 1e12:.1f} TB at 50,000; "
      f"D {level_d * 5e4 * 86400 / 1e12:.1f} TB")

print("G.1, ratios of times: to the cell design, the joined variant, the single-proof variant")
for name, ours, others in (("proving", 35.4 + 174.6, (72.4, 175.6, 72.4)), ("check", 2.51, (0.73, 1.87, 0.72)),
                           ("merging 512", 23.9, (8.56 + 1054 / 512, 16.5, 11.9))):
    print(f"  {name}: " + ", ".join(f"{ours / x:.2f}" for x in others))
print(f"  merging 512 and 1,536: cell {8.40 + 1055 / 512:.1f}, {8.41 + 2361 / 1536:.1f}; hash-node {13.17 + 1417 / 512:.1f}, {12.96 + 2919 / 1536:.1f}")

print("G.4")
print(f"  upload {P + AU:,}, {(P + AU) / JOINED:.2f} times the joined variant's; 32 cells {(32 * P + AU) / 1e6:.2f} MB")
print(f"  verifier calls {1095 + 1621:,}, {(1095 + 1621) / 1655:.2f} times 1,655")

print("G.5")
WX, WP = 89167, 70367                      # tower/counts.out
blocks = -(-(32 + 150 * 24) // 64)         # Bind hashes St and 150 field elements, in chunks of 16 blocks
bind = blocks + -(-blocks // 16) - 1
print(f"  first level: {WX / 32:,.0f} calls for one cell, {WX / 32 + WP / 64:,.0f} for two; Bind {bind} calls, {100 * 32 * bind / WX:.1f}% of wx")
for d in (15, 19):
    cells = (2 ** d - 16) // 2
    print(f"  depth {d}: {cells:,} cells a block, {cells / 75:,.0f} payments a second")
print(f"  50,000 a second: {50000 * 75 / 2 / 1e6:.1f} million cells a seal, {50000 * 75 * 0.020:,.0f} core-seconds at 20 ms")

print("G.6 bodies: one cell, further cell, stream, GB a day at 100 a second, TB a year, core-days to restore")
for name, ct in CT.items():
    print(f"  {name:4}{body(ct):7,}{784 + ct:7,}{264 + ct:7,}{body(ct) * 8.64e6 / 1e9:7.1f}"
          f"{body(ct) * 100 * YEAR / 1e12:6.1f}{RESTORE[name] * 100 * YEAR / 8.64e7:6.0f}")
for name, ct, key in (("ML-KEM-1024", 1568, 1568), ("ML-KEM-768", 1088, 1184), ("ML-KEM-512", 768, 800)):
    print(f"  plain form on {name}: ciphertext {ct + 48:,}, address {key + 99:,}, body {body(ct + 48):,}")
sealed = lambda n: SEAL + 4 + n            # a length, and one stamp byte for each transaction
bare = P + AU + 2 * 4 + 1
print(f"  evidence: sealed {sealed(1):,} and {sealed(1536):,}; {sealed(1) * BLOCKS_DAY / 1e6:.0f} MB a day, "
      f"{sealed(1) * BLOCKS_YEAR / 1e9:.0f} GB a year")
print(f"  bare {bare:,}, {bare / body(CT['D87']):.0f} to {bare / body(CT['L34']):.0f} bodies; "
      f"16 a block {16 * bare / 1e6:.2f} MB, {16 * bare * BLOCKS_YEAR / 1e12:.2f} TB a year, {16 / 75:.2f} a second")
wire = body(CT["L34"]) + 14 + P + AU
print(f"  gossip {wire:,} bytes: {100 * wire / 1e6:.1f} MB/s, {100 * wire * 86400 / 1e12:.1f} TB a day; "
      f"{3500 * wire / 1e6:.0f} MB/s at 3,500; mempool {16 * 7500 * wire / 1e9:.0f} GB; merging {7500 * 0.0233:.1f} core-seconds")
most = [0] * 37501
for w in range(5, 37501):
    most[w] = max(c + most[w - 2 * c - 3] for c in range(1, 33) if 2 * c + 3 <= w)
for bw in (400, 37500):
    cells = min(most[bw], (2 ** 15 - 16) // 2)
    hours = cells * BLOCKS_YEAR * RESTORE["MKs"] / 3.6e6
    print(f"  B_w = {bw}: {bw // 5} payments or {cells:,} cells ({cells / (bw // 5):.1f} times), "
          f"{cells * (784 + CT['MKs']) * BLOCKS_YEAR / 1e12:.1f} TB a year, {hours:.0f} core-hours = {hours / 24:.0f} core-days, "
          f"{cells * (784 + CT['MKs']) / 1e6:.1f} MB a block, {cells * (784 + CT['MKs']) * 8 / 1e8:.1f} s at 100 Mbit/s")
print(f"  filling B_w = 400: {400 * BLOCKS_DAY:,} fee units a day")
print(f"  a holder's work on a full block at depth 15: {2 * 16376 * 22.5e-6:.1f} to {2 * 16376 * 35.3e-6:.1f} s")   # pruning/table.out

print("G.7")
print(f"  the signer's masks: {8 * 25 * (24 + 19):,} bytes, {-(-(8 * 25 * (24 + 19) + 32) // 136)} Keccak permutations with the tag")

print("G.8")
err, row = analyze("10,50,1,1,8,1,232,6,12,41,20,4,12,16,14/50,387,3")
print(f"  weakest round of the shape: {-log2(row[0]):.2f} bits ({max(err, key=err.get)})")
meet = lambda single, fixed, cell: fixed / (single - cell)
print(f"  cells at which the costs meet: time {meet(72, 175, 35):.1f}; "
      f"bytes {meet(SINGLE, AU, P):.1f}; verifier calls {meet(1399, 1621, 1095):.1f}; wait after approval {175 / 72:.1f}")
print(f"  32 cells: {32 * 0.072:.1f} s and {32 * SINGLE / 1e6:.1f} MB; 7-of-15: {4 * 0.072:.2f} s and {4 * SINGLE / 1e3:.0f} kB")


def admitted(n, bounds, counts):
    edges = [0, *bounds, n]
    fits = lambda q: all(sum(a <= s < b for s in q) == k for a, b, k in zip(edges, edges[1:], counts))
    return sum(map(fits, combinations(range(n), sum(counts))))


print(f"  7-of-15 with boundaries 4, 8, 12: {admitted(15, (4, 8, 12), (2, 2, 2, 1))} of {comb(15, 7):,}")
print(f"  3-of-5, best boundary: {max(admitted(5, (b,), k) for b in range(1, 5) for k in ((2, 1), (1, 2)))} of {comb(5, 3)}")
