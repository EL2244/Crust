"""Computed figures of Appendices I and K. Sizes of proofs, times and cycle counts are inputs."""
from math import exp

P, A, BODY, BASE = 49171, 93883, 2543, 114326
print(f"proofs {P + A:,} bytes; 32 cells with the body {(32 * P + A + 7 + 32 * (BODY - 7)) / 1e6:.2f} MB")
print(f"seeded pins save {100 * (1 - 42883 / P):.1f}% of P and {100 * (1 - 60043 / 71067):.1f}% of the seal")
for name, keygen, sign, verify in (("fast", 4.27, 7.15, 4.38), ("small", 5.77, 27.2, 11.7)):
    total = 4 * keygen + 2 * sign + verify
    print(f"seven calls of ML-DSA in pqm4, {name}: {total:.0f} million cycles")
print(f"form 0: {13 * (P + A) / 1e6:.2f} MB")
print(f"authority proof against the base design's: {474 / 175:.1f} times, {472 / 167:.1f} in the ledger; aggregation {34.0 / 23.9:.1f} times")
print(f"7,500 payments: form 1 {3 * 70.3:.0f} core-seconds, tower {7500 * 0.0047:.0f}")
print("bare blocks while resealing:", ", ".join(f"{100 * (1 - exp(-t / 75)):.0f}% at {t} s" for t in (10, 30)))
print(f"  cores for {3 * 70.3:.0f} core-seconds:", ", ".join(f"{3 * 70.3 / t:.0f} in {t} s" for t in (10, 30)))
for seals, t, gb in ((3, 70.29, 34.92), (5, 51.16, 21.28)):  # one-layer-seal/bench.out
    print(f"  {seals} seals, one core each: {t:.0f} s, {seals * gb:.0f} GB, {100 * (1 - exp(-t / 75)):.0f}%")
print(f"a seal of five escapes 13 payments: {100 * 0.8 ** 13:.1f}%")
for r, size in ((3, 72267), (4, 77739), (8, 85931), (16, 103891)):
    print(f"variant, r = {r}: {339 * r + 119:,} calls, {(P + size) / 1e3:.0f} kB, {100 * ((P + size) / BASE - 1):.0f}% above the base design")
