"""Sizes, scan volumes and link rates of the many-key KEM (Appendix B.5)."""
from math import exp

DAY, ERA = 86400, 8192 * 75  # seconds
# From D.3 and D.8 of the sealed-cell design: the bytes that a scan reads per
# cell besides the ciphertext, and per day for headers, roots and mints.
PER_CELL, PER_DAY = 264, 4.5e6

u, v, x = 4 * 256 * 10 // 8, 256 * 4 // 8, 16
ciphertext = u + v + x
cell = PER_CELL + ciphertext
print(f"public key: {4 * 256 * 12 // 8} bytes")
print(f"ciphertext: {u} + {v} + {x} = {ciphertext} bytes")
print(f"a scan reads {cell} bytes per cell")
for rate in (1, 100):
    print(f"  at {rate} per second: {(rate * DAY * cell + PER_DAY) / 1e6:,.0f} MB per day")
print(f"  one era at 100 per second: {100 * ERA * cell / 1e9:.0f} GB")

g, J = 512, 23
print(f"{J} + {J} addresses over {g} keys link with probability about {1 - exp(-J * J / g):.2f}")
