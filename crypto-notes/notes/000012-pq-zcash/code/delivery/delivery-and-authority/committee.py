"""What one member of the committee sends for each cell (Appendix B.4)."""
n, t, silent = 100, 33, 3
k = (n - silent - 2 * t + 1) // 2  # cells per polynomial
w, tests, L = 12, 45, 13           # ring Z/2^w, window tests, 2^L cells per run

# A packed product sends three elements per member: its part of a random double
# sharing, a share to the opener, and the opener's reply.
FIELD, RING = 3 * 1 / k, 3 * w / k  # bytes per cell, in GF(2^8) and GR(2^w, 8)

# AES-256: nine polynomials of noise, at four bits a coefficient, are 72 blocks.
noise_bits = 9 * 256 * 4
blocks = 3 * noise_bits // 128 + 2 + 2 + 2 + 2  # digest mask, token's key, era key, row pad
schedules = 4                                   # sigma, kl, the token's key, the era key
sboxes = blocks * 14 * 16 + schedules * 13 * 4
aes = sboxes * 4 * FIELD                        # x^254 takes four products

# A random bit in the ring takes one product. One is used to lift each noise bit
# and each decrypted bit, and w of them mask each value that is opened.
lifted = 3 * noise_bits + 2 * 256
opened = 2 * 256 + 2 * tests
bits = (lifted + w * opened) * RING
openings = opened * RING + (lifted / 8 + 6 * opened) * FIELD  # and six-bit subtractions

# The pad's coefficients meet the shared key, so their degree is reduced first.
pad = 9 * 256 * RING

# A comparator compares 64 + L bits and swaps them, to sort and to undo the sort.
comparators = L * (L + 1) / 4
sort = comparators * 3 * (64 + L) * FIELD

print(f"{k} cells per polynomial; {blocks} AES blocks, {sboxes:,} S-boxes, "
      f"{lifted + w * opened:,} random bits, {comparators} comparators per cell")
parts = [("S-boxes", aes), ("random bits", bits), ("openings", openings),
         ("the pad", pad), ("sorting", sort)]
for name, size in parts:
    print(f"  {name}: {size / 1e3:.1f} kB")
total = sum(size for _, size in parts)
print(f"per member and cell: {total / 1e3:.0f} kB; "
      f"at 100 cells per second: {100 * total / 1e6:.0f} MB per second")

# With two yearly keys, a hidden bit picks one of two results for each decrypted
# coefficient and each test of the token. The bit is lifted once.
choice = 256 + tests + 1
print(f"choosing between two yearly keys: {choice} products, {choice * RING / 1e3:.1f} kB more")
