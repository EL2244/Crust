# Figures for Parts II and IV: the download bounds, the failure rates of batching and of decoding,
# the block size of PL, the traffic of REP and LC, and the bytes that an input must take.
import sys
from fractions import Fraction
from math import ceil, comb, e, log2
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent / "../../shared"))
from lattice_size import core_svp, lwe_block

for rate in (100, 50000):  # two entries per transaction, 75 seconds per block
    n = 2 * rate * 75 * 4096
    print(f"Theorem 1 at {rate} per second: (b) {(n - 1) * log2(e) / 8e6:.1f} MB, "
          f"(d) at 2^-40 {40 * n / 8e9:.2f} GB")

for k in (2, 64):
    print(f"filters that each clear 1/{k} of unspent notes: {k * log2(k / (k - 1)):.2f} bits per entry")

# By Hall's theorem, the assignment fails only if some k needs have all their
# copies in k - 1 buckets. Each need has a uniform set of 4 of the 64 buckets.
NEEDS, BUCKETS, COPIES = 32, 64, 4
fail = sum(comb(NEEDS, k) * comb(BUCKETS, k - 1)
           * Fraction(comb(k - 1, COPIES), comb(BUCKETS, COPIES)) ** k
           for k in range(COPIES + 1, NEEDS + 1))
print(f"an assignment fails with probability at most 2^{log2(fail):.2f}")

# Equation (2) of ePrint 2022/949, with q = 2^32, p = 256 and 2^20 columns.
margin = 2**23 / (6.4 * 2**7 * 2**10)
per_byte = 1 - margin**2 / 2 * log2(e)
print(f"decoding: margin {margin:.1f} deviations, error 2^{per_byte:.2f} per byte, "
      f"2^{per_byte + log2(NEEDS * 4096):.2f} for {NEEDS} rows of 4,096 bytes")

# A uniform secret with 2^21 samples reduces to a secret drawn like the errors.
for dim in (1024, 1670):
    b = lwe_block(dim, 3 * dim, 2**32, 6.4)
    print(f"PL at dimension {dim}: block size {b}, 2^{core_svp(b):.0f} classical, 2^{core_svp(b, True):.0f} quantum")

# REP with two servers: a column is one row of 4,096 bytes, which holds 13 cells in Cel.
hint = 4096 * 1024 * 4
cells = 13 * 2**20
print(f"REP: a pass on Cel uploads {2 * NEEDS * 4 / 13:.1f} bytes per cell; a hint has {hint / 1e6:.1f} MB; "
      f"2^20 columns hold {cells / 1e6:.1f} million cells")
for rate in (100, 50000):
    print(f"  {rate} per second: two hints equal {2 * hint / (200 * rate * 75):.2f} blocks of stream, "
          f"2^20 columns hold {cells / (rate * 75):.1f} blocks")

# LC for one epoch's tags at 100 per second, with laconic ciphertexts of 32.6 kB for up to 2^27 indices.
n = 2 * 100 * 75 * 4096
beta = 1 - (1 - 1 / (2 * n)) ** n
k = ceil(40 / -log2(beta))
print(f"LC: 2n = 2^{log2(2 * n):.2f}, beta = {beta:.3f}, k = {k} gives 2^{k * log2(beta):.1f}, "
      f"{k * 32.6 / 1e3:.2f} MB per request, {k * (1 - beta) * 2 * n / 1e9:.1f} billion keys")

for s in (1, 2, 128):
    print(f"F3 with {s} of 2^40 notes: {(log2(comb(2**40, s)) - 2) / (8 * s):.2f} bytes per input")
