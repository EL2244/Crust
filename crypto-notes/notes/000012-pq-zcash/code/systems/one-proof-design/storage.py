"""Storage figures of Appendix G: covers, the nullifier window and false positives."""
from math import log2

from measured import measured

BLOCK = 75                  # seconds
YEAR = 365.25 * 86400       # seconds
BLOCK_PROOF, COVER = measured["block_proof_bytes"], measured["cover_bytes"]
TRANSACTION = measured["upload_bytes"] - measured["wallet_proof_bytes"]   # one cell, without its proof
NULLIFIERS, WIDTH = 2, 32   # per payment; bytes each
PREFIX = 26 + 31            # bits of a nullifier that an index keeps


def size(n):
    for unit in ("bytes", "kB", "MB", "GB", "TB", "PB"):
        if n < 1000:
            return f"{n:.3g} {unit}"
        n /= 1000


def window(rate, depth):
    """Nullifiers from 256 blocks below the last final block up to the tip."""
    return (depth + 256) * BLOCK * rate * NULLIFIERS * WIDTH


blocks = YEAR / BLOCK
kept = (COVER + (448 + 7) * 160) / 448
print("Covers")
print(f"  per block: {size(kept)}")
print(f"  per year: {size(kept * blocks)}, in place of {size(BLOCK_PROOF * blocks)}")
for rate in (1, 100):
    bodies = rate * YEAR * TRANSACTION
    saved = (BLOCK_PROOF - kept) * blocks / (bodies + BLOCK_PROOF * blocks)
    print(f"  {rate} per second: {size(bodies)} of transactions per year, {saved:.2%} saved")

print(f"Pruning, after ten years ({10 * blocks / 64:,.0f} tries)")
for rate in (1, 100, 50_000):
    count = 10 * YEAR * rate * NULLIFIERS
    eps = count / 2**PREFIX
    print(f"  {rate:,} per second: whole set {size(count * WIDTH)},"
          f" window {size(window(rate, 128))},"
          f" false positives 2^{log2(eps):.1f} (1 in {1 / eps:,.0f})")

print("At 50,000 per second")
for depth in (512, 1152):
    print(f"  window at depth {depth}: {size(window(50_000, depth))}")
load = lambda q: eps * 2**31 + q / 2**26      # mean number of values in a stratum
for name, bound in (("one index", lambda q: q * load(q) / 2**31), ("two indexes", lambda q: q * (load(q)**2 + load(q)) / 2**62)):
    bits = next(b / 10 for b in range(600) if bound(2**(b / 10)) >= 1)
    print(f"  Lemma G6(c) for {name} reaches 1 at 2^{bits} attempts")
