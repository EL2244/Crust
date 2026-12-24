"""The cost table of E.5, for year 10, from the measurements in costs.out."""
import math
import re

text = open("costs.out").read()
num = lambda pattern: [float(x) for m in re.findall(pattern, text) for x in (m if isinstance(m, tuple) else [m])]

BLOCKS_A_YEAR = 365.25 * 86400 / 75
slope, offset = num(r"## synthetic[^#]*fit: ([\d.]+) log2\(N/n\) ([-+\d.]+)")
witness = slope * math.log2(10 * BLOCKS_A_YEAR) + offset          # bytes per nullifier
check = num(r"year 10, n \d+: checking ([\d.]+) us")
per_key = num(r"twice that: ([\d.]+) to ([\d.]+) bytes")
entry, template, make, file_, total = num(r"n 16: entry ([\d.]+), template ([\d.]+), witness ([\d.]+), filing ([\d.]+), in all ([\d.]+)")
# With larger blocks the stored nodes are out of cache. At 2^26 keys their paths are shorter than in
# year 10, so the missing levels are added at the time of one hash, for the template and the filing.
cold = num(r"n 15000: entry ([\d.]+), template [^i]*itness [^i]*iling [\d.]+, in all ([\d.]+)")
hashes = lambda n: num(rf"n {n}: hashes per nullifier for [^:]*: ([\d.]+), ([\d.]+)")
high = cold[1] + 2 * (hashes(16)[1] - hashes(15000)[1]) * cold[0] / hashes(15000)[0]
# The upper figure is this estimate or the slowest measured size, whichever is larger.
high, high_entry = max([(high, cold[0])] + [(float(t), float(e)) for e, t in re.findall(r"entry ([\d.]+), .* in all ([\d.]+)", text)])
load = num(r"loading: ([\d.]+) us")[0]
BODY_MK = 2407

print(f"witness {witness:.0f} bytes, check {min(check)}-{max(check)} us, holder {total}-{high:.0f} us "
      f"(entry {entry}, template {template}, witness {make}, filing {file_}), keys {per_key[0]}-{per_key[1]} bytes")
for rate in (1, 100, 50000):
    n = 150 * rate
    filed = 10 * BLOCKS_A_YEAR * n
    print(f"\n{rate} payments per second, {n} nullifiers a block")
    print(f"  witness per block            {witness * n / 1e6:.3g} MB")
    print(f"  witnesses per year           {witness * n * BLOCKS_A_YEAR / 1e12:.4g} TB")
    print(f"  bodies per year, under MK    {BODY_MK * n / 2 * BLOCKS_A_YEAR / 1e12:.3g} TB")
    print(f"  pruned node, core-seconds    {min(check) * n / 1e6:.2g}-{max(check) * n / 1e6:.2g}")
    print(f"  pruned node, 128 witnesses   {128 * witness * n / 1e9:.3g} GB")
    print(f"  holder, keys                 {per_key[0] * filed / 1e12:.3g}-{per_key[1] * filed / 1e12:.3g} TB")
    print(f"  holder, 1,280 witnesses      {1280 * witness * n / 1e9:.3g} GB")
    print(f"  holder, core-seconds         {total * n / 1e6:.2g}-{high * n / 1e6:.2g}")
    print(f"  of those, after a new tip    {(total - entry) * n / 1e6:.2g}-{(high - high_entry) * n / 1e6:.2g}")
    print(f"  page reads and writes a second, at 3 to 5 a nullifier  {3 * n / 75:.0f}-{5 * n / 75:.0f}")
    print(f"  loader, list                 {32 * filed / 1e12:.3g} TB")
    print(f"  loader, core-hours           {load * filed / 3.6e9:.3g}")
rewind = num(r"n 1500: checking [\d.]+, rewinding and remaking a witness ([\d.]+)")[0]
deep = num(r"parent 128 below the tip: ([\d.]+) s")[0]
print(f"\nan old witness: {rewind} us a nullifier; N4 at 128 below, scaled to 100 payments per second: {10 * deep:.0f} core-seconds")
print(f"Theorem 11(c), Q = 2^64, j = 32: {32 * (64 + 32) / 1000:.1f} kB, failure 2^{64 + 32 * math.log2(math.e / 32):.1f}")
# Grover search for one sibling at each depth d up to D, at (pi/4) 2^(d/2) queries each.
D = max(D for D in range(256) if sum(math.pi / 4 * 2 ** (d / 2) for d in range(1, D + 1)) <= 2 ** 64)
print(f"2^64 quantum queries: siblings down to depth {D}, {32 * D / 1000:.1f} kB")
year = 15000 * BLOCKS_A_YEAR
for name, size in (("Proposition 12", math.log2(1e3) / 8), ("Bloom filter", math.log2(1e3) / math.log(2) / 8),
                   ("ten tables", math.log2(1e4) / 8)):
    print(f"filter at error 0.1%, {name}: {size:.2f} bytes, {size * year / 1e9:.0f} GB a year at 100 a second")
print(f"  one-cell payments refused: {100 * (1 - 0.999 ** 2):.1f}%")
print(f"a holder's work over a year at 100 a second: {total * year / 864e8:.1f}-{high * year / 864e8:.1f} core-days")
print(f"block roots: {32 * BLOCKS_A_YEAR / 1e6:.1f} MB a year; raw keys after ten years at 100 a second: {32 * 15000 * 10 * BLOCKS_A_YEAR / 1e12:.1f} TB")
