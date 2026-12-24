"""What an archive saves by making covers, the bits that a choice of seal shows, and Proposition K at two seals."""
import re
from math import ceil, log, log2, sqrt
from pathlib import Path
from statistics import median

SPACING, YEAR = 75, 365.25 * 86400
BENCH = (Path(__file__).resolve().parent.parent / "standard-parts-design/one-layer-seal/bench.out").read_text()


def run(slots):
    """Median bytes and seconds of a seal in a listed format, seconds per payment on arrival, and memory in GB."""
    text = next(r for r in re.split(r"\n(?=r\d )", BENCH) if r.startswith(f"r3 {slots} proofs"))
    seals = re.findall(r"time seal (\d+) bytes, (\d+) ms", text)
    return (median(int(b) for b, _ in seals), median(int(t) for _, t in seals) / 1e3,
            float(re.search(r"on arrival ([\d.]+) ms", text)[1]) / 1e3,
            float(re.search(r"time peak memory ([\d.]+) GB", text)[1]))


seal, cover = run("144 + 128"), run("2560 + 2560")

blocks, per_cover = YEAR / SPACING, 32
assert SPACING <= 128 and per_cover * SPACING <= 2560
saved = blocks * (seal[0] - cover[0] / per_cover)
cores = cover[1] / (per_cover * SPACING) + cover[2]
print(f"a block's seal {seal[0] / 1e3:.0f} kB, a cover {cover[0] / 1e3:.0f} kB")
print(f"one cover for each {per_cover} blocks of {SPACING} payments: {cores:.3f} of a core, {cover[3]:.0f} GB of memory, "
      f"{saved / 1e9:.0f} GB a year saved of {blocks * seal[0] / 1e9:.0f}")
for members in (4096, 2048):
    seals = -(-100 * SPACING // members)
    print(f"7,500 payments in seals of {members}: {seals} seals, at most {log2(seals):.0f} bits a payment")

# Proposition K with K = 2 seals of n one-cell payments: the mean mined per block is n (x + x^2), x = exp(-n / (75 mu)).
print(f"two seals of 2,560: stable up to {2 * 2560 / SPACING:.1f} (1 - q) payments per second")
n, load = 4096, 100 * SPACING
mu = -n / (SPACING * log((sqrt(1 + 4 * load / n) - 1) / 2))
AU = (Path(__file__).resolve().parents[2] / "signing/flat-authority-proof/prototype/seal.out").read_text()
closing = median(map(float, re.findall(r"ms, ([\d.]+) ms per payment", AU.split("Au 512 + 512")[1].split("\n\n")[0])))
print(f"two seals of {n:,} at 100 payments per second: q below {1 - load / (2 * n):.4f}; at q = 0, mu from {ceil(mu)},"
      f" or {mu * closing / 1e3:.0f} cores at {closing:.0f} ms a payment")
