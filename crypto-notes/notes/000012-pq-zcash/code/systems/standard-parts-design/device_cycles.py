"""The device's cycles for one approval, in millions, from the runs of the emulated signer."""

import re
from pathlib import Path

SIGNER = Path(__file__).resolve().parent / "../../shared/mldsa-signer"
CLOCK, MARGIN = 64, 1.12  # MHz, and the margin on emulated cycles
BASE = 70  # the base design's signer


def seconds(cycles):
    return cycles * MARGIN / CLOCK


runs = (SIGNER / "run.out").read_text()
totals = (SIGNER / "totals.out").read_text().split("standard parts")[1]
print("layout: in all at the mean, at the 99th percentile; after approval, in seconds")
for layout in ("fast", "small", "least"):
    line = re.search(rf"^87  {layout} +\S+(.*)$", runs, re.M).group(1)
    keygen, digest, sign, p99, verify = map(float, re.findall(r"[\d.]+", line)[:5])
    total = float(re.search(rf"^{layout} .* (\S+)$", totals, re.M).group(1))
    # Both runs of Sign share rnd, so they make the same passes.
    slow = total + 2 * (p99 - sign)
    # A.8: KeyGen and Sign twice, Verify, and the test of the key's digest.
    after = 2 * keygen + 2 * sign + verify + digest
    print(f"{layout:6} {total:6.1f} {slow:6.1f} {after:6.1f} {seconds(after):5.2f}")
print(f"the base design's signer: {BASE}, {seconds(BASE):.2f} s")
