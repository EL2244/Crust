"""The price of one nonce from Serac's table beside Pingo in turns, for section 8 of proofs/lower-bounds/reject-term.md.

Run: python3 reject_term_nonce.py

A place of a nonce takes the bits that moulin_cores_costs.py counts, and a hundredth more on slots. M preparers fill k slots for
k <= min(M - 2f, f + 1) (proofs/seed-engine-packed.md), so in turns among N holders a party sends M / (k N) of a nonce.
"""
import re
from pathlib import Path

here = Path(__file__).resolve().parent
bits = float(re.search(r"a place of a nonce: ([\d.]+) bits", (here / "moulin_cores_costs.out").read_text()).group(1))
rows = (here / "term_majority.out").read_text().split("\n2. ")[1]
share = lambda n, f: min((m / min(m - 2 * f, f + 1) / n, m) for m in range(2 * f + 1, n + 1))
kb = lambda n, f, places=2816: 1.01 * bits * places / 8e3 * share(n, f)[0]
pingo = lambda f: min(float(x) for x in re.findall(r"any 17 of 25,.* %d corrupt,.* A: .*\| ([\d.]+); [\d.]+ \([\d.]+; [\d.]+\) \|" % f, rows))

print("corrupt: preparers; kB of a nonce on 2,816 places among 25, among 17; kB of Pingo in turns at 17 of 25, 2^44 attempts")
for f in (2, 3, 4, 5):
    print("  %d: %d; %.1f, %.1f; %.1f" % (f, share(25, f)[1], kb(25, f), kb(17, f), pingo(f)))
print("  8: %d; %.1f, -; %.1f" % (share(25, 8)[1], kb(25, 8), pingo(8)))
print(("ok  " if round(kb(25, 8, 1280), 1) == 3.3 and round(kb(13, 4, 1280), 1) == 6.0 else "FAIL") + " on 1,280 places the count returns Serac's 3.3 kB on nine slots and 6.0 on five")
