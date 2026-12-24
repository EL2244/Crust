"""Cost of the exact circuit on Gyre's engine, beside its public tests, and Triptych's printed figures for one party.

Run: python3 exact.py
The model is that of engine.py, at 17 of 25 with batches of 16, a spare batch ready and attempts in turn. The exact circuit
makes its masks ahead, so that no product follows the message. A value is a bit, a product or an inner product, a call that the engine would have
to gain (_exact_small.c). Its values and dealt values, where a batch shares its pools of masks and where
each attempt holds its own, and the openings of a rejected attempt come from exact_small_counts.out. A rejected attempt
takes six rounds, and an accepted one opens 1,280 values more in a seventh (exact_small_runs.out).
The echo that shared pools add to each attempt is one round more, and the counts leave it out.
Triptych: Table 6 of ePrint 2026/3084 gives 7.90 MB online and 772 MB offline for one attempt at 16 parties, in all.
"""
import re
from math import ceil
from pathlib import Path

COUNTS = (Path(__file__).resolve().parent / "exact_small_counts.out").read_text()
SHARED, OWN = ([int(x) for x in re.search(kind + r" pools: (\d+) values, (\d+) fresh", COUNTS).groups()] for kind in ("shared", "own"))
LATE = int(re.search(r"a rejected attempt opens (\d+)", COUNTS)[1])
V, E, KEM, SIG, TAG = 23 / 8, 16, 1568, 4627, 32
M, F, B = 25, 8, 16


def batch(dealt, opened):
    """Bytes that one member sends for one batch, up to the lock."""
    levels, claims = 0, opened
    while claims > 1:
        claims, levels = ceil(claims / 16), levels + 1
    check = 30 * levels + 2
    rows = ceil((dealt + 2944) / (M - F)) + E
    sent = 64 + KEM + SIG + (M - 1) * (KEM + 160) + (M - F - 2) * rows * V + (F + 1) * E * V + SIG
    return sent + (opened + E * check) * V * (2 * F + 1) / M + 2 * (M - 1) * TAG + 3 * E * V


# name: dealt values, values opened ahead, rate, values and rounds of a rejected attempt, values of the last opening
FORMS = {
    "public tests": (137077, 137077 + 1536, 0.1853, 308 + 2816, 2, 640),
    "secret tests": (SHARED[1], SHARED[0] + 1536, 0.1946, LATE, 6, 1280),
    "secret tests, own pools": (OWN[1], OWN[0] + 1536, 0.1946, LATE, 6, 1280),
}
for name, (dealt, ahead, rate, opened, rounds, last) in FORMS.items():
    attempts = 1 / rate
    echoes = 1 + (attempts - 1) / B
    online = echoes * (M - 1) * TAG + attempts * (opened * V + rounds * (M - 1) * TAG) + last * V
    total = batch(B * dealt, B * ahead) / B * attempts + online
    print(f"{name}: {attempts:.2f} attempts, {total / 1e6:.2f} MB a signature, "
          f"{online / 1e3:.0f} kB and {echoes + rounds * attempts + 1:.1f} rounds after the message")
print(f"Triptych at 16 of 16, a party's mean over 5.1 attempts: {7.90 / 16 * 5.1:.1f} MB after the message, "
      f"{(7.90 + 772) / 16 * 5.1:.0f} MB in all")
