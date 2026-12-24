"""Figures that follow from the parameters and policy of Appendix A of the specification."""

from math import ceil

E, BLOCK, DAY, YEAR, WORD = 4096, 75, 86400, 365.25 * 86400, 32
K, C, REORG, UNITS = 16384, 4, 100, 500
BODY = 352 + 1920
FIXED, FIXED_BYTES = 4096, 53  # outputs of the coinbase that the issuance rules fix
SIG_CAP, WEIGHT_CAP = 2_000_000, 40_000  # the transparent pool's caps (section 15.1)


def other_bytes(sigs):
    """Most other transparent bytes beside this many bytes of signatures, with no mints."""
    return 64 * (WEIGHT_CAP - sigs // 256) + 63


print("History")
print(f"  {K} reads: {K * E * BLOCK / YEAR:.1f} note-years, or {C} notes of {K // C * E * BLOCK / YEAR:.1f} years")

print("Long approvals: last height (x + 4)E - 1 for a tip in epoch x, plus the reorg depth")
print("  days:", *(f"{(4 * E - 1 - tip + REORG) * BLOCK / DAY:.1f}" for tip in (E - 1, 0)))

print("Loads")
print(f"  honest blocks: {UNITS / BLOCK:.1f} payments per second, {UNITS * BODY / 1e6:.1f} MB")
print(f"  2^21 bytes of bodies: {2**21 // BODY} payments, {2**21 // BODY / BLOCK:.1f} per second")

print("A transparent coin with one signer")
units = ceil(17088 / 3900)
print(f"  {units} units; costs more than 2^13 base units once m exceeds {2**13 // units}")

print("The largest valid block, MB")
best = max(range(0, SIG_CAP + 1, 256), key=lambda s: s + other_bytes(s))
assert SIG_CAP - best < 256
parts = {
    "bodies": 2**21,
    "evidence": 2**21,
    "signatures": SIG_CAP,
    "fixed outputs": FIXED * FIXED_BYTES,
    "other transparent bytes": other_bytes(SIG_CAP),
    "header and framing": 2**18,
}
for name, size in parts.items():
    print(f"  {name}: {size / 1e6:.2f}")
total = sum(parts.values())
host = total - parts["evidence"] - parts["header and framing"]
print(f"  total: {total / 1e6:.1f}; per day: {total * DAY / BLOCK / 1e9:.1f} GB")
print(f"  without evidence and framing: {host / 1e6:.1f}; per day: {host * DAY / BLOCK / 1e9:.2f} GB")

print("Stored words for each payment per second, MB, over one and two epochs")
print(" ", *(f"{C * WORD * n * E * BLOCK / 1e6:.0f}" for n in (1, 2)))
