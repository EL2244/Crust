"""Evaluate the race bounds and byte counts of notes/systems/seal-ledger-rules.md."""
from math import ceil, log2, sqrt

SPACING = 75                              # seconds per block
YEAR = 365.25 * 86400
LOG_NF = log2(50 * YEAR / SPACING)        # honest blocks in 50 years, at most
GROWTH = (1, 1.25, 1.5, 2)


def show(exponent):
    """A probability bound, with its exponent rounded towards the weaker bound."""
    return "vacuous" if exponent >= 0 else f"2^{ceil(exponent)}"


def race(q, depth):
    """log2 of the bound of Theorem D."""
    return depth * log2(4 * q * (1 - q))


print(f"N_F = 2^{LOG_NF:.1f}; columns are g = {GROWTH}; e_g is left out")
for q in (0.2, 0.25, 0.3, 1 / 3):
    print(f"ripeness (G2, G3), q = {q:.3f}:", *(show(LOG_NF + race(q, 128 / g)) for g in GROWTH))
for q in (1 / 3, 0.4):
    print(f"skipping (G1),     q = {q:.3f}:", *(show(12 + LOG_NF + race(q, 1140 / g)) for g in GROWTH))
q = 0.25
for g in (1, 1.25, 1.3):
    bound = LOG_NF + 128 * (log2(2 * q) / g + log2(2 * (1 - q)))
    print(f"ripeness (G2 alone), q = {q}, g = {g}:", show(bound))
print("ripeness (G2 alone), q = 0.2, g = 1, 1.25, 1.5:",
      *(show(LOG_NF + 128 * (log2(0.4) / g + log2(1.6))) for g in (1, 1.25, 1.5)))
for share in (1 / 3, 0.4):
    g = 1 / (1 - share)
    print(f"skipping (G1) at g = 1/(1-q), q = {share:.3f}: g = {g:.2f},", show(12 + LOG_NF + race(share, 1140 / g)))
# Wasting a share f of honest blocks turns q into q / (q + (1 - q)(1 - f)).
edge = (1 - sqrt(1 - 2 ** (-(12 + LOG_NF) * 1.5 / 1140))) / 2
print(f"skipping (G1), g = 1.5: vacuous from q = {edge:.3f},"
      f" which q = 1/3 reaches with {1 - (1 / edge - 1) / 2:.0%} of honest blocks wasted")

D = 128
lottery = 1 - (1 + q / ((1 - q) * D)) ** -D
print(f"one race, q = {q}, D = {D}: {show(race(q, D))} with capped work;"
      f" one block of work D comes before D honest blocks with probability {lottery:.2f}")

# Sizes in bytes, from sealed-cell-design/wallet-proofs/counts.out, flat-authority-proof/prototype/bench.out
# and D.3 of sealed-cell-design.md.
PAYMENT, AU, A16 = 114_326, 71_443, 90_123
P = PAYMENT - AU
BODIES = (2279, 3175)
print()
for name, authority in (("II", AU), ("III", A16)):
    most = max((c * P + authority) / (2 * c + 3) for c in range(1, 33))
    print(f"bare proofs per unit of weight, profile {name}: at most {most / 1e3:.1f} kB,"
          f" or {80 * most / 1e6:.1f} MB a block at W = 80")
print("s of Theorem B:", *(f"{32 * body / 67 / 1e3:.2f} kB" for body in BODIES))
print("an all-bare block at 1, 100 and 50,000 payments per second:",
      *(f"{rate * SPACING * PAYMENT / 1e6:,.2f} MB" for rate in (1, 100, 50_000)))
print(f"wallet proofs of a year at one payment per second: {YEAR * PAYMENT / 1e12:.1f} TB")
print(f"bare proofs of a full tile at N_c = 4,096: {4096 * PAYMENT / 1e9:.2f} GB")
