"""A window in each attempt in place of Yedoma's slots (proofs/yedoma.md, "What did not pay"): a rough count of the bytes of a later signature, in batches of 32 attempts.

Run:  python3 exact_cells_costs.py

Bits are for one place. Controls: the formula for a batch returns a figure that the engine prints. The count must give Yedoma's row among five
within 7%, and must miss it if leaders are charged an opened difference. Its bits for a line among 17 must meet the circuit's within two, and must miss
the circuit's kept bits alone.
"""
import sys
from math import ceil, log2
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from _exact_gates import KEEP_Q, place_counts
space = {"__file__": str(HERE / "seed_engine_costs.py"), "__name__": "x"}
exec((HERE / "seed_engine_costs.py").read_text().split("class Cores")[0], space)
batch = space["batch"]
PL, PZ, PH = 0.3157, 0.6189, 0.9962
ATT = 1 / (PL * PZ * PH)
coin = batch(5, 2, 252000, join=False)["parts"]; known = coin["folds"] + coin["verdict"]
print(f"control, the check of the engine for coins: {known / 1e3:.2f} kB (printed 2.84)")

# a: additions a line, d: values that a party inputs for a line, top: kept and opened bits of a line with an open top on leaders, by one ripple
def large(M, f, T, a, d, top=None, slots=1, a2=None, fetch=57e3, opens=None):
    g, op, r = (1 / slots if slots > 1 else (2 * f + 1) / M), (23 / slots if slots > 1 else 23 * (f + 1) / M), 24.5 * a
    line = (top or r + 23) * g + 23 * d
    nonce, mask, wide = line / 0.876, line / 0.98, line / (15 * 2**19 / 8380417)      # kept places pay for dropped ones; six top bits of a mask open, or four beside summed masks on z
    rnd = (r + (17 if top else 30)) * g + 23 * d           # a fold of 23 bits, or of 10 by one ripple, and 7 more
    diff = op * (place_counts(M, f)["rounding"]["open_q"] if opens is None else opens)      # leaders open no difference on a nonce modulo q
    fixed = batch(M, f, 32 * 250000, 32 * 70000, 0, 0, flat=slots > 1)["sent"] * ATT / 32
    tail = 768 * ATT * (1 if slots == 1 else 1 / slots) + 3680 * (f + 1) / T
    slot = ATT * 1536 * ((r + 46) * g + 23 * d + diff) / 8 + 15.14 * 256 * (nonce + 17 * g) / 8 + fetch + 2500 + fixed
    nb, low = ceil(log2(f + 1)), mask + PZ * 23 * (f + 1) / M      # each attempt reads the digit, so it has its own mask; panels of f + 1 open the low part once z has passed
    mixed = ATT * (1280 * (nonce + 17 * g) + 19 * 1450 * g + 1536 * (rnd + diff + low)) / 8 + tail + 4000 + fixed
    both = ATT * (1280 * ((20 * a2 + 29 * nb) * g + op + 20 * (f + 1) / T) + 1536 * (rnd + op + low - mask + wide)) / 8 + tail + 4000 + fixed      # this nonce is a sum modulo 2^20, so leaders open the difference too
    if opens is None: print(f"{T} online of {M}, f = {f}{', slots' if slots > 1 else ''}: against slots, a window on the low part {100 * (mixed / slot - 1):+.0f}%, windows on both {100 * (both / slot - 1):+.0f}%")
    return slot / 1e3
bits = lambda M, f, opened=1: round((place_counts(M, f)["nonce"]["kept"] - 9 + opened * place_counts(M, f)["nonce"]["open1"]) * KEEP_Q)      # the nine products of the flag are left out
FIVE = dict(top=bits(5, 2), a2=2, fetch=52e3)      # 53 kept bits and the three opened top digits, which r + 23 holds in the other rows
five = large(5, 2, 5, 46 / 24.5, 2 / 5, **FIVE)
large(9, 4, 9, 3, 2 / 9, a2=4, fetch=55e3)
large(17, 8, 17, 4, 3 / 17, a2=6.3)
large(25, 12, 25, 5, 3 / 25, a2=9.0, fetch=60e3)
large(25, 8, 25, 4, 2 / 25, slots=9, a2=6.0, fetch=12e3)
more = large(5, 2, 5, 46 / 24.5, 2 / 5, opens=1, **FIVE)
print(f"control, Yedoma among five by this count: {five:.0f} kB (its row: 190), and {more:.0f} with an opened difference")
rough = 24.5 * 4 + 23
print(f"control, bits of a line among 17: {rough:.0f} by this count, {bits(17, 8)} in the circuit, {bits(17, 8, 0)} of them kept")
sys.exit(0 if abs(rough - bits(17, 8)) <= 2 < rough - bits(17, 8, 0) and round(known / 10) == 284 and abs(five / 190 - 1) < 0.07 and 1.07 * 190 < more else 1)
