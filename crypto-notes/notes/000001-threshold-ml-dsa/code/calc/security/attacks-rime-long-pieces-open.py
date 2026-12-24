#!/usr/bin/env python3
"""Long pieces in the open form of Rime, with and without the test Spread, on the Python reference at full size.
Run: python3 attacks-rime-long-pieces-open.py      (it imports code/rime/reference; about seven minutes on four cores)

_rime_long_pieces.py tells the move. The two numbers are the squared lengths that the long vectors add to a response of their
dealer, in its two parts, over those of an honest one. They are good choices among a few, and no search shows that they are the best."""
from _rime_long_pieces import *

SIZES = [(3, 3, "spike", (0.2, 0.3), 100), (4, 4, "flat", (0.45, 0.45), 24), (4, 5, "flat", (0.45, 0.45), 28), (5, 5, "flat", (0.3, 0.3), 16)]
table([(f"{shape} {energy}, no Spread", OPEN, T, N, shape, energy, False, count) for T, N, shape, energy, count in SIZES]
      + [(f"control: {shape} {energy}, with Spread", OPEN, T, N, shape, energy, True, 4) for T, N, shape, energy, _ in SIZES]
      + [("control: as drawn, no Spread", OPEN, T, N, shape, (0, 0), False, 8) for T, N, shape, energy, _ in SIZES])
