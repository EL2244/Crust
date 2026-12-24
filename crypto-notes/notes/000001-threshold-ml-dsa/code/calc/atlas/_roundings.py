"""The price of one secret rounding of w, for the busiest party (shared by mixed-tests.py and wrapped-pieces.py).

ENGINES gives for each engine a list of choices (kB, step). The step is what the rounding gives up at each end of the window
on the low bits, in units of a coefficient of w. A binary adder with one more place costs more bits and halves its step.
Three parties: 62 bits a coefficient for all three at a step of 32 (ideas/test-opened/nunatak.md; specs/nunatak.md, window T1), and four
bits for each further place. Leaders (proofs/nunatak-wider.md, A1): f + 1 summands take f (places + 3) - 1 ANDs at one bit
from each of 2f + 1 parties, and f cells are given up in all. A leader enters 28 bits, and each maker of a piece opens its
part of w less a seeded mask, 23 bits. At 3 of 5 and 13 of 25, f helpers lead and the f + 1 makers do not. These two prices are
a helper's, maker_saves() gives what a maker sends less, and totals take the busier of the two. The other prices on leaders
let parties lead in turns and charge a maker both. The engines for all but one corrupt have no step. Transfers are scaled from the
totals of their note, and silent squares come from variants/silent_squares_costs.out, part 5. --controls halves all prices.
"""
import re
import sys
from pathlib import Path

FIRST, SECOND, GAMMA2 = 1280, 1536, 261888
PRICE = 0.5 if "--controls" in sys.argv else 1.0


def kilobytes(bits, coefficients=SECOND):
    return bits * coefficients / 8000


def ands(corrupt, places):
    return corrupt * (places + 3) - 1


def leaders(corrupt, entry, share=1.0):
    """share is the part of all roundings that a party helps to prepare, and entry its bits for inputs."""
    return [(PRICE * kilobytes(share * ands(corrupt, places) + entry), corrupt * GAMMA2 / 2 ** places) for places in range(13, 21)]


def nunatak_with_leaders(corrupt, first_places, second_places, attempts, nonces=1.7):
    """The same count for the whole signer, to set beside variants/nunatak_leaders_costs.out. A leader enters 51 bits for an
    attempt and 25 for a nonce. After the message w1 and the low part open in each attempt, and the response for each nonce."""
    parties = 2 * corrupt + 1
    rounding = PRICE * kilobytes(ands(corrupt, second_places) + 51 * corrupt / parties)
    nonce = PRICE * kilobytes(corrupt * (first_places + 2) - 1 + 25 * corrupt / parties + 3, FIRST)
    return attempts * (rounding + kilobytes(4 + 23)) + nonces * (nonce + kilobytes(23, FIRST))


def maker_saves(engine):
    """kB of a rounding that a maker sends less than a helper that leads, or None where each party takes both roles."""
    return PRICE * kilobytes(28 - 23) if engine in ("leaders, 3 of 5", "leaders, 13 of 25") else None


NONCE_SHARE = 67 * FIRST / (62 * SECOND)                                           # ideas/test-opened/nunatak.md: 67 bits for a nonce
# kB of an attempt of the Gyre circuit on silent squares in a long batch, by signers: nonce, masks and rounding, on masks of plain bits
SILENT = {int(t): tuple(map(int, x)) for t, *x in re.findall(r"long batch at T = (\d+): nonce (\d+), masks (\d+), rounding (\d+)",
                                                              (Path(__file__).resolve().parent.parent / "variants" / "silent_squares_costs.out").read_text())[:2]}
ENGINES = {
    "three parties": [(PRICE * kilobytes((62 + 4 * more) / 3), 32 / 2 ** more) for more in range(4)],
    "leaders, 3 of 5": leaders(2, 28),
    "leaders, 8 corrupt, 25 in turns": leaders(8, 23 + 28 * 8 / 25, 17 / 25),
    "leaders, 8 corrupt, 17 alone": leaders(8, 23 + 28 * 8 / 17),
    "leaders, 13 of 25": leaders(12, 28),
    "leaders, all 25 sign": leaders(12, 23 + 28 * 12 / 25),
    "leaders, all five make pieces": leaders(2, 23 + 28 * 2 / 5),
    "transfers, 3 signers": [(PRICE * (18600 - 38) / (5.9 + 1.7 * NONCE_SHARE), 0)],    # variants/ot_bytes.out, hash programmed,
    "transfers, 7 signers": [(PRICE * (70300 - 38) / (5.6 + 1.7 * NONCE_SHARE), 0)],    # at the attempts of variants/ot_rounds.out
    "transfers, 17 signers": [(PRICE * (225900 - 38) / (5.6 + 1.7 * NONCE_SHARE), 0)],
    "silent squares, 3 signers": [(PRICE * SILENT[3][2], 0)],
    "silent squares, 17 signers": [(PRICE * SILENT[17][2], 0)],
}
