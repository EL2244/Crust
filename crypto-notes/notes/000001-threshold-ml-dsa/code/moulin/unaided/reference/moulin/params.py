"""Tables 1, 2 and 4 of moulin-signing.md, and the narrower dithers."""
from dataclasses import dataclass, replace
import numpy as np

CELLS, CELL_W = 120, 2**37
CAP0, CAP1, CAPC = 181_888, 3_184_000_000, 1_250
HASHED = 16
CUBE_E = 3_661_460_056_747
VARSIGMA = 15_615_747_618_011
WT = np.array([3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430])
WT2 = np.array([102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440])
TH = [35171044321101, 35157716557195, 35131061056156, 35077750268263, 34971130405929,
      34757904388039, 34331561979729, 33479753327689, 31783118078596, 28444844837152,
      22182373592940, 14379542418763, 2514429550063]


@dataclass(frozen=True)
class ParamSet:
    name: str
    g: tuple
    lift: tuple
    W_lo: int
    W_hi: int
    dither: tuple          # (m, a) of Chain(m; a) for each part
    lopsided: bool = False
    caps: tuple = (CAP0, CAP1)
    size: int = 128
    th: tuple = tuple(TH)

    def by_poly(self, pair):
        """A pair spread over the 11 polynomials, as a column."""
        return np.array([pair[0]] * 5 + [pair[1]] * 6, dtype=np.int64)[:, None]


SMALL = ParamSet("small", (5, 20), (196_608, 49_152), 1_341_888_974_713, 10_705_314_658_420,
                 ((20, 715 * 2**44), (19, 925 * 2**41)))
LARGE = ParamSet("large", (6, 24), (163_840, 40_960), 1_608_560_234_020, 10_207_528_307_714,
                 ((20, 658 * 2**44), (19, 754 * 2**41)))


LOP_SMALL = ParamSet("lopsided small", (4, 20), (245_760, 49_152), 1_101_273_326_709, 11_154_463_868_027,
                     ((20, 715 * 2**44), (19, 925 * 2**41)), True, (205_062, 2_441_406_250), 32)
LOP_LARGE = ParamSet("lopsided large", (5, 30), (196_608, 32_768), 1_516_013_002_906, 10_380_283_139_127,
                     ((20, 508 * 2**44), (19, 830 * 2**41)), True, (250_040, 3_600_000_000))


# Key set 3: the standard key with the narrower dithers of section 5 of moulin-unaided-three-rounds.md.
NARROW_SMALL = ParamSet("narrow small", SMALL.g, SMALL.lift, SMALL.W_lo, SMALL.W_hi,
                        ((20, 661 * 2**43), (19, 651 * 2**41)), size=70)
NARROW_LARGE = ParamSet("narrow large", LARGE.g, LARGE.lift, LARGE.W_lo, LARGE.W_hi,
                        ((20, 527 * 2**44), (19, 509 * 2**41)))


# Key sets 5 and 6: Table 1 of moulin-block.md, with the thresholds of Table 3 of signs-on-lines.md.
BLOCK_TH = (35171180431874, 35157988778625, 35131605498088, 35078839144703, 34973308099424, 34762259299995, 34340268004762,
            33497135030854, 31817640115096, 28512002006738, 22302893581649, 14593915081228, 2585452528077)
BLOCKS = {5: replace(SMALL, W_lo=1_348_691_429_588, W_hi=10_692_616_742_653, size=40, th=BLOCK_TH),
          6: replace(LARGE, W_lo=1_616_696_263_796, W_hi=10_192_341_052_131, th=BLOCK_TH)}


def select(n_signers, key_set=0):
    if key_set in BLOCKS:
        return BLOCKS[key_set]
    if key_set in (1, 2):
        return (LOP_SMALL, LOP_LARGE)[key_set - 1]
    if key_set == 3:
        return NARROW_SMALL if n_signers <= 70 else NARROW_LARGE
    return SMALL if n_signers <= 40 else LARGE
