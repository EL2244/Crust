"""The field engines by name."""
from fma384 import Fma384Lanes
from fma521 import Fma521Lanes
from ifma384 import Ifma384Columns, Ifma384Lanes
from pairs import Fma384Pairs, Fma521Pairs
from ifma384rows import Ifma384Pairs, Ifma384Rows
from ifma521 import Ifma521Lanes
from int29 import Int29Lanes
from int29pairs import Int29Pairs
from halves58 import Halves58
from mont384 import Mont384, Word384
from rows521 import Tape521
from ssa import Rng
from ten521 import Sign521, Ten521, TenPairs521


def sized(e, *units):
    """The engine with inputs whose limbs reach the given multiples of what a carried limb reaches."""
    e.input_range = lambda g, key, r: [Rng(0, min(int(units[key[1]] * 2**w * (1 + e.slack)), 2**52 - 1)) for w in e.width[r]]
    e.name += "-" + "x".join(map(str, units))
    return e


def engine(spec): return eval(spec)
