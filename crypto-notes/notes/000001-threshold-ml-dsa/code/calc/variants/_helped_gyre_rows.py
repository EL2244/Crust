"""The printed kB of helped Gyre, read from gyre/helped.out: at 9 of 25 with short masks, with reuse and with band opening, and for 13 helpers.
band_pass() gives the pass rate of an attempt under band opening, from the first lines of gyre/helped.py."""
import re
from pathlib import Path

TEXT = (Path(__file__).resolve().parent.parent / "gyre" / "helped.out").read_text()
third = lambda name, part: int(re.search(rf"^{name}: (.*)$", TEXT, re.M).group(1).split("|")[part].split(":")[-1].split(";")[2].replace(",", ""))
SHORT, REUSE, BAND = (third(name, 0) for name in ("short masks", "with reuse", "band opening"))
SHORT_SIGNER, REUSE_SIGNER = (third(name, 1) for name in ("short masks", "with reuse"))
HELPER13 = int(re.search(r"^13 helpers, 4 corrupt, 3 slots: ([\d,]+), ", TEXT, re.M).group(1).replace(",", ""))
HELPER25 = SHORT - SHORT_SIGNER


def band_pass():
    source, space = (Path(__file__).resolve().parent.parent / "gyre" / "helped.py").read_text(), {}
    exec(source[:source.index("\nlive = ")], space)
    return space["HIGH"] * space["LOW"]["band"]
