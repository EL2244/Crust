"""Prints src/tables/deeper.rs, and checks the price of the shared coins on these tables.

Check:  bash check.sh reference frazil-deeper   (in code/; it needs mpmath, numpy and scipy)
It takes the tables, their filling and the alias rule from the scripts in calc/variants.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent / "calc" / "variants"))
from _frazil_levers import mpf, overflow, shallow, table  # noqa: E402
from _shallow import alias  # noqa: E402

OWN, PLACES, COINS = 17, 64, 5


def constant(name, kind, items):
    out.extend(["#[rustfmt::skip]", "const %s: [%s; %d] = [%s];" % (name, kind, len(items), ", ".join(map(str, items)))])


out = ["//! Written by vectors/levers.py.", "use super::Table;", "use super::levers::Deeper;", ""]
out += ["fn part(own: &[u8], halves: &[u8], deep: &[u8], bits: usize, cells: &[(u64, u8)]) -> Deeper {",
        "    let cells = Table { bits, cells: cells.to_vec() };",
        "    Deeper { own: own.to_vec(), halves: halves.to_vec(), deep: deep.to_vec(), cells }", "}", ""]
for name, v2, half in (("whole", "8", 0), ("half", "8", 1), ("small_whole", "6.8", 0), ("small_half", "6.8", 1)):
    tables, up = [table(52, mpf(v2) / 3, 3, half), table(64, mpf(v2), 4, half)], name.upper()
    assert 20 * overflow(tables[0], OWN, PLACES, COINS, 4096) + 24 * overflow(tables[1], OWN, PLACES, COINS, 4096) < 2.0 ** -71.4
    for a, tab in enumerate(tables, 1):
        rows, t = shallow(tab, OWN), tab["t"] - 1
        constant("%s_OWN_%d" % (up, a), "u8", [x[0] for row in rows["rows"].values() for x in row])
        constant("%s_HALVES_%d" % (up, a), "u8", [row[0][1] for row in rows["rows"].values()])
        constant("%s_DEEP_%d" % (up, a), "u8", [x for row in rows["deep"].values() for x in row])
        keep, to = alias(tab["m"], t)
        constant("%s_CELLS_%d" % (up, a), "(u64, u8)", ["(%d, %d)" % (k % 2 ** t, x) for k, x in zip(keep, to)])
    out += ["", "/// For the rows whose narrow part has the variance %s, on %s integers." % (v2, ("whole", "half")[half]), "#[rustfmt::skip]", "pub fn %s() -> [Deeper; 2] {" % name, "    ["]
    out += ["        part(&{0}_OWN_{1}, &{0}_HALVES_{1}, &{0}_DEEP_{1}, {2}, &{0}_CELLS_{1}),".format(up, a, t) for a, t in ((1, 51), (2, 63))]
    out += ["    ]", "}", ""]
print("\n".join(out[:-1]))
